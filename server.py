#!/usr/bin/env python3
"""Persian gaming-news reader with source-aware pagination and no dependencies."""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import ssl
import subprocess
import tempfile
import threading
import time
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from html import unescape
from html.parser import HTMLParser
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, parse_qsl, urlencode, urljoin, urlsplit, urlunsplit
from urllib.request import ProxyHandler, Request, build_opener, urlopen
from urllib.error import HTTPError, URLError

try:
    from curl_cffi import requests as browser_requests
except ImportError:
    browser_requests = None

ROOT = Path(__file__).resolve().parent
IMAGE_CACHE_FILE = ROOT / ".image-urls.json"
IMAGE_FILES = ROOT / ".image-cache"
IMAGE_FETCH_LOCKS = [threading.Lock() for _ in range(64)]
IMAGE_DOWNLOADS = threading.BoundedSemaphore(6)
IMAGE_ACCEPT = "image/jpeg,image/png,image/webp,image/*;q=0.8"
IMAGE_ERRORS: dict[str, dict] = {}
BROWSER_SESSIONS = threading.local()
NETWORK_PROXY = os.environ.get("BGNEWS_PROXY", "").strip()
GAME_INFORMER_DEFAULTS_LOCK = threading.Lock()
GAME_INFORMER_DEFAULTS = (0.0, None)
MAX_PAGES = 50
SOURCES = {
    "GS": {"name": "GameSpot", "url": "https://www.gamespot.com/category/news/", "page": "query",
           "feed": "https://www.gamespot.com/feeds/news/"},
    "GI": {"name": "Game Informer", "url": "https://gameinformer.com/news", "page": "zero_query",
           "feed": "https://gameinformer.com/rss.xml"},
    "PS": {"name": "Push Square", "url": "https://www.pushsquare.com/news", "page": "query",
           "feed": "https://www.pushsquare.com/feeds/news"},
    "GE": {"name": "Gematsu", "url": "https://www.gematsu.com/browse", "page": "path",
           "feed": "https://www.gematsu.com/feed"},
    "VGC": {"name": "VGC", "url": "https://www.videogameschronicle.com/category/news/", "page": "path",
            "feed": "https://www.videogameschronicle.com/category/news/feed/"},
}
SOURCE_HOSTS = {urlsplit(source["url"]).hostname for source in SOURCES.values()}
def load_image_urls() -> dict[str, tuple[str, str]]:
    try:
        raw = json.loads(IMAGE_CACHE_FILE.read_text("utf-8"))
        return {token: (value[0], value[1]) for token, value in raw.items()
                if re.fullmatch(r"[a-f0-9]{64}", token) and isinstance(value, list) and len(value) == 2
                and all(isinstance(part, str) for part in value)}
    except (OSError, json.JSONDecodeError, TypeError):
        return {}


IMAGE_URLS: dict[str, tuple[str, str]] = load_image_urls()
IMAGE_LOCK = threading.Lock()


def safe_url(value: str, base: str, *, article: bool = False) -> str:
    if not value or not value.strip():
        return ""
    url = urljoin(base, unescape(value or "").strip())
    parts = urlsplit(url)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        return ""
    if article and parts.hostname.lower().removeprefix("www.") != urlsplit(base).hostname.lower().removeprefix("www."):
        return ""
    return urlunsplit((parts.scheme, parts.netloc, parts.path.rstrip("/") or "/", parts.query, ""))


def request_bytes(url: str, *, accept: str, referer: str = "", limit: int = 8 * 1024 * 1024,
                  timeout: int = 20) -> tuple[bytes, str]:
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                      "(KHTML, like Gecko) Chrome/131.0 Safari/537.36",
        "Accept": accept,
        "Accept-Language": "en-US,en;q=0.9",
    }
    if referer:
        headers["Referer"] = referer
    request = Request(url, headers=headers)
    open_request = (build_opener(ProxyHandler({"http": NETWORK_PROXY, "https": NETWORK_PROXY})).open
                    if NETWORK_PROXY else urlopen)
    with open_request(request, timeout=timeout) as response:
        data = response.read(limit + 1)
        content_type = response.headers.get_content_type()
    if len(data) > limit:
        raise ValueError("Response too large")
    return data, content_type


def failure_description(exc: Exception, url: str) -> str:
    host = urlsplit(url).hostname or "publisher"
    if isinstance(exc, HTTPError):
        return f"HTTP {exc.code} from {host}"
    reason = exc.reason if isinstance(exc, URLError) else exc
    proxy_denial = re.search(r"Tunnel connection failed: (\d{3})", str(reason))
    if proxy_denial:
        return f"Proxy denied access to {host} (HTTP {proxy_denial.group(1)})"
    if isinstance(reason, ssl.SSLCertVerificationError):
        return f"TLS certificate verification failed for {host}"
    if isinstance(reason, (TimeoutError,)):
        return f"Connection to {host} timed out"
    if isinstance(reason, ssl.SSLError):
        return f"TLS connection to {host} failed"
    if isinstance(exc, ImageFetchError):
        return str(exc)
    return f"Could not connect to {host} ({type(reason).__name__})"


class ImageFetchError(Exception):
    def __init__(self, message, candidates=()):
        super().__init__(message)
        self.candidates = list(candidates)


def request_standard_image_transport(url: str, *, accept: str, referer: str = "",
                            limit: int = 10 * 1024 * 1024, timeout: int = 12):
    """Use OS curl when Python's HTTPS stack fails. TLS checks stay enabled."""
    try:
        return request_bytes(url, accept=accept, referer=referer, limit=limit, timeout=timeout)
    except Exception as python_error:
        curl = shutil.which("curl.exe") or shutil.which("curl")
        if not curl:
            raise ImageFetchError(failure_description(python_error, url)) from python_error
        with tempfile.TemporaryDirectory(prefix="checkpoint-image-") as directory:
            output = Path(directory) / "response"
            command = [curl, "--silent", "--show-error", "--location", "--compressed",
                       "--proto", "=http,https", "--proto-redir", "=http,https",
                       "--max-time", str(timeout), "--connect-timeout", "8",
                       "--max-filesize", str(limit), "--output", str(output),
                       "--write-out", "%{http_code}\n%{content_type}",
                       "--user-agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36",
                       "--header", "Accept: " + accept]
            if referer:
                command.extend(["--referer", referer])
            if NETWORK_PROXY:
                command.extend(["--proxy", NETWORK_PROXY])
            command.append(url)
            try:
                response = subprocess.run(command, capture_output=True, timeout=timeout + 3, check=False)
                metadata = response.stdout.decode("utf-8", errors="replace").splitlines()
                status = int(metadata[0]) if metadata and metadata[0].isdigit() else 0
                host = urlsplit(url).hostname
                if response.returncode:
                    proxy_denial = re.search(rb"CONNECT tunnel failed, response (\d{3})", response.stderr)
                    if proxy_denial:
                        status = proxy_denial.group(1).decode("ascii")
                        raise ImageFetchError(f"{failure_description(python_error, url)}; OS proxy denied access to {host} (HTTP {status})")
                    detail = {60: "TLS certificate verification failed", 28: "Connection timed out",
                              6: "DNS lookup failed", 5: "Proxy lookup failed", 35: "TLS connection failed"}.get(response.returncode, f"curl error {response.returncode}")
                    raise ImageFetchError(f"{failure_description(python_error, url)}; OS transport: {detail} for {host}")
                if status < 200 or status >= 300:
                    raise ImageFetchError(f"{failure_description(python_error, url)}; OS transport: HTTP {status} from {host}")
                data = output.read_bytes()
                if len(data) > limit:
                    raise ImageFetchError("Publisher response exceeded the image size limit")
                return data, (metadata[1].split(";", 1)[0] if len(metadata) > 1 else "application/octet-stream")
            except subprocess.TimeoutExpired as exc:
                raise ImageFetchError(f"Connection to {urlsplit(url).hostname} timed out in both transports") from exc


def request_browser_image(url: str, *, accept: str, referer: str = "",
                          limit: int = 10 * 1024 * 1024, timeout: int = 12):
    if browser_requests is None:
        raise ImageFetchError("Install browser HTTPS support: python -m pip install -r requirements.txt")
    session = getattr(BROWSER_SESSIONS, "session", None)
    if session is None:
        # Session preserves cookies and uses Chrome's TLS/HTTP profile. It keeps
        # certificate verification and the user's configured CA bundle enabled.
        session = browser_requests.Session(impersonate="chrome", verify=True)
        BROWSER_SESSIONS.session = session
    headers = {"Accept": accept, "Accept-Language": "en-US,en;q=0.9"}
    if referer:
        headers["Referer"] = referer
    proxies = {"http": NETWORK_PROXY, "https": NETWORK_PROXY} if NETWORK_PROXY else None
    response = session.get(url, headers=headers, timeout=timeout, stream=True, allow_redirects=True,
                           proxies=proxies)
    try:
        if not 200 <= response.status_code < 300:
            raise ImageFetchError(f"Browser HTTPS: HTTP {response.status_code} from {urlsplit(url).hostname}")
        chunks = []
        size = 0
        for chunk in response.iter_content():
            size += len(chunk)
            if size > limit:
                raise ImageFetchError("Publisher response exceeded the image size limit")
            chunks.append(chunk)
        return b"".join(chunks), response.headers.get("Content-Type", "application/octet-stream").split(";", 1)[0]
    finally:
        response.close()


def request_image_transport(url: str, *, accept: str, referer: str = "",
                            limit: int = 10 * 1024 * 1024, timeout: int = 12):
    host = (urlsplit(url).hostname or "").removeprefix("www.")
    is_push_square = host in ("pushsquare.com", "images.pushsquare.com")
    browser_fallback = host in ("gematsu.com", "videogameschronicle.com")
    options = {"accept": accept, "referer": referer, "limit": limit, "timeout": timeout}
    browser_error = None
    if is_push_square and browser_requests is not None:
        try:
            return request_browser_image(url, **options)
        except Exception as exc:
            browser_error = failure_description(exc, url)
    try:
        return request_standard_image_transport(url, **options)
    except Exception as exc:
        detail = failure_description(exc, url)
        if browser_fallback and browser_requests is not None:
            try:
                return request_browser_image(url, **options)
            except Exception as browser_exc:
                browser_error = failure_description(browser_exc, url)
        if is_push_square or browser_fallback:
            detail += "; " + (browser_error or "Browser HTTPS support missing: run python -m pip install -r requirements.txt")
        raise ImageFetchError(detail) from exc


def image_content_type(data: bytes, reported: str) -> str:
    signatures = ((b"\xff\xd8\xff", "image/jpeg"), (b"\x89PNG\r\n\x1a\n", "image/png"),
                  (b"GIF87a", "image/gif"), (b"GIF89a", "image/gif"))
    for signature, content_type in signatures:
        if data.startswith(signature):
            return content_type
    if data[4:12] in (b"ftypavif", b"ftypavis"):
        return "image/avif"
    if data.startswith(b"RIFF") and data[8:12] == b"WEBP":
        return "image/webp"
    return ""


def images_from_attrs(attrs: dict, base: str) -> list[str]:
    urls = []
    for attribute in ("data-srcset", "srcset"):
        candidates = []
        for part in (attrs.get(attribute) or "").split(","):
            fields = part.split()
            if fields:
                width = int(fields[1][:-1]) if len(fields) > 1 and re.fullmatch(r"\d{1,6}w", fields[1]) else 0
                candidates.append((width, fields[0]))
        candidates.sort(key=lambda candidate: (candidate[0] < 480, candidate[0] if candidate[0] >= 480 else -candidate[0]))
        urls.extend(value for _, value in candidates)
    urls.extend(attrs.get(name) or "" for name in ("data-src", "data-lazy-src", "data-original", "src"))
    return list(dict.fromkeys(url for value in urls if (url := safe_url(value, base))))


def structured_articles(value):
    if isinstance(value, list):
        for entry in value:
            yield from structured_articles(entry)
    elif isinstance(value, dict):
        kinds = value.get("@type", [])
        kinds = [kinds] if isinstance(kinds, str) else kinds
        if isinstance(kinds, list) and any(kind in ("NewsArticle", "Article", "BlogPosting") for kind in kinds):
            yield value
        yield from structured_articles(value.get("@graph"))


def structured_image_urls(value, base):
    values = value if isinstance(value, list) else [value]
    for image in values:
        if isinstance(image, dict):
            image = image.get("contentUrl") or image.get("url")
        if isinstance(image, str) and (url := safe_url(image, base)):
            yield url


class ArticleImages(HTMLParser):
    """Extract article metadata and images scoped to the article body."""
    def __init__(self, base):
        super().__init__(convert_charrefs=True)
        self.base = base
        self.structured = []
        self.preferred = []
        self.body = []
        self.article_depth = 0
        self.main_depth = 0
        self.figure_depth = 0
        self.excluded_sections = 0
        self.json_parts = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "article":
            self.article_depth += 1
        elif tag == "main":
            self.main_depth += 1
        elif tag == "figure":
            self.figure_depth += 1
        elif tag in ("aside", "footer", "nav"):
            self.excluded_sections += 1
        elif tag == "script" and attrs.get("type") == "application/ld+json":
            self.json_parts = []
        elif tag == "meta" and (attrs.get("property") or attrs.get("name")) in (
                "og:image", "og:image:url", "og:image:secure_url", "twitter:image", "twitter:image:src"):
            self.preferred.append(attrs.get("content") or "")
        elif tag == "link" and "image_src" in (attrs.get("rel") or "").lower().split():
            self.preferred.append(attrs.get("href") or "")
        elif (tag in ("img", "source") and not self.excluded_sections
              and (self.article_depth or (self.main_depth and self.figure_depth))):
            self.body.extend(images_from_attrs(attrs, self.base))

    def handle_data(self, data):
        if self.json_parts is not None:
            self.json_parts.append(data)

    def handle_endtag(self, tag):
        if tag == "article":
            self.article_depth = max(0, self.article_depth - 1)
        elif tag == "main":
            self.main_depth = max(0, self.main_depth - 1)
        elif tag == "figure":
            self.figure_depth = max(0, self.figure_depth - 1)
        elif tag in ("aside", "footer", "nav"):
            self.excluded_sections = max(0, self.excluded_sections - 1)
        elif tag == "script" and self.json_parts is not None:
            raw, self.json_parts = "".join(self.json_parts), None
            try:
                for entry in structured_articles(json.loads(raw)):
                    page = entry.get("url") or entry.get("mainEntityOfPage")
                    if isinstance(page, dict):
                        page = page.get("@id") or page.get("url")
                    if isinstance(page, str) and safe_url(page, self.base) != safe_url(self.base, self.base):
                        continue
                    self.structured.extend(structured_image_urls(entry.get("image"), self.base))
            except ValueError:
                pass

    @property
    def urls(self):
        return list(dict.fromkeys([*self.structured, *self.preferred, *self.body]))


class NewsHTMLParser(HTMLParser):
    """Extract heading links, article metadata, JSON-LD and pagination controls."""
    def __init__(self, base: str):
        super().__init__(convert_charrefs=True)
        self.base = base
        self.items: list[dict] = []
        self.next_url = ""
        self._anchor: dict | None = None
        self._heading = 0
        self._article = 0
        self._article_images: list[str] = []
        self._article_date = ""
        self._json_script = False
        self._json_parts: list[str] = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        classes = attrs.get("class", "").lower()
        if tag == "article":
            self._article += 1
            if self._article == 1:
                self._article_images = []
                self._article_date = ""
        if tag in ("h1", "h2", "h3", "h4"):
            self._heading += 1
        if tag == "a":
            href = safe_url(attrs.get("href", ""), self.base, article=True)
            self._anchor = {"url": href, "text": [], "heading": self._heading > 0,
                            "article": self._article > 0, "class": classes,
                            "published": self._article_date}
            rel = attrs.get("rel", "").lower().split()
            if href and ("next" in rel or "load-more" in classes or "load_more" in classes):
                self.next_url = href
        elif tag in ("img", "source") and self._article:
            if tag == "img" or attrs.get("type", "").startswith("image/"):
                self._article_images.extend(images_from_attrs(attrs, self.base))
        elif tag == "time" and self._article:
            self._article_date = attrs.get("datetime", "") or self._article_date
        elif tag == "link" and "next" in attrs.get("rel", "").lower().split():
            self.next_url = safe_url(attrs.get("href", ""), self.base, article=True)
        elif tag == "script" and "ld+json" in attrs.get("type", "").lower():
            self._json_script = True
            self._json_parts = []

    def handle_data(self, data):
        if self._json_script:
            self._json_parts.append(data)
        if self._anchor is not None:
            self._anchor["text"].append(data)

    def handle_endtag(self, tag):
        if tag == "a" and self._anchor is not None:
            anchor = self._anchor
            self._anchor = None
            title = re.sub(r"\s+", " ", " ".join(anchor["text"])).strip()
            if anchor["url"] and (anchor["heading"] or anchor["article"]) and 8 <= len(title) <= 300:
                images = list(dict.fromkeys(self._article_images)) if self._article else []
                self.items.append({"url": anchor["url"], "id": anchor["url"], "title": title,
                                   "image": images[0] if images else "", "imageAlternates": images[1:],
                                   "published": anchor["published"] or self._article_date})
            if anchor["url"] and re.search(r"\b(next|older|more)\b", title, re.I):
                self.next_url = anchor["url"]
        elif tag in ("h1", "h2", "h3", "h4"):
            self._heading = max(0, self._heading - 1)
        elif tag == "article":
            self._article = max(0, self._article - 1)
        elif tag == "script" and self._json_script:
            self._json_script = False
            try:
                self._add_json(json.loads("".join(self._json_parts)))
            except (json.JSONDecodeError, TypeError, ValueError):
                pass

    def _add_json(self, value):
        for entry in structured_articles(value):
            title = unescape(str(entry.get("headline") or entry.get("name") or "")).strip()
            raw_url = entry.get("url") or entry.get("mainEntityOfPage") or ""
            if isinstance(raw_url, dict):
                raw_url = raw_url.get("@id", "")
            url = safe_url(str(raw_url), self.base, article=True)
            if title and url:
                images = list(structured_image_urls(entry.get("image"), self.base))
                self.items.append({"url": url, "id": url, "title": title,
                                   "image": images[0] if images else "", "imageAlternates": images[1:],
                                   "published": str(entry.get("datePublished") or "")})


def parse_news_page(data: bytes, base: str) -> tuple[list[dict], str]:
    parser = NewsHTMLParser(base)
    parser.feed(data.decode("utf-8", errors="replace"))
    unique = {}
    listing = safe_url(base, base)
    for item in parser.items:
        if item["url"] == listing:
            continue
        first = unique.setdefault(item["url"], item)
        if first is not item:
            first["imageAlternates"] = list(dict.fromkeys([
                *first.get("imageAlternates", []), item["image"], *item.get("imageAlternates", []),
            ]))
    return list(unique.values()), parser.next_url


def parse_feed(data: bytes, base: str) -> list[dict]:
    """Read RSS/Atom while preserving the publisher's exact title text."""
    root = ET.fromstring(data)
    local = lambda tag: tag.rsplit("}", 1)[-1]
    entries = [node for node in root.iter() if local(node.tag) in ("item", "entry")]
    result = []
    seen = set()
    for entry in entries:
        title = link = published = ""
        media = []
        embedded_urls = []
        for node in entry.iter():
            tag = local(node.tag)
            if tag == "title" and not title:
                title = unescape("".join(node.itertext())).strip()
            elif tag == "link" and not link and node.get("rel", "alternate") == "alternate":
                link = node.get("href") or node.text or ""
            elif tag in ("pubDate", "published", "updated") and not published:
                published = (node.text or "").strip()
            elif tag in ("thumbnail", "content", "enclosure"):
                candidate = node.get("url") or node.get("href") or node.get("src") or ""
                kind = node.get("type", "")
                if candidate and (kind.startswith("image/") or (not kind and tag != "enclosure")):
                    media.append(candidate)
            if tag in ("description", "encoded", "content") and node.text:
                # Feed markup is already scoped to this entry.
                embedded = ArticleImages(base)
                embedded.article_depth = 1
                embedded.feed(node.text)
                embedded.close()
                embedded_urls.extend(embedded.body)
        link = safe_url(link, base, article=True)
        if title and link and link not in seen:
            seen.add(link)
            images = list(dict.fromkeys(url for value in [*media, *embedded_urls] if (url := safe_url(value, base))))
            result.append({"url": link, "id": link, "title": title,
                           "image": images[0] if images else "", "imageAlternates": images[1:], "published": published})
    if not result:
        raise ValueError("No readable feed entries")
    return result


def fetch_feed(source: dict) -> list[dict]:
    feed = source.get("feed")
    if not feed:
        return []
    data, content_type = request_bytes(feed, accept="application/rss+xml,application/atom+xml,application/xml,text/xml,*/*;q=0.5")
    if content_type not in ("application/rss+xml", "application/atom+xml", "application/xml", "text/xml", "text/plain"):
        raise ValueError("Unexpected feed response")
    return parse_feed(data, source["url"])


def fallback_page_url(source: dict, page: int) -> str:
    base = source["url"]
    if source["page"] == "path":
        return urljoin(base.rstrip("/") + "/", f"page/{page}/")
    parts = urlsplit(base)
    query = dict(parse_qsl(parts.query))
    query["page"] = str(page - 1 if source["page"] == "zero_query" else page)
    return urlunsplit((parts.scheme, parts.netloc, parts.path, urlencode(query), ""))


def crawl_source(code: str, known_ids: set[str]) -> tuple[str, dict]:
    source = SOURCES[code]
    try:
        feed_items = fetch_feed(source)
    except Exception:
        feed_items = []
    feed_by_id = {item["id"]: item for item in feed_items}
    current = source["url"]
    visited_pages = set()
    collected = []
    collected_ids = set()
    reached_known = False
    for page in range(1, MAX_PAGES + 1):
        if current in visited_pages:
            break
        visited_pages.add(current)
        try:
            data, content_type = request_bytes(current, accept="text/html,application/xhtml+xml")
            if content_type not in ("text/html", "application/xhtml+xml"):
                raise ValueError("Unexpected response")
            items, next_url = parse_news_page(data, current)
        except Exception as exc:
            if page == 1:
                if feed_items:
                    return code, {"items": feed_items, "error": None, "complete": True}
                return code, {"items": [], "error": f"Could not fetch {source['name']} news ({type(exc).__name__}).",
                              "complete": False}
            return code, {"items": collected, "error": f"Page {page} of {source['name']} failed; its checkpoint was not advanced.",
                          "complete": False}
        if not items:
            if page == 1:
                if feed_items:
                    return code, {"items": feed_items, "error": None, "complete": True}
                return code, {"items": [], "error": f"Could not read the {source['name']} news page.", "complete": False}
            break
        page_ids = {item["id"] for item in items}
        reached_known = bool(page_ids & known_ids)
        for item in items:
            if item["id"] in known_ids:
                continue
            if item["id"] not in collected_ids:
                collected_ids.add(item["id"])
                enriched = dict(feed_by_id.get(item["id"], item))
                # Listing thumbnails are much smaller than full-size RSS images.
                # Preserve RSS titles/dates while using the publisher's preview.
                images = [
                    item.get("image", ""), enriched.get("image", ""),
                    *enriched.get("imageAlternates", []), *item.get("imageAlternates", []),
                ]
                images = list(dict.fromkeys(url for value in images if (url := allowed_image_url(value, item["url"]))))
                if images:
                    enriched["image"] = images[0]
                    enriched["imageAlternates"] = images[1:]
                collected.append(enriched)
        if reached_known or not known_ids:
            break
        candidate = next_url or fallback_page_url(source, page + 1)
        current = safe_url(candidate, source["url"], article=True)
        if not current:
            break
    complete = reached_known or not known_ids
    # RSS is also used to add posts omitted by a dynamically rendered listing.
    existing = {item["id"] for item in collected}
    collected[:0] = [item for item in feed_items if item["id"] not in existing]
    error = None if complete else f"The crawler did not reach the last saved {source['name']} item after {MAX_PAGES} pages."
    return code, {"items": collected, "error": error, "complete": complete}


def add_image_proxies(items: list[dict]) -> list[dict]:
    for item in items:
        original = item.get("originalImage") or item.get("image", "")
        alternatives = image_candidates([original, *item.get("imageAlternates", [])], item["url"])
        item["originalImage"] = original
        item["imageAlternates"] = alternatives
        query = [("article", item["url"]), ("image", original)]
        query.extend(("alt", url) for url in alternatives if url != original)
        # Each URL carries its own recovery information; no RAM token or JSON
        # mapping is needed, even for old browser history on a fresh installation.
        item["image"] = "/api/story-image?" + urlencode(query)
    return items


def source_for_article(article: str) -> dict:
    parts = urlsplit(article)
    if parts.scheme != "https" or parts.username or parts.password or parts.port not in (None, 443):
        raise ValueError("Invalid article URL")
    host = (parts.hostname or "").removeprefix("www.")
    for source in SOURCES.values():
        if host == urlsplit(source["url"]).hostname.removeprefix("www."):
            return source
    raise ValueError("Unknown news source")


def requires_article_image(article: str) -> bool:
    return (urlsplit(article).hostname or "").removeprefix("www.") == "gameinformer.com"


def allowed_image_url(value: str, article: str) -> str:
    source = source_for_article(article)
    try:
        url = safe_url(value, article)
        parts = urlsplit(url)
        port = parts.port
    except ValueError:
        return ""
    host = (parts.hostname or "").removeprefix("www.")
    source_host = urlsplit(source["url"]).hostname.removeprefix("www.")
    allowed_hosts = {source_host}
    if source_host == "pushsquare.com":
        allowed_hosts.add("images.pushsquare.com")
    if source_host == "gameinformer.com":
        allowed_hosts.add("static.gameinformer.com")
    if source_host == "gamespot.com":
        allowed_hosts.update(("static.gamespot.com", "www.gamespot.com", "www.giantbomb.com"))
    if (parts.scheme not in ("http", "https") or parts.username or parts.password or
            port not in (None, 80, 443) or host not in allowed_hosts):
        return ""
    # Reject listing/article pages that older versions accidentally saved as images.
    if not re.search(r"\.(?:jpe?g|png|webp|gif|avif)(?:$|/)", parts.path, re.I):
        return ""
    return url


def publisher_image_urls(value: str, article: str) -> list[str]:
    url = allowed_image_url(value, article)
    if not url:
        return []
    parts = urlsplit(url)
    urls = [url]
    if parts.hostname == "images.pushsquare.com" and re.match(r"^/[a-f0-9]+/", parts.path, re.I):
        # Verified against the CDN: same image bytes, served by the publisher's
        # main domain without redirecting back to the denied CDN hostname.
        first_party = urlunsplit(("https", "www.pushsquare.com", "/images" + parts.path, parts.query, ""))
        urls.append(first_party)
    elif parts.hostname in ("www.pushsquare.com", "pushsquare.com") and re.match(r"^/images/[a-f0-9]+/", parts.path, re.I):
        cdn = urlunsplit(("https", "images.pushsquare.com", parts.path[len("/images"):], parts.query, ""))
        urls.append(cdn)
    # Some networks receive a publisher-side 403 for every direct transport.
    # Jetpack's public image CDN provides the same public bytes through a
    # separate route and keeps cards usable on those connections.
    for direct in tuple(urls):
        direct_parts = urlsplit(direct)
        duck_query = urlencode({"u": direct, "f": "1", "nofb": "1"})
        urls.append(urlunsplit(("https", "external-content.duckduckgo.com", "/iu/", duck_query, "")))
        query = list(parse_qsl(direct_parts.query, keep_blank_values=True))
        query.append(("ssl", "1"))
        urls.append(urlunsplit(("https", "i0.wp.com", "/" + direct_parts.netloc + direct_parts.path,
                               urlencode(query), "")))
    return list(dict.fromkeys(urls))


def image_candidates(values, article: str) -> list[str]:
    return list(dict.fromkeys(
        url for value in values for url in publisher_image_urls(value, article)
    ))[:8]


def read_article_images(article: str) -> ArticleImages:
    data, _ = request_image_transport(article, accept="text/html,application/xhtml+xml",
                                      timeout=15, limit=4 * 1024 * 1024)
    parser = ArticleImages(article)
    parser.feed(data.decode("utf-8", errors="replace"))
    parser.close()
    return parser


def image_path(value: str, base: str) -> str:
    return urlsplit(safe_url(value, base)).path


def game_informer_defaults() -> set[str] | None:
    """Compare social images with the publisher's site-wide preview."""
    global GAME_INFORMER_DEFAULTS
    with GAME_INFORMER_DEFAULTS_LOCK:
        expires, defaults = GAME_INFORMER_DEFAULTS
        if time.monotonic() < expires:
            return defaults
        listing = SOURCES["GI"]["url"]
        try:
            page = read_article_images(listing)
            defaults = {path for image in page.preferred if (path := image_path(image, listing))}
            defaults = defaults or None
        except (ImageFetchError, HTTPError, URLError, OSError, ValueError):
            defaults = None
        GAME_INFORMER_DEFAULTS = (time.monotonic() + (3600 if defaults else 120), defaults)
        return defaults


def game_informer_article_urls(parser: ArticleImages):
    # Prefer images scoped to the article body over site-level social metadata.
    social_paths = {image_path(image, parser.base) for image in parser.preferred}
    return [image for image in (*parser.body, *parser.structured)
            if image_path(image, parser.base) not in social_paths]


def store_image_file(cache_file: Path, data: bytes):
    try:
        IMAGE_FILES.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=IMAGE_FILES, delete=False) as temporary:
            temporary.write(data)
            temporary_path = Path(temporary.name)
        temporary_path.replace(cache_file)
    except OSError:
        pass  # A read-only project directory must not prevent image display.


def get_story_image(article: str, hint: str = "", alternates=()) -> tuple[bytes, str]:
    source_for_article(article)
    article_only = requires_article_image(article)
    cache_identity = "feed-first-v1\n" + article if article_only else article
    key = hashlib.sha256(cache_identity.encode()).hexdigest()
    cache_file = IMAGE_FILES / (key + ".img")
    cache_files = [cache_file]
    if not article_only:
        legacy_key = hashlib.sha256((article + "\n" + hint).encode()).hexdigest()
        cache_files.append(IMAGE_FILES / (legacy_key + ".img"))
    with IMAGE_FETCH_LOCKS[int(key[:2], 16) % len(IMAGE_FETCH_LOCKS)]:
        # A thumbnail/feed URL change must not download the same story again.
        # Reuse the preceding version's cache files without discarding history.
        for existing_file in cache_files:
            try:
                cached = existing_file.read_bytes()
                kind = image_content_type(cached, "")
                if kind:
                    if existing_file != cache_file:
                        store_image_file(cache_file, cached)
                    return cached, kind
            except OSError:
                pass
        with IMAGE_DOWNLOADS:
            tried = {}
            errors = []

            def download(urls):
                for url in urls:
                    if url in tried:
                        continue
                    tried[url] = None
                    for referer in ("", article):
                        try:
                            data, reported = request_image_transport(url, accept=IMAGE_ACCEPT, referer=referer,
                                                                     timeout=12, limit=10 * 1024 * 1024)
                            kind = image_content_type(data, reported)
                            if kind:
                                return data, kind
                            errors.append(f"{urlsplit(url).hostname} returned a non-image response")
                        except Exception as exc:
                            errors.append(failure_description(exc, url))
                return None

            fallback_candidates = image_candidates([hint, *alternates], article)
            # Game Informer's RSS image is scoped to the individual entry. Its
            # article template can contain a shared promotional image that is
            # unrelated to the story, so prefer the feed/listing candidate.
            result = download(fallback_candidates)
            if result is None:
                try:
                    parser = read_article_images(article)
                    candidates = game_informer_article_urls(parser) if article_only else parser.urls
                    result = download(image_candidates((url for url in candidates if url not in tried), article))
                    if article_only and result is None and parser.preferred:
                        defaults = game_informer_defaults()
                        if defaults is not None:
                            result = download(image_candidates(
                                (url for url in parser.preferred if image_path(url, article) not in defaults),
                                article,
                            ))
                except Exception as exc:
                    errors.append(failure_description(exc, article))
            # Game Informer sometimes exposes only its feed/listing thumbnail.
            # Keep it as a last resort so filtering a shared preview never
            # turns an existing image into an empty card.
            if article_only and result is None:
                result = download(fallback_candidates)
            if result is None:
                detail = "; ".join(list(dict.fromkeys(errors))[:4]) or "The publisher did not provide an article image"
                raise ImageFetchError(detail, tried)
        store_image_file(cache_file, result[0])
        return result


def image_error_key(article, hint, alternates):
    query = urlencode([("url", value) for value in (article, hint, *alternates)])
    return hashlib.sha256(query.encode()).hexdigest()


def parse_request_body(handler) -> dict:
    try:
        length = min(int(handler.headers.get("Content-Length", "0")), 512 * 1024)
        body = json.loads(handler.rfile.read(length)) if length else {}
        return body if isinstance(body, dict) else {}
    except (ValueError, json.JSONDecodeError):
        return {}


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(ROOT), **kwargs)

    def json_response(self, value, status=200):
        body = json.dumps(value, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def end_headers(self):
        if urlsplit(self.path).path in ("/", "/index.html", "/app.js", "/styles.css", "/layout-ltr.css"):
            self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def serve_story_image(self, article, hint, alternates=()):
        try:
            source_for_article(article)
            if any(len(url) > 4096 for url in (article, hint, *alternates)):
                raise ValueError("Image request too long")
        except ValueError:
            self.send_error(400)
            return
        try:
            data, image_type = get_story_image(article, hint, alternates)
        except Exception as exc:
            detail = failure_description(exc, article)
            candidates = getattr(exc, "candidates", [])
            key = image_error_key(article, hint, alternates)
            with IMAGE_LOCK:
                if len(IMAGE_ERRORS) >= 512:
                    IMAGE_ERRORS.pop(next(iter(IMAGE_ERRORS)))
                IMAGE_ERRORS[key] = {"error": detail, "candidates": candidates}
            self.log_error("Publisher image failed: %s", detail)
            self.json_response({"error": detail}, 502)
            return
        key = image_error_key(article, hint, alternates)
        with IMAGE_LOCK:
            IMAGE_ERRORS.pop(key, None)
        self.send_response(200)
        self.send_header("Content-Type", image_type)
        self.send_header("Cache-Control", "private, max-age=86400")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(data)

    def do_POST(self):
        if urlsplit(self.path).path != "/api/news":
            self.send_error(404)
            return
        body = parse_request_body(self)
        known = body.get("known", {}) if isinstance(body.get("known", {}), dict) else {}
        known_by_source = {code: {value for value in known.get(code, []) if isinstance(value, str)}
                           for code in SOURCES}
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(SOURCES)) as pool:
            result = dict(pool.map(lambda code: crawl_source(code, known_by_source[code]), SOURCES))
        new_items = [item for source in result.values() for item in source["items"]]
        add_image_proxies(new_items)
        self.json_response(result)

    def do_GET(self):
        path = urlsplit(self.path).path
        if path == "/api/health":
            self.json_response({"ok": True, "sources": len(SOURCES), "version": "1.3.10", "browser_https": browser_requests is not None,
                                "proxy": bool(NETWORK_PROXY)})
        elif path == "/api/image-status":
            query = parse_qs(urlsplit(self.path).query)
            article = query.get("article", [""])[0]
            hint = query.get("image", [""])[0]
            alternates = query.get("alt", [])[:8]
            key = image_error_key(article, hint, alternates)
            with IMAGE_LOCK:
                status = IMAGE_ERRORS.get(key, {"error": "The browser could not display this image", "candidates": []})
            self.json_response(status)
        elif path == "/api/story-image":
            query = parse_qs(urlsplit(self.path).query)
            self.serve_story_image(query.get("article", [""])[0], query.get("image", [""])[0], query.get("alt", [])[:8])
        elif path.startswith("/api/image/"):
            token = path.rsplit("/", 1)[-1]
            with IMAGE_LOCK:
                image = IMAGE_URLS.get(token)
            if not image:
                self.send_error(404)
                return
            self.serve_story_image(image[1], image[0])
        elif path in ("/", "/index.html", "/favicon.svg", "/fonts.css", "/styles.css", "/layout-ltr.css", "/app.js") or path.startswith("/fonts/"):
            super().do_GET()
        else:
            self.send_error(404)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--port", type=int, default=8766)
    parser.add_argument("--proxy", default="",
                        help="Optional local HTTP proxy, for example http://127.0.0.1:10809")
    args = parser.parse_args()
    if args.proxy:
        NETWORK_PROXY = args.proxy.strip()
    httpd = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    print(f"Checkpoint 1.3.10: http://127.0.0.1:{args.port}", flush=True)
    if NETWORK_PROXY:
        print("Publisher requests use the configured local HTTP proxy.", flush=True)
    if browser_requests is None:
        print("Publisher browser HTTPS support is not installed. Run: python -m pip install -r requirements.txt", flush=True)
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        httpd.server_close()
