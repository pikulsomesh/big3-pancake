"""Create or update the Zenodo DRAFT of the pancake paper, then compare it with
the files here. It never publishes. The token comes from ZENODO_TOKEN; neither
the token nor a full API response is ever printed (the logs are public).
Run by .github/workflows/zenodo-draft.yml."""
import hashlib, html, json, os, pathlib, re, sys
import urllib.error, urllib.parse, urllib.request

BASE = os.environ.get("ZENODO_BASE", "https://zenodo.org")
API = BASE + "/api/deposit/depositions"
DIR = pathlib.Path(__file__).resolve().parent.parent / "pancake-bounds" / "paper"
FILES = ["pancake_bounds.pdf", "pancake_bounds.tex", "pancake_bounds_lean.zip"]


def stop(msg):
    print(f"::error title=Zenodo draft::{msg}")
    sys.exit(1)


def note(msg):
    print(f"::notice title=Zenodo draft::{msg}")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a):
        return None  # never send the token to another address


OPENER = urllib.request.build_opener(NoRedirect)


def call(step, method, url, data=None, ctype="application/json"):
    if not url.startswith(BASE + "/api/"):
        stop(f"{step}: unexpected address")
    if data is not None and not isinstance(data, bytes):
        data = json.dumps(data).encode()
    req = urllib.request.Request(url, data=data, method=method, headers={
        "Authorization": "Bearer " + os.environ["ZENODO_TOKEN"].strip(),
        "Accept": "application/json", "User-Agent": "zenodo-draft-script/1.0"})
    if data is not None:
        req.add_header("Content-Type", ctype)
    try:
        with OPENER.open(req, timeout=120) as r:
            body = r.read()
    except urllib.error.HTTPError as e:
        fields = ""
        try:
            errs = json.loads(e.read()).get("errors") or []
            fields = " Fields: " + "; ".join(
                f"{x.get('field')}: {x.get('message')}" for x in errs)[:500] if errs else ""
        except Exception:
            pass
        stop(f"{step}: Zenodo answered HTTP {e.code}.{fields}")
    except OSError as e:
        stop(f"{step}: Zenodo not reached ({type(e).__name__})")
    try:
        return json.loads(body)
    except ValueError:
        stop(f"{step}: the answer was not JSON (Zenodo may be down)")


def health():
    """Report whether Zenodo itself is up: status codes of public pages, sent
    without the token, and of the plainest request with it."""
    auth = {"Authorization": "Bearer " + os.environ["ZENODO_TOKEN"].strip()}
    out = []
    for name, path, extra in (("home page", "/", {}), ("public search", "/api/records?size=1", {}),
                              ("plain list of drafts", "/api/deposit/depositions", auth)):
        req = urllib.request.Request(BASE + path, headers={"User-Agent": "zenodo-draft-script/1.0", **extra})
        try:
            with OPENER.open(req, timeout=20) as r:
                out.append(f"{name}: {r.status}")
        except urllib.error.HTTPError as e:
            out.append(f"{name}: {e.code}")
        except OSError as e:
            out.append(f"{name}: {type(e).__name__}")
    note("Health of Zenodo | " + " | ".join(out))


def text(s):
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", s or "")).split())


def links(meta):
    return sorted((re.sub("^arxiv:", "", r["identifier"].lower()), r["relation"].lower(),
                   r.get("resource_type"), r.get("scheme"))
                  for r in meta.get("related_identifiers", []))


def main():
    if not os.environ.get("ZENODO_TOKEN", "").strip():
        stop("the secret ZENODO_TOKEN is empty or missing")
    want = json.loads((DIR / "zenodo.json").read_text(encoding="utf-8"))
    local = {f: (DIR / f).read_bytes() for f in FILES}
    md5 = {f: hashlib.md5(b).hexdigest() for f, b in local.items()}

    health()

    # One draft only: reuse the one with this title, and stop if it is unclear.
    same, page = [], 1
    while True:
        part = call("List", "GET", f"{API}?size=100&page={page}")
        same += [d for d in part if text(d.get("title")) == want["title"]
                 or text(d.get("metadata", {}).get("title")) == want["title"]]
        if len(part) < 100:
            break
        page += 1
    if any(d.get("submitted") for d in same):
        stop("a published record with this title exists already; nothing was changed")
    if len(same) > 1:
        stop(f"{len(same)} drafts with this title exist; nothing was changed")
    if same:
        did = int(same[0]["id"])
        print("Updating the existing draft", did)
    else:
        # The title goes in at once, so a run that stops halfway is found again.
        did = int(call("Create", "POST", API, {"metadata": want})["id"])
        print("Created draft", did)
    url = f"{API}/{did}"

    draft = call("Fields", "PUT", url, {"metadata": want})
    have = {f["filename"]: f["checksum"].removeprefix("md5:") for f in draft.get("files", [])}
    for f in FILES:
        if have.get(f) != md5[f]:
            call(f"Upload {f}", "PUT", draft["links"]["bucket"] + "/" + urllib.parse.quote(f),
                 local[f], "application/octet-stream")
            print("Uploaded", f)

    # Read the draft again and compare it with what is here.
    draft = call("Read", "GET", url)
    got = draft["metadata"]
    have = {f["filename"]: f["checksum"].removeprefix("md5:") for f in draft.get("files", [])}
    creators = lambda m: [(c["name"], c.get("affiliation"), c.get("orcid")) for c in m["creators"]]
    checks = {k: got.get(k) == want[k] for k in (
        "title", "upload_type", "publication_type", "publication_date", "access_right",
        "license", "language", "version")}
    checks["keywords"] = sorted(got.get("keywords", [])) == sorted(want["keywords"])
    checks["creators"] = creators(got) == creators(want)
    checks["description"] = text(got.get("description")) == text(want["description"])
    checks["related works"] = links(got) == links(want)
    checks["files and checksums"] = have == md5
    checks["still a draft"] = draft.get("submitted") is False
    bad = [k for k, ok in checks.items() if not ok]
    for k, ok in checks.items():
        print("same     " if ok else "DIFFERENT", k)
    doi = (got.get("prereserve_doi") or {}).get("doi") or "none shown"
    note(f"Draft {BASE}/uploads/{did} | reserved DOI: {doi} | not published")
    if bad:
        stop("the draft differs from the local data in: " + ", ".join(bad))
    note(f"All {len(checks)} checks agree: " + ", ".join(checks))


main()
