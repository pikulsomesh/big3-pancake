"""Create, update or check the Zenodo DRAFT of the Lovász paper, with a reserved
DOI. It refuses to touch the two published records. Mode "publish", asked for by
Somesh, publishes this one draft, only if every check agrees and not before
11:41 Chicago time on 2 January 2027. The
token comes from ZENODO_TOKEN; neither the token, nor the fields, nor a full API
response is printed (the logs are public). Files are uploaded only if they are in
lovasz/paper/; otherwise they are added on Zenodo by hand and only compared.
Run by .github/workflows/zenodo-lovasz-draft.yml."""
import datetime, hashlib, html, json, os, pathlib, re, sys
import urllib.error, urllib.parse, urllib.request

BASE = os.environ.get("ZENODO_BASE", "https://zenodo.org")
API = BASE + "/api/deposit/depositions"
DIR = pathlib.Path(__file__).resolve().parent.parent / "lovasz" / "paper"
PUBLISHED = {25875757, 25805758}  # pancake paper, Big-3 paper
DRAFT = 25877157  # the only draft that may be published
NOT_BEFORE = datetime.datetime(2027, 1, 2, 17, 41, tzinfo=datetime.timezone.utc)
PUBLISH_URL = f"{API}/{DRAFT}/actions/publish"


def stop(msg):
    print(f"::error title=Zenodo draft::{msg}")
    sys.exit(1)


def note(msg):
    print(f"::notice title=Zenodo draft::{msg}")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a):
        return None  # never send the token to another address


OPENER = urllib.request.build_opener(NoRedirect)
WRITE = PUBLISH = False


def call(step, method, url, data=None, ctype="application/json", missing_ok=False,
         accept="application/json"):
    if not url.startswith(BASE + "/api/") or (
            ("publish" in url or "/actions" in url) and not (PUBLISH and method == "POST" and url == PUBLISH_URL)):
        stop(f"{step}: address not allowed")
    if any(str(i) in url for i in PUBLISHED):
        stop(f"{step}: that is a published record")
    if method != "GET" and not WRITE and url != PUBLISH_URL:
        stop(f"{step}: not allowed in this mode")
    if data is not None and not isinstance(data, bytes):
        data = json.dumps(data).encode()
    req = urllib.request.Request(url, data=data, method=method, headers={
        "Authorization": "Bearer " + os.environ["ZENODO_TOKEN"].strip(),
        "Accept": accept, "User-Agent": "zenodo-draft-script/1.0"})
    if data is not None:
        req.add_header("Content-Type", ctype)
    try:
        with OPENER.open(req, timeout=120) as r:
            body = r.read()
    except urllib.error.HTTPError as e:
        if missing_ok:
            print(f"{step}: HTTP {e.code}")
            return {}
        fields = ""
        try:
            errs = json.loads(e.read()).get("errors") or []
            fields = " Fields: " + "; ".join(
                f"{x.get('field')}: {x.get('message') or x.get('messages')}" for x in errs)[:500] if errs else ""
        except Exception:
            pass
        stop(f"{step}: Zenodo answered HTTP {e.code}.{fields}")
    except OSError as e:
        stop(f"{step}: Zenodo not reached ({type(e).__name__})")
    try:
        return json.loads(body)
    except ValueError:
        stop(f"{step}: the answer was not JSON (Zenodo may be down)")


def text(s):
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", s or "")).split())


def links(meta):
    return sorted((r["identifier"].lower(), r["relation"].lower(), r.get("resource_type"), r.get("scheme"))
                  for r in meta.get("related_identifiers", []))


def reserved(did):
    """The DOI that is stored on the draft itself, or None."""
    rec = call("Read DOI", "GET", f"{BASE}/api/records/{did}/draft", missing_ok=True,
               accept="application/vnd.inveniordm.v1+json")  # the plain JSON form leaves out pids
    return ((rec.get("pids") or {}).get("doi") or {}).get("identifier")


def main():
    global WRITE, PUBLISH
    if not os.environ.get("ZENODO_TOKEN", "").strip():
        stop("the secret ZENODO_TOKEN is empty or missing")
    inputs = json.loads(pathlib.Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))["inputs"]
    WRITE, PUBLISH = inputs["mode"] == "write", inputs["mode"] == "publish"
    if PUBLISH and datetime.datetime.now(datetime.timezone.utc) < NOT_BEFORE:
        stop("too early to publish; nothing was changed")
    data = json.loads(inputs["data"])
    want, md5 = data["metadata"], data["md5"]
    local = {f: (DIR / f).read_bytes() for f in md5 if (DIR / f).is_file()}
    for f, b in local.items():
        if hashlib.md5(b).hexdigest() != md5[f]:
            stop(f"{f} in the repository is not the expected version")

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
        print("Found the draft", did)
    elif WRITE:
        did = int(call("Create", "POST", API, {"metadata": want})["id"])
        print("Created draft", did)
    else:
        stop("there is no draft with this title")
    if did in PUBLISHED:
        stop("that is a published record")
    url = f"{API}/{did}"

    if WRITE:
        draft = call("Fields", "PUT", url, {"metadata": want})
        have = {f["filename"]: f["checksum"].removeprefix("md5:") for f in draft.get("files", [])}
        for f, b in local.items():
            if have.get(f) != md5[f]:
                call(f"Upload {f}", "PUT", draft["links"]["bucket"] + "/" + urllib.parse.quote(f),
                     b, "application/octet-stream")
                print("Uploaded", f)
        if not reserved(did):
            call("Reserve DOI", "POST", f"{BASE}/api/records/{did}/draft/pids/doi")

    # Read the draft again and compare it with the input.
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
    checks["still a draft"] = draft.get("submitted") is False
    doi = reserved(did)
    checks["DOI reserved"] = bool(doi)
    if have or PUBLISH:
        checks["files and checksums"] = have == md5
    bad = [k for k, ok in checks.items() if not ok]
    for k, ok in checks.items():
        print("same     " if ok else "DIFFERENT", k)
    shown = (got.get("prereserve_doi") or {}).get("doi")
    note(f"Draft {BASE}/uploads/{did} | DOI stored on the draft: {doi} | DOI shown by the old API: {shown} | not published")
    note(f"Files on the draft: {len(have)} of {len(md5)}")
    if bad:
        stop("the draft differs in: " + ", ".join(bad))
    note(f"All {len(checks)} checks agree: " + ", ".join(checks))
    if PUBLISH:
        if did != DRAFT:
            stop("this is not the draft that was approved; nothing was published")
        done = call("Publish", "POST", PUBLISH_URL)
        if done.get("submitted") is not True:
            stop("Zenodo did not confirm the publication; look at the record before trying again")
        note(f"PUBLISHED {BASE}/records/{did} | DOI {done.get('doi')}")


main()
