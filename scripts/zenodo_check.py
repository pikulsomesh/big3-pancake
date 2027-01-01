"""Read-only look at one Zenodo upload: draft, published or gone, and its files.
Sends GET requests only. Prints selected fields, never the token or a full answer.
Run by .github/workflows/zenodo-check.yml."""
import hashlib, json, os, pathlib, urllib.error, urllib.request

ID = int(os.environ["DEPOSIT_ID"])
BASE = "https://zenodo.org"
DIR = pathlib.Path(__file__).resolve().parent.parent / "pancake-bounds" / "paper"


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a):
        return None  # never send the token to another address


OPENER = urllib.request.build_opener(NoRedirect)


def get(path, auth):
    h = {"Accept": "application/json", "User-Agent": "zenodo-draft-script/1.0"}
    if auth:
        h["Authorization"] = "Bearer " + os.environ["ZENODO_TOKEN"].strip()
    try:
        with OPENER.open(urllib.request.Request(BASE + path, headers=h), timeout=20) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, {}
    except (OSError, ValueError) as e:
        return type(e).__name__, {}


def note(m):
    print("::notice title=Zenodo check::" + m)


code, d = get(f"/api/deposit/depositions/{ID}", True)
note(f"With the token: {code} | state: {d.get('state')} | submitted: {d.get('submitted')} | "
     f"title: {d.get('title')} | modified: {d.get('modified')}")
have = {f["filename"]: f["checksum"].removeprefix("md5:") for f in d.get("files", [])}
for p in ("pancake_bounds.pdf", "pancake_bounds.tex", "pancake_bounds_lean.zip"):
    same = have.pop(p, None) == hashlib.md5((DIR / p).read_bytes()).hexdigest()
    note(f"{p}: {'there, same checksum' if same else 'MISSING OR DIFFERENT'}")
if have:
    note("Other files: " + ", ".join(have))
code, r = get(f"/api/records/{ID}", False)
note(f"Public record without the token: {code} | DOI: {r.get('doi')} | published: {r.get('created')}")
code, _ = get("/api/records?size=1", False)
note(f"Zenodo public search: {code}")
