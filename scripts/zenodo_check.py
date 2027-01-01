"""Compare the public Zenodo record of the pancake paper with the files here.
Public GET requests only: no token is used and nothing on Zenodo can change.
Run by .github/workflows/zenodo-check.yml."""
import difflib, hashlib, html, json, pathlib, re, sys, urllib.error, urllib.request

ID = 25875757
DIR = pathlib.Path(__file__).resolve().parent.parent / "pancake-bounds" / "paper"
FILES = ("pancake_bounds.pdf", "pancake_bounds.tex", "pancake_bounds_lean.zip")


def note(m, kind="notice"):
    print(f"::{kind} title=Zenodo check::{m}")


def text(s):
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", s or "")).split())


def links(m):
    return sorted((re.sub("^arxiv:", "", r["identifier"].lower()), r["relation"].lower())
                  for r in m.get("related_identifiers", []))


req = urllib.request.Request(f"https://zenodo.org/api/records/{ID}",
                             headers={"Accept": "application/json", "User-Agent": "zenodo-check/1.0"})
try:
    with urllib.request.urlopen(req, timeout=30) as r:
        rec = json.loads(r.read())
except (OSError, ValueError) as e:
    note(f"no answer: {getattr(e, 'code', type(e).__name__)}", "error")
    sys.exit(1)

want, got = json.loads((DIR / "zenodo.json").read_text(encoding="utf-8")), rec["metadata"]
people = lambda m: [(c["name"], c.get("affiliation"), c.get("orcid")) for c in m["creators"]]
rt = got.get("resource_type", {})
pairs = {
    "title": (got.get("title"), want["title"]),
    "creators": (people(got), people(want)),
    "description": (text(got.get("description")), text(want["description"])),
    "license": ((got.get("license") or {}).get("id"), want["license"]),
    "type": ((rt.get("type"), rt.get("subtype")), (want["upload_type"], want["publication_type"])),
    "date": (got.get("publication_date"), want["publication_date"]),
    "access": (got.get("access_right"), want["access_right"]),
    "language": (got.get("language"), want["language"]),
    "version": (got.get("version"), want["version"]),
    "keywords": (sorted(got.get("keywords", [])), sorted(want["keywords"])),
    "related works": (links(got), links(want)),
    "files and checksums": ({f["key"]: f["checksum"].removeprefix("md5:") for f in rec.get("files", [])},
                            {f: hashlib.md5((DIR / f).read_bytes()).hexdigest() for f in FILES}),
}
bad = [k for k, (a, b) in pairs.items() if a != b]
note(f"DOI {rec.get('doi')} | all versions: {rec.get('conceptdoi')} | published {rec.get('created')}")
note("Same: " + ", ".join(k for k in pairs if k not in bad))
for k in bad:
    a, b = pairs[k]
    if not (isinstance(a, str) and isinstance(b, str)):
        a, b = str(a), str(b)
    for op, i, j, x, y in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op != "equal":
            print("DIFFERENT", k, "| Zenodo:", repr(a[max(0, i - 40):j + 40]), "| here:", repr(b[max(0, x - 40):y + 40]))
if bad:
    note("Different: " + ", ".join(bad), "error")
    sys.exit(1)
