"""Match the proof lists a reader opens with their live catalogue records."""
from datetime import datetime, timezone
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess

from source import unique


class ProofLists(HTMLParser):
    def __init__(self):
        super().__init__()
        self.maps = {}
        self.current = None
        self.in_code = False

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "ol" and "data-proof" in attrs:
            key = attrs["data-proof"]
            if self.current or key in self.maps:
                raise ValueError(f"{key}: nested or repeated proof map")
            self.maps[key] = self.current = {"links": [], "steps": []}
        if self.current:
            if tag == "a":
                self.current["links"].append(attrs.get("href") or "")
            elif tag == "code":
                self.in_code = True
                self.current["steps"].append("")

    def handle_data(self, data):
        if self.in_code:
            self.current["steps"][-1] += data

    def handle_endtag(self, tag):
        if tag == "code":
            self.in_code = False
        elif tag == "ol":
            self.current = None


def check_page(page, proofs, catalog):
    reader = ProofLists()
    reader.feed(page.read_text(encoding="utf-8"))
    reader.close()
    if not isinstance(proofs, dict) or not proofs or reader.current or list(reader.maps) != list(proofs):
        raise ValueError(f"{page.name}: expected ordered proof maps for {proofs}")

    def link(key):
        return f"../atoms/{catalog[key]['cluster']}/{key}.yaml"

    for key, actual in reader.maps.items():
        atom = catalog.get(key, {})
        if not (atom.get("proves") and atom.get("steps") and atom.get("lean")):
            raise ValueError(f"{key}: incomplete proof, steps or certificate")
        certificate = atom["lean"]
        required = [link(item["atom"]) for item in atom.get("requires", [])]
        links = [link(key), link(atom["proves"]), *required, "../../" + certificate["path"]]
        steps = atom["steps"]
        # The independent import test also checks this witness. The HTML
        # and the catalogue cannot authorise each other's coordinated edits.
        prefix, _, endpoint = certificate["declaration"].rpartition(".")
        if steps[-1]["id"] != endpoint:
            raise ValueError(f"{key}: final step disagrees with certificate")
        actual_steps = [[f"{prefix}.{step['id']}", *step.get("inputs", [])] for step in steps]
        if proofs[key] != {"proves": atom["proves"], "steps": actual_steps}:
            raise ValueError(f"{key}: expected import witness {proofs[key]}")
        names = [name for step in steps[:-1] for name in (step["id"], *step.get("inputs", []))]
        names.extend([certificate["declaration"], *steps[-1].get("inputs", [])])
        if actual["steps"] != names:
            raise ValueError(f"{key}: expected steps, inputs and declaration {names}")
        shown = actual["links"]
        if (shown[:2] != links[:2] or shown[-1:] != links[-1:] or
                sorted(shown[2:-1]) != sorted(required)):
            raise ValueError(f"{key}: expected proof, target, prerequisite and certificate links {links}")


def check_routes(library, catalog, study=None):
    routes = {}
    for record in sorted((library / "evidence/routes").glob("*.json")):
        slug = record.stem
        page = library / "study" / (slug + ".html")
        proofs = json.loads(record.read_text(encoding="utf-8"), object_pairs_hook=unique)
        check_page(page, proofs, catalog)
        routes[slug] = proofs
    for page in (library / "study").glob("*.html"):
        if page.stem not in routes and "data-proof=" in page.read_text(encoding="utf-8"):
            raise ValueError(f"{page.name}: missing proof map registration")
    if study:
        slug = Path(study).stem
        if slug not in routes:
            raise ValueError(f"Unknown study route {study}")
        if study != slug:
            check_page(Path(study), routes[slug], catalog)
    return routes


def build_snapshot(root, slug, proofs, catalog):
    """Only registered, in-tree study pages can receive a dated local report."""
    lean = root / "lean"
    page = root / "library/study" / (slug + ".html")
    test = root / "tests" / (slug.replace("-", "_") + ".lean")
    inputs = [page, page.with_name("reader.js"), page.with_name("reader.css"),
              test, root / "library/evidence/routes" / (slug + ".json"),
              lean / "lean-toolchain", lean / "lake-manifest.json", lean / "lakefile.toml",
              lean / "Arche.lean", *sorted((lean / "Arche").rglob("*.lean"))]
    for key in proofs:
        atom = catalog[key]
        for name in [key, atom["proves"], *(edge["atom"] for edge in atom["requires"])]:
            inputs.append(root / "library/atoms" / catalog[name]["cluster"] / (name + ".yaml"))

    def digest():
        return sha256(b"".join(sha256(file.read_bytes()).digest() for file in inputs)).hexdigest()

    before = digest()
    subprocess.run(["lake", "build"], cwd=lean, check=True)
    replay = subprocess.run(["lake", "env", "lean", str(test)], cwd=lean,
                            stdout=subprocess.PIPE, text=True)
    print(replay.stdout, end="")
    replay.check_returncode()
    # Require the map produced by the actual import, even if a stale test
    # prints the right theorem names but never inspects their local premises.
    prefix = "Proof evidence: "
    witnesses = [json.loads(line[len(prefix):], object_pairs_hook=unique)
                 for line in replay.stdout.splitlines() if line.startswith(prefix)]
    if witnesses != [proofs]:
        raise ValueError(f"{slug}: missing or mismatched Lean proof witness")
    for key in proofs:
        declaration = catalog[key]["lean"]["declaration"]
        if f"'{declaration}' depends on axioms:" not in replay.stdout:
            raise ValueError(f"{key}: no axiom report for {declaration}")
    source = page.read_text(encoding="utf-8")
    if before != digest():
        raise ValueError("Study or build inputs changed during replay. Run again.")
    # Keep local jumps on the snapshot while sources, styles and scripts
    # continue to resolve to the original checkout.
    source = re.sub(r'(href|src)="(?!#)', r'\1="../../library/study/', source)
    now = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    for check, result in {
        "catalogue": "passed",
        "build": f"passed. Snapshot at {now}, inputs {before[:12]}",
        "lean": "passed"
    }.items():
        pattern = f'<output data-check="{check}">.*?</output>'
        source, count = re.subn(pattern, f"<output>{result}</output>", source)
        if not count:
            raise ValueError(f"{slug}: missing status for {check}")
    output = root / "build/study" / f"{slug}-{before[:12]}.html"
    output.parent.mkdir(exist_ok=True, parents=True)
    output.write_text(source, encoding="utf-8")
    print(output.relative_to(root))
