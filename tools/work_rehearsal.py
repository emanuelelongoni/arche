"""Combine the two gluing lessons in an isolated projection. No Git operations."""
from collections import Counter
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import yaml

from commission import ROOT
from work_coverage import digest

# Only these two bounded contributions enter the projection.
LESSONS = {
    "L": dict(cluster="linear-maps", lesson="basis-extension", key="M030/L.p105-108/glue/basis",
              maps=["L.p093-096.extension", "L.p105-108.direct", "L.p113-116.directions", "L.p145-148.dual"],
              revision="3ff5bfaac6390db061164afd390d8069642e2141", integration="a080b134",
              sha256="5ccf9293d31859aeaaa54bac96628fc9f4dc5c71ab180364530852f8a1c7eb18",
              offline_page_sha256="76dd1aef2126de8c2e4577da073e948a87d94ce26ef145b7abd98f29de3da858",
              target="lin.maps.glue", step="glue", module="Linear/BasisExtension", test="basis_extension"),
    "B": dict(cluster="top-limits", lesson="topology", key="M063/B.p079-082/glue/quotient",
              revision="92b4d1d0be84376e4e5a0e1c0604e36bb430f821", integration="93516381",
              sha256="3dc6f7f9643dfd159b429aa94a07ad9285747bbc2c9061a9b0273bf8dbddefc1",
              offline_page_sha256="11b461a7199776022f60a1e264679326e7cdd96337869234aebf6c54716878a6",
              maps=["B.p079-082.squares"], target="top.limits.pushout.factor", step="unique",
              module="TopologyTests", test="topology"),
}


def copy(root, path):
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / path, target)
    return target


def stage(root, side):
    cluster = side["cluster"]
    files = [f"library/study/{side['lesson']}.html", f"library/evidence/{side['lesson']}.md",
             f"lean/Arche/Lessons/{side['module']}.lean", f"tests/{side['test']}.lean"]
    for unit in side["maps"]:
        files.extend([f"library/sources/{unit}.json", f"commission/coverage/{unit}.json"])
    for path in files:
        copy(root, path)
    # Restrict the snapshot to the original source maps. Unrelated new
    # works in either cluster must not widen this historical exercise.
    ids = {key for u in side["maps"]
           for key in json.loads((root / f"library/sources/{u}.json").read_text())["successors"].values()}
    counts = Counter()
    for path in sorted((ROOT / "library/atoms" / cluster).glob("*.yaml")):
        if path.stem not in ids:
            continue
        files.append(path.relative_to(ROOT).as_posix())
        atom = yaml.safe_load(copy(root, files[-1]).read_text())
        counts[atom["kind"]] += 1
    index = copy(root, f"library/clusters/{cluster}.json")
    record = json.loads(index.read_text())
    record["inventory"] = counts
    index.write_text(json.dumps(record))
    # The reviewed #266 inputs predate the separate-tab links. Require exact
    # bytes for today's page before reconstructing the historical page in
    # this disposable copy. The original aggregate hash must still match.
    page = root / files[0]
    current = page.read_bytes()
    if sha256(current).hexdigest() != side["offline_page_sha256"]:
        raise ValueError(f"{side['key']}: page changed since {side['revision']}. Obtain fresh independent review")
    page.write_bytes(current.replace(b'<a target="_blank" rel="noopener" href="../', b'<a href="../'))
    fingerprint = digest(files, root=root)
    page.write_bytes(current)
    return counts, fingerprint


def work(root, *args):
    result = subprocess.run([sys.executable, "-B", "tools/work.py", *args], cwd=root,
                            text=True, capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.strip())
    return json.loads(result.stdout)


def assignments(root, allocation):
    # A claim race decides who may work. It cannot decide whether two
    # mathematical statements are interchangeable.
    if allocation["conflicts"]:
        candidates = []
        for side in LESSONS.values():
            path = root / "library/atoms" / side["cluster"] / (side["target"] + ".yaml")
            statement = yaml.safe_load(path.read_text())
            candidates.append(f"{side['key']} ({statement['id']}): {statement['body']}")
        raise ValueError("duplicate or blocked proposal. Keep both candidates separate for independent "
                         "review of hypotheses and conclusions.\n" + "\n".join(candidates))
    result = {}
    for side in LESSONS.values():
        key = side["key"]
        task = allocation["work"].get(key, {})
        if task.get("state") != "claimed" or task["claim"]["ids"] != [side["target"]]:
            raise ValueError(f"{key}: restore the single active simulation assignment for {side['target']}")
        if task["claim"]["revision"] != side["revision"]:
            raise ValueError(f"{key}: stale assignment. Check the reviewed revision {side['revision']}")
        result[key] = side["target"]
    return result


class Reading(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.links = []
        self.ids = Counter()
        self.feed(path.read_text())
        self.close()

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        if "id" in attributes:
            self.ids[attributes["id"]] += 1
        for key in ("href", "src"):
            if key in attributes:
                self.links.append((attributes[key], attributes.get("data-step")))


def check_links(root, route):
    study = root / "library/study"
    pages = {study / "gluing.html": route}
    for side in LESSONS.values():
        path = study / (side["lesson"] + ".html")
        pages[path] = Reading(path)
    for name in ("reader.css", "reader.js", "pair-codes.html"):
        copy(root, "library/study/" + name)
    for page, content in pages.items():
        for href, _ in content.links:
            path, _, fragment = href.partition("#")
            target = (study / path).resolve() if path else page
            if (not target.is_relative_to(root) or not target.is_file()
                    or fragment and (target not in pages or pages[target].ids[fragment] != 1)):
                raise ValueError(f"{page.name}: broken link {href}")
    for required in ("basis-extension.html#sum", "topology.html#glue", "#comparison"):
        if (required, None) not in route.links:
            raise ValueError(f"gluing.html: restore the link to {required}")


def reading(root):
    page = "library/study/gluing.html"
    route = Reading(copy(root, page))
    technique = "tech.carry-over-by-analogy"
    path = f"atoms/techniques/{technique}.yaml"
    atom = yaml.safe_load(copy(root, "library/" + path).read_text())
    if (atom["id"] != technique or atom["kind"] != "technique"
            or route.links.count(("../" + path, None)) != 1):
        raise ValueError(f"{page}: restore the shared technique {technique}")
    citation = dict(kind="analogy")
    for direction, code in (("from", "L"), ("to", "B")):
        side = LESSONS[code]
        proof = side["target"] + ".proof"
        path = f"atoms/{side['cluster']}/{proof}.yaml"
        atom = yaml.safe_load((root / "library" / path).read_text())
        step = side["step"]
        if (atom["proves"] != side["target"] or step not in {s["id"] for s in atom["steps"]}
                or route.links.count(("../" + path, step)) != 1):
            raise ValueError(f"{page}: stale proof map. Check {proof} at {step}")
        citation[direction] = dict(proof=proof, step=step)
    check_links(root, route)
    return dict(page=page, technique=technique, citation=citation, review="unassessed")


def rehearse(journal):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        for path in ("tools/work.py", "tools/allocation.py", "tools/commission.py", "tools/source.py",
                     "tools/work_coverage.py", "schema/source.schema.json", "commission/editions.json",
                     "library/migration/crosswalk.json", "library/migration/target-status.json",
                     "lean/lake-manifest.json", "lean/Arche.lean", "lean/Arche/Lessons.lean",
                     "lean/lean-toolchain", "lean/lakefile.toml"):
            copy(root, path)
        for path in (ROOT / "commission").glob("*.csv"):
            copy(root, path.relative_to(ROOT))
        shutil.copyfile(journal, root / "simulation.jsonl")
        counts, fingerprints = {}, {}
        for code, side in LESSONS.items():
            counts[side["cluster"]], fingerprints[code] = stage(root, side)
        allocation = work(root, "replay", "simulation.jsonl", "--unit", "L.p105-108", "--unit", "B.p079-082")
        assignment = assignments(root, allocation)
        route = "library/study/gluing.html"
        contributors = allocation["shared_indexes"].get(route, {})
        if sorted(key for keys in contributors.values() for key in keys) != sorted(assignment):
            raise ValueError(f"{route}: restore both branches in the simulation's shared index")
        coverage = {}
        for code, side in LESSONS.items():
            key = side["key"]
            task = allocation["work"][key]
            report = work(root, "coverage", "simulation.jsonl", "--edition", code)
            if report["rows"][task["unit"]]["allocation"].get(key) != "claimed":
                raise ValueError(f"{key}: missing assignment in the combined report")
            if report["unsolved"]:
                raise ValueError(f"{key}: restore missing practice {report['unsolved']}")
            for proof, check in report["formal"]["checks"].items():
                if check["status"] != "scope-limited":
                    raise ValueError(f"{proof}: {check['status']} proof map. Recheck the public import")
            if fingerprints[code] != side["sha256"]:
                raise ValueError(f"{key}: changed since {side['revision']}. Obtain fresh independent review")
            coverage[code] = dict(revision=side["revision"], integration=side["integration"],
                                  offline_page=dict(sha256=side["offline_page_sha256"], review="unassessed"),
                                  atoms=report["mathematics"]["atoms"], proofs=report["formal"]["proofs"],
                                  practice=report["practice"], release=report["release"])
        return dict(inventory=sum(counts.values(), Counter()), recomputed=counts, assignment=assignment,
                    coverage=coverage, reading=reading(root), contributors=contributors)
