"""Reconcile local packet metadata and four proposal branches against one atom catalogue."""
import argparse
import collections
import json
from pathlib import Path
import subprocess
import tarfile

import yaml

from map_lanes import lane
from validate_atoms import check_prerequisites

LANES = ("groups", "other", "practice-a", "practice-b")
FOLDER = "docs/agents/prerequisites"


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()


def files(sha, folder):
    for line in git("ls-tree", "-r", "-z", sha, "--", folder).split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            yield path, meta.split()[2]


def catalogue(base):
    blobs = dict(files(base, "library/atoms"))
    atoms = {}
    with subprocess.Popen(["git", "archive", base, "library/atoms"], stdout=subprocess.PIPE) as archive:
        with tarfile.open(fileobj=archive.stdout, mode="r|") as stream:
            for entry in stream:
                if entry.isfile() and entry.name.endswith(".yaml"):
                    data = yaml.load(stream.extractfile(entry), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
                    atoms[data["id"]] = {k: data[k] for k in ("kind", "source", "requires") if k in data}
        if archive.wait():
            raise SystemExit("Cannot read catalogue")
    return atoms, blobs


def proposals(refs):
    for owner, sha in refs.items():
        for path, blob in files(sha, f"{FOLDER}/{owner}"):
            if not path.endswith(".jsonl"):
                continue
            for n, line in enumerate(git("cat-file", "blob", blob).splitlines(), 1):
                if line.strip():
                    row = json.loads(line)
                    yield owner, f"{sha}:{path}:{n}", row


def history(records, blobs):
    packets = {f"p{i:03}": "unknown" for i in range(1, 303)}
    previous = collections.defaultdict(list)
    for r in records:
        key = r["packet"]
        if key not in packets or packets[key] != "unknown" or r["status"] not in ("issued", "answered"):
            raise ValueError(f"invalid or duplicate packet {key}")
        if not r.get("owner") or not r.get("evidence"):
            raise ValueError(f"missing provenance for {key}")
        packets[key] = r["status"]
        if r["status"] == "answered":
            if not r.get("answers"):
                raise ValueError(f"no answers for {key}")
            for item in r["answers"]:
                if not item.get("decision") or not item.get("blob_sha"):
                    raise ValueError(f"incomplete answer in {key}")
                current = blobs.get(item["path"]) == item["blob_sha"] and Path(item["path"]).stem == item["id"]
                previous[item["id"]].append(dict(packet=key, owner=r["owner"], evidence=r["evidence"],
                                                 current=current, **item))
    return packets, previous


def graph_issues(atoms, locations):
    """Continue on a diagnostic copy to expose independent failures in the same run."""
    working = dict(atoms)
    while True:
        try:
            check_prerequisites(working, set(locations))
            return
        except ValueError as exc:
            message = str(exc)
            if not message.startswith(("Circular prerequisites:", "refuted-claim cannot be a prerequisite:")):
                raise
            nodes = message.split(": ", 1)[1].split(" -> ")
            edges = [(u, v, locations.get(u, "catalogue")) for u, v in zip(nodes, nodes[1:])]
            yield dict(problem=message, edges=edges)
            # Removing the first edge cannot change the actual proposal or published catalogue.
            u, v = nodes[:2]
            old = working[u]["requires"]
            keep = [e for e in old if e["atom"] != v]
            if len(keep) == len(old):
                raise
            working[u] = dict(working[u], requires=keep)


def reconcile(atoms, blobs, proposals, records):
    packets, previous = history(records, blobs)
    problems, inventory, locations = [], {}, {}
    combined = dict(atoms)
    for owner, where, row in proposals:
        key = row.get("source_id") or row["id"]
        path = row.get("source_path") or row["path"]
        decision = row["decision"]
        edges = row.get("requires", [])
        targets = [e["atom"] for e in edges]
        if key in inventory:
            problems.append(dict(problem="duplicate", source=key, first=inventory[key]["where"], where=where))
            continue
        inventory[key] = dict(owner=owner, where=where, blob=row["blob_sha"], decision=decision,
                              prior=[p["packet"] for p in previous.get(key, []) if p["current"]])
        issue = None
        if key not in atoms or Path(path).stem != key or blobs.get(path) != row["blob_sha"]:
            issue = "stale source"
        elif lane(path) != owner:
            issue = "wrong lane"
        elif "requires" in atoms[key]:
            issue = "already mapped"
        elif decision not in ("none", "requires", "uncertain", "prior"):
            issue = "unknown decision"
        elif decision == "requires":
            if not targets or set(targets) - atoms.keys() or len(set(targets)) != len(targets):
                issue = "invalid targets"
            else:
                combined[key] = dict(atoms[key], requires=edges)
                locations[key] = where
        if issue:
            problems.append(dict(problem=issue, source=key, where=where))
    for key, entries in previous.items():
        current = [item for item in entries if item["current"]]
        decisions = {json.dumps(item["decision"], sort_keys=True) for item in current}
        if len(decisions) > 1:
            problems.append(dict(problem="conflicting prior decisions", source=key,
                                 packets=[item["packet"] for item in current]))
    problems.extend(graph_issues(combined, locations))
    return dict(packets=packets, previous=previous, inventory=inventory, problems=problems)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="origin/claude/inquiry-uniform-fibres")
    parser.add_argument("--refs", nargs=4, metavar=LANES, default=["origin/codex/map-" + x for x in LANES])
    parser.add_argument("--packets", type=Path, help="private JSON array of packet metadata")
    args = parser.parse_args()
    base = commit(args.base)
    refs = dict(zip(LANES, map(commit, args.refs)))
    records = json.loads(args.packets.read_text()) if args.packets else []
    result = reconcile(*catalogue(base), proposals(refs), records)
    print(json.dumps(dict(base=base, branches=refs, **result), indent=2))
    return int(bool(result["problems"]))


if __name__ == "__main__":
    raise SystemExit(main())
