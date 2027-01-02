"""Read-only comparison of settled certificate proposals with their receiving trees."""
import functools
import json
import re

import yaml

import astra

ROOT = "lean/Arche/Lessons/Astra"
INDEX = "lean/Arche/Lessons/Index/Astra.lean"


def links(node, target):
    if isinstance(node, dict):
        if node.get("id") == target and isinstance(node.get("lean"), dict):
            yield node["lean"]
        node = node.values()
    elif not isinstance(node, list):
        return
    for child in node:
        yield from links(child, target)


def inspect(source, target, path, declaration, proposed):
    """Distinguish a missing attachment from a changed file shared by attached siblings."""
    if target.startswith("asked#"):
        return "manual"
    if not proposed:
        return "proposal module unavailable"
    name, sep, key = target.partition("#")
    if not sep:
        name, key = source.atoms.get(target), target
    if not name or not name.startswith("library/") or name not in source.files:
        return "source unavailable"
    if path not in source.files:
        return "module absent"
    try:
        data = yaml.safe_load(source.read(name))
    except yaml.YAMLError:
        return "unreadable YAML"
    attached = any(link.get("path") == path and link.get("declaration") == declaration
                   and (not sep or link.get("status") == "certified") for link in links(data, key))
    if not attached:
        return "link absent or different"
    module = path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
    if INDEX not in source.files or module not in re.findall(r"^import (\S+)", source.read(INDEX), re.M):
        return "import missing"
    return "linked" if proposed == source.files[path] else "linked, module changed"


def available(sha):
    return bool(re.fullmatch("[0-9a-f]{40}", sha) and
                astra.git("rev-parse", "--verify", "--quiet", sha + "^{commit}", fails=True).strip() == sha)


def object_at(sha, path):
    return astra.git("rev-parse", "--verify", "--quiet", sha + ":" + path, fails=True).strip()


def remote_heads():
    # A PR's base.sha can be the commit from before the writer attached evidence.
    refs = astra.git("ls-remote", "--heads", "origin")
    pairs = (line.split("\t", 1) for line in refs.splitlines())
    return {ref.removeprefix("refs/heads/"): sha for sha, ref in pairs}


def report(claims, pulls, heads):
    """Use a single branch snapshot. Never fetch, take claims or write comments."""
    superseded = {c.get("after") for c in claims}
    settled = {c.get("place"): c for c in claims if c["comment"] not in superseded
               and c["kind"] == "certify" and c["state"] == "done" and c.get("turn") == "closed"}
    trees = functools.lru_cache(maxsize=6)(astra.Tree)
    present = functools.cache(available)
    results = []
    pulls = list(pulls)
    for pr in pulls:
        claim = settled.get(pr["number"])
        if not claim or not pr["head"]["ref"].startswith("codex/cert-"):
            continue
        name, base = claim["name"], pr["base"]
        tip = heads.get(pr["head"]["ref"], "")
        receiving = heads.get(base["ref"], "")
        row = dict(pr=pr["number"], name=name, proposal=tip, branch=base["ref"], base=base["sha"], source=receiving,
                   discussion=claim.get("said"), targets={})
        results.append(row)
        manifest = f"{ROOT}/{name}/certificates.txt"
        if not present(tip) or not re.fullmatch(r"[\w.-]+", name) or not object_at(tip, manifest):
            row["unknown"] = "proposal or manifest unavailable"
            continue
        if not present(receiving):
            row["unknown"] = "base unavailable"
            continue
        # A separate attachment PR can carry evidence intended for a shared base.
        alternatives = []
        previous = object_at(receiving, manifest)
        for other in pulls:
            head = other["head"]
            if other["base"]["ref"] != base["ref"] or head["ref"].startswith("codex/cert-"):
                continue
            if head.get("repo") and base.get("repo") and head["repo"]["id"] != base["repo"]["id"]:
                continue
            sha = heads.get(head["ref"], "")
            if not present(sha):
                row.setdefault("unchecked_prs", []).append(other["number"])
            elif (entry := object_at(sha, manifest)) and entry != previous:
                alternatives.append((other["number"], sha))
        if len(alternatives) > 1:
            row["unknown"] = "multiple receiving PRs"
            row["alternatives"] = alternatives
            continue
        if row.get("unchecked_prs"):
            row["unknown"] = "possible receiving PRs unavailable"
            continue
        if alternatives:
            row["receiving_pr"], row["source"] = alternatives[0]
        source = trees(row["source"])
        for line in astra.git("show", tip + ":" + manifest).splitlines():
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            parts = [s.strip() for s in line.split("|", 3)]
            if (len(parts) != 4 or not all(parts[:3]) or parts[0] in row["targets"]
                    or not re.fullmatch(r"lean/Arche/[\w./'-]+\.lean", parts[1]) or ".." in parts[1]):
                row["unknown"] = "invalid or duplicate manifest entry"
                continue
            target, path, declaration, _ = parts
            row["targets"][target] = inspect(source, target, path, declaration, object_at(tip, path))
        if not row["targets"]:
            row["unknown"] = "no usable manifest entries"
    return results


def show(claims, pulls, heads):
    rows = report(claims, pulls, heads)
    missing = {"module absent", "link absent or different", "import missing"}
    pending = {r["pr"]: [k for k, s in r["targets"].items() if s in missing] for r in rows}
    pending = {n: keys for n, keys in pending.items() if keys}
    changed = sum(s == "linked, module changed" for r in rows for s in r["targets"].values())
    unknown = [r["pr"] for r in rows if "unknown" in r or r.get("unchecked_prs") or
               any(s not in missing | {"linked", "linked, module changed"} for s in r["targets"].values())]
    print(json.dumps(dict(awaiting_acceptance=pending, outstanding_targets=sum(map(len, pending.values())),
                          changed_linked_modules_by_target=changed, incomplete_prs=unknown, checked=rows), indent=2))
    return 2 if unknown else int(bool(pending or changed))
