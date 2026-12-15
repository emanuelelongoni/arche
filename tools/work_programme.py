"""Read-only completion audit for #170 §VIII. No ticket supplies a verdict."""
from argparse import Namespace
from collections import Counter
import json

from commission import ROOT, edition_delta, group_delta
from source import unique
from work_coverage import coverage_report, selection


def inspect_map(row, record, detail, atoms, checks, readings):
    """Retain the per-demand detail used by a focused M011 reading."""
    prefix = "" if row["kind"] == "exercise" else record["unit"] + "/"
    for name, part in detail["parts"].items():
        step = part.get("step", {})
        action = step.get("remaining", "Check this problem and its exact solution independently.")
        if "solutions" in part and not part["solutions"]:
            action = "Supply an argued solution to this exact part. " + action
        demand = dict(state=part["status"], next=action)
        if "argument" in step:
            demand.update(argument=step["argument"], step=step["id"])
        if part.get("match_status") == "stale":
            demand["match"] = "stale"
            demand["next"] = "Recheck the step against each source occurrence. " + action
        for key in set(part.get("matches", {})).union(part.get("occurrences", [])):
            if key not in record["occurrences"]:
                row.setdefault("unmatched", {})[key] = dict(
                    state="missing", next="Recover the named occurrence and check its pairing.")
        row.setdefault("demands", {})[prefix + name] = demand
    for name, text in detail["gaps"].items():
        row.setdefault("residuals", {})[prefix + name] = text
    for target in record["successors"].values():
        atom = atoms.get(target)
        if not atom:
            row.setdefault("missing", []).append(target)
            continue
        if atom["kind"] in {"proof", "witness", "solution"}:
            check = checks.get(target, {})
            state = check.get("status", "unassessed" if "lean" in atom else "missing")
            action = ("Check correspondence with each taught step independently." if state == "scope-limited"
                      else "Locate or supply the route certificate and replay its pinned public import.")
            row.setdefault("evidence", {})[target] = dict(
                state=state, next=action, review=readings.get(target, {}).get("status", "unassessed"))
        if "requires" not in atom:
            row.setdefault("assumptions", {})[target] = dict(
                state="unassessed", next="Assess prerequisites at the consumer, including a possible empty set.")
        quoted = atom.get("annotations", {}).get("quoted")
        if quoted:
            row.setdefault("assumptions", {})[target] = dict(
                state="conditional", scope=quoted, next="Trace the assumption and supply its teaching proof.")


def editions(inventory, rows):
    result = {}
    for code in inventory["editions"]:
        args = Namespace(edition=code, cluster=None, passage=None, focus=None, part=None,
                         journal=None, summary=False)
        selected = selection(inventory, args)
        # Reuse the coverage projection. Allocation is already reconciled globally.
        report = coverage_report(inventory, selected, dict(work={}, counts={}), args, inspect=inspect_map)
        del report["allocation"]
        for name, row in report.pop("rows").items():
            rows[name].update(row)
        result[code] = report
    return result


def census(inventory, path):
    candidate = json.loads(path.read_text(), object_pairs_hook=unique)
    code = candidate["code"]
    blocks = {p: name for name, u in inventory["units"].items() if name.startswith(code + ".p")
              for p in range(u["page"], u["through"] + 1)}
    findings = []

    def flag(kind, page, action, heading=None):
        unit = heading if heading in inventory["units"] else blocks[min(page, len(blocks))]
        owner = inventory["units"][unit]
        findings.append(dict(kind=kind, page=page, heading=heading, unit=unit,
                             assignment=owner["assignment"], issue=owner["issue"], next=action))

    pages = candidate["observed_pages"]
    if not isinstance(pages, list) or not all(type(p) is int and 1 <= p <= candidate["pages"] for p in pages):
        raise ValueError("supply the physical pages actually observed in this census")
    observed = Counter(pages)
    for page in sorted(set(blocks) | set(observed)):
        if not observed[page]:
            flag("missing-page", page, "Recover this physical page and inspect all occurrences.")
        if observed[page] > 1:
            flag("duplicate-page", page, "Distinguish repeated scans before counting this physical page.")
        if page not in blocks:
            flag("added-page", page, "Align this additional page before assigning a new block.")

    distinct = {}
    seen = set()
    for entry in candidate["starts"]:
        name, page, y = entry["unit"], entry["page"], entry["y"]
        if (page, y) in seen:
            flag("duplicate-heading", page, "Check labels and the within-page locator.", name)
        seen.add((page, y))
        distinct[name, page, y] = entry
    delta = edition_delta(inventory, dict(candidate, starts=list(distinct.values())))
    if delta["changed_edition"] or delta["page_change"]:
        flag("edition", 1, "Check the fingerprint and align the edition before transporting any locator.")
    for kind in ("added", "missing", "moved"):
        for entry in delta[kind]:
            page = entry["after"][0] if kind == "moved" else entry["page"]
            flag(kind + "-heading", page, "Inspect this heading and record its alignment.", entry["unit"])
    return dict(delta, findings=findings)


def groups(units, rows):
    """Keep ca3c72a9 batches intact and give each changed ID one reconciliation task."""
    owners, original = {}, {}
    for name, unit in units.items():
        if unit["kind"] == "return":
            rows[name]["ids"] = unit["ids"]
            owners[name.split(".")[1]] = unit
            for key in unit["ids"]:
                original[key] = name
    changes = {}
    delta = group_delta(units, ROOT / "library/atoms")
    for cluster, diff in sorted(delta.items()):
        for direction, ids in diff.items():
            for key in ids:
                owner = units[original[key]] if key in original else owners[cluster]
                item = changes.setdefault(key, dict(
                    assignment=owner["assignment"], issue=owner["issue"], added=[], missing=[],
                    original=original.get(key), state="unassessed",
                    next="Reconcile identity, successors and live group claims before assigning the return."))
                item[direction].append(cluster)
    return dict(original_ids=len(original), changes=changes)


def assignment(task):
    state = task["state"]
    fields = ("state", "role", "parts", "parent", "contributors", "recoveries", "stale",
              "blocked_by", "writer_briefed", "independent_review", "disposition",
              "stale_assignment", "review_conflict", "intended_ids")
    item = {k: task[k] for k in fields if k in task}
    action = task["task"]
    if state == "split":
        action = "Follow each child in parts."
    elif state == "finished":
        action = "Reconcile the disposition with remaining evidence and independent review."
    elif state == "missing-source":
        action = f"Obtain access to edition {task['unit'][0]}. {action}"
    if "head" in task:
        head = task["head"]
        item.update(revision=head["revision"], scope=head["scope"])
        if state != "finished":
            step = {"writer": "Repair", "verifier": "Rebuild and check", "reviewer": "Read independently"}
            action = f"{step[task['role']]} {head['revision']} — {head['scope']}"
        if "writer_briefed" in task and task["writer_briefed"]["result"] == "passed":
            item.setdefault("independent_review", "pending")
    if state == "claimed":
        claim = task["claim"]
        item.update(actor=claim["actor"], branch=claim["branch"], claim=claim["id"], issue=claim["issue"])
        checkpoint = task.get("checkpoints", [{}])[-1]
        if checkpoint.get("claim") == claim["id"]:
            item["checkpoint"] = checkpoint
            action = checkpoint["remaining"]
        if "stale_assignment" in task or "review_conflict" in task:
            action = "Withdraw or recover this assignment before reassignment."
    if task.get("blocked_by"):
        action = f"Resolve {', '.join(task['blocked_by'])} before continuing. {action}"
    return dict(item, next=action)


def obligations(rows):
    counts = {}
    for kind in ("demands", "assumptions", "evidence", "unmatched"):
        states = Counter(record["state"] for row in rows.values() for record in row.get(kind, {}).values())
        counts[kind] = dict(states, of=sum(states.values()))
    releases = Counter(row["release"] for row in rows.values())
    counts["release"] = dict(releases, of=len(rows))
    return counts


def decision(rows, outstanding=()):
    """Apply the same conjunction to a single inquiry and to the public ledger."""
    for row in rows.values():
        waiting = any(t["state"] not in {"finished", "split"} or t.get("blocked_by")
                      for t in row["tasks"].values())
        gaps = any(item["state"] != "passed" or item.get("match") == "stale"
                   for kind in ("demands", "assumptions", "evidence", "unmatched")
                   for item in row.get(kind, {}).values())
        row["complete"] = not (waiting or gaps or row.get("missing") or row.get("residuals")
                               or row.get("source") in {"missing", "partial"}
                               or row["release"] != "complete")
    finished = sum(row["complete"] for row in rows.values())
    units = dict(of=len(rows), complete=finished, unfinished=len(rows) - finished)
    return dict(units=units, complete=finished == len(rows) and not outstanding,
                owner_acceptance="unassessed")


def programme(inventory, allocation, args):
    rows = {name: dict(kind=unit["kind"], assignment=unit["assignment"], issue=unit["issue"],
                       tasks={}, release="unassessed")
            for name, unit in inventory["units"].items()}
    work = allocation.pop("work")
    allocation["stale_verdicts"] = sum(len(t.get("stale", [])) for t in work.values())
    allocation["excluded"] = {key: t["disposition"]["exclusion"] for key, t in work.items()
                              if "exclusion" in t.get("disposition", {})}
    allocation["journal"] = "supplied" if args.journal else "initial"
    for key, task in work.items():
        rows[task["unit"]]["tasks"][key] = assignment(task)
    books = editions(inventory, rows)
    returns = groups(inventory["units"], rows)
    comparison = census(inventory, args.compare) if args.compare else None
    result = decision(rows, returns["changes"] or (comparison and comparison["findings"]))
    offers = []
    for key in allocation["next"]:
        task = work[key]
        offers.append(dict(key=key, issue=task["issue"], assignment=task["assignment"],
                           **rows[task["unit"]]["tasks"][key]))
    result.update(offers=offers, obligations=obligations(rows), groups=returns, census=comparison,
                original=inventory["counts"], allocation=allocation,
                openings="all-closed-simulation" if args.assume_openings_closed else "unassessed",
                editions=books)
    if args.summary:
        for report in books.values():
            for section in ("blueprint", "formal", "review", "release", "unsolved"):
                del report[section]
        result["groups"] = dict(original_ids=returns["original_ids"], changed_ids=len(returns["changes"]))
    else:
        result["rows"] = {k: rows[k] for k in args.unit} if args.unit else rows
    return result


def miniature(args, replay):
    """The two bounded readings are fictional units. Never admit them to the live ledger."""
    from work_coverage import digest
    from work_rehearsal import rehearse

    rehearsal = rehearse(ROOT / "tests/fixtures/work/merge-simulation.jsonl")
    citation = rehearsal["reading"]["citation"]
    steps = [citation["from"], citation["to"]]
    targets = {"proof": [s["proof"] for s in steps], "join": ["gluing.html#comparison"]}
    expected = {
        "proof": ("pinned-import", [f"{s['proof']}#{s['step']}" for s in steps] + ["prerequisites"]),
        "join": ("integrated-checks", ["attempt", "transfer", "return", "inquiry-scope"]),
    }
    units = {unit: dict(assignment="M098", issue=266, kind="investigation", task=f"Check the {unit}")
             for unit in expected}
    allocation = replay(units, args)
    revision = digest(["library/study/gluing.html", "library/study/reader.js", "library/study/reader.css",
                       "library/atoms/techniques/tech.carry-over-by-analogy.yaml",
                       "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"])
    evidence = {}
    tasks = {}
    contributors = {actor.strip().casefold() for t in allocation["work"].values()
                    for actor in t.get("contributors", [])}
    reviewers = set()
    for unit, (build, readings) in expected.items():
        task = allocation["work"][f"M098/{unit}/survey/investigation"]
        tasks[unit] = assignment(task)
        if task["state"] != "finished" or task.get("blocked_by"):
            evidence[unit] = tasks[unit]
            continue
        if sorted(task.get("intended_ids", [])) != sorted(targets[unit]):
            evidence[unit] = dict(state="disputed", role="writer",
                                  next=f"Reconcile the exact targets {', '.join(targets[unit])}.")
        if review := task.get("independent_review"):
            actor = review["actor"].strip().casefold()
            if actor in contributors or actor in reviewers:
                evidence[unit] = dict(state="disputed", role="reviewer",
                                       next="Obtain a fresh reading independent of both contributions.")
            reviewers.add(actor)
        for field, role, names in [("writer_briefed", "verifier", [build]),
                                   ("independent_review", "reviewer", readings)]:
            check = task.get(field, {})
            checks = check.get("checks", {})
            if not isinstance(checks, dict):
                raise ValueError(f"{unit}: record checks by name")
            for name in sorted(set(names).union(checks)):
                state = checks.get(name, "missing")
                if check and check["revision"] != revision:
                    state = "stale"
                # A further demand can block, but cannot supply another reader’s check.
                key = name if name in names else f"{unit}/{field}/{name}"
                evidence[key] = dict(state=state, role=role, next=f"Recheck {name} on the gluing revision.")
    # Only the bounded simulation has a release reading. Real M011 units
    # currently have no indexed whole-unit verdict, even after M012 review.
    release = "complete" if evidence.get("inquiry-scope", {}).get("state") == "passed" else "unassessed"
    result = decision({"gluing": dict(tasks=tasks, evidence=evidence, release=release)})
    result.update(simulation=True, reading=rehearsal["reading"], revision=revision,
                  remaining={k: v for k, v in evidence.items() if v["state"] != "passed"})
    return result
