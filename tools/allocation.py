"""Reproducible work selection for #170 §VII."""
from collections import Counter
from copy import deepcopy
import re

# First inspection questions. Each leaves the rest of its unit in scope.
OPENING = {
    "A.xVIII.1.24": "Compare the object and morphism tests for faithful exactness across pp. 522–523",
    "B.p047-050": "Supply the omitted proof of 2.13 on PDF 47 (Hausdorff quotient presentation), then survey the remaining occurrences",
    "R.x1.6": "Prove the assertion about a unique left identity. Check the pairing with answer 7 separately",
    "G.actions.030": "Inspect the orbit–stabiliser coset bijection and its consumer, then assess all remaining IDs",
}


def initial_work(units):
    work = {}
    for unit, item in units.items():
        route = "source" if item["kind"] in ("passage", "exercise") else item["kind"]
        key = f"{item['assignment']}/{unit}/survey/{route}"
        work[key] = dict(item, unit=unit, state="open", role="writer",
                         task=OPENING.get(unit, item["task"]))
        if "continuations" in item:
            work[key]["backlinks"] = [f"{units[u]['assignment']}/{u}/survey/source"
                                      for u in item["continuations"]]
    return work


def shared_indexes(work):
    """Keep both contributions visible even when the offer list is filtered."""
    indexes = {}
    for key, task in work.items():
        claims = [task["claim"]] if task["state"] == "claimed" else []
        if "head" in task:
            claims.extend(e for e in task["history"] if e["id"] == task["head"]["claim"])
        for claim in claims:
            for path in claim.get("indexes", []):
                by_branch = indexes.setdefault(path, {})
                by_branch.setdefault(claim["branch"], set()).add(key)
    return {path: {branch: sorted(keys) for branch, keys in branches.items()}
            for path, branches in indexes.items() if len(branches) > 1}


def frontier(work, args, displaced_builds):
    if args.limit < 1:
        raise ValueError("limit must be positive")
    choices = set(args.unit)
    unknown = choices.difference(task["unit"] for task in work.values())
    if unknown:
        raise ValueError(f"unknown unit {sorted(unknown)[0]}")
    if set(args.sources) - set("SLRFAB"):
        raise ValueError("sources must be edition codes SLRFAB")
    selected = {}
    for key, task in work.items():
        unit = task["unit"]
        if choices and unit not in choices:
            continue
        if task["state"] == "open" and task["kind"] in ("passage", "exercise") and unit[0] not in args.sources:
            task = dict(task, state="missing-source")
        if task["state"] == "claimed" and not independent(task, task["claim"]["actor"]):
            task = dict(task, review_conflict=task["claim"]["id"])
        selected[key] = task

    def priority(key):
        task = selected[key]
        unit = task["unit"]
        rank = list(OPENING).index(unit) if unit in OPENING else len(OPENING)
        # Finish readings and repairs first, then builds and fresh surveys.
        return ({"reviewer": 0, "writer": 1, "verifier": 2}[task["role"]]
                if "head" in task else 3), rank, key

    role = getattr(args, "role", None)
    actor = getattr(args, "actor", None)
    available = sorted((k for k, v in selected.items() if v["state"] == "open"
                        and (not role or v["role"] == role)
                        and (not actor or independent(v, actor))), key=priority)
    offers = available[:args.limit]
    assigned = {}
    for key, task in selected.items():
        if task["state"] == "claimed":
            assigned.setdefault(task["claim"]["actor"], []).append(key)
    active_build = next((t["claim"] for t in work.values() if t["state"] == "claimed"
                         and t["claim"]["role"] == "verifier"), None)
    if not active_build and displaced_builds:
        active_build = next(iter(displaced_builds.values()))["claim"]
    return dict(next=offers, assigned=assigned, active_build=active_build,
                shared_indexes=shared_indexes(work), displaced_builds=displaced_builds,
                counts=Counter(x["state"] for x in selected.values()),
                work=selected if choices or args.all else {k: selected[k] for k in offers})


def text(event, *fields):
    for field in fields:
        if not isinstance(event[field], str) or not event[field].strip():
            raise ValueError(f"{field} must be a non-empty string")


def check_targets(event):
    if type(event["issue"]) is not int or event["issue"] < 1:
        raise ValueError("invalid issue")
    if not isinstance(event["ids"], list) or not event["ids"] or not all(
            isinstance(i, str) and i.strip() for i in event["ids"]):
        raise ValueError("list the intended IDs")


def split(work, event):
    key = event["key"]
    task = work[key]
    if not isinstance(event["parts"], list) or not event["parts"]:
        raise ValueError("name every residual before splitting")
    if task["kind"] == "return":
        batches = [part.get("ids") for part in event["parts"]]
        if (not all(isinstance(batch, list) and batch for batch in batches)
                or Counter(i for batch in batches for i in batch) != Counter(task["ids"])):
            raise ValueError("partition the full ID list among the residuals")
    children = []
    for part in event["parts"]:
        text(part, "demand", "route", "task")
        if not all(re.fullmatch(r"[a-z0-9][a-z0-9.-]*", part[k]) for k in ("demand", "route")):
            raise ValueError("use stable slugs for demand and route")
        child = f"{task['assignment']}/{task['unit']}/{part['demand']}/{part['route']}"
        if child in work:
            raise ValueError(f"duplicate work {child}")
        work[child] = {k: v for k, v in task.items()
                       if k not in ("claim", "checkpoints", "recoveries", "contributors")}
        work[child].update(state="open", parent=key, task=part["task"])
        if task["kind"] == "return":
            work[child]["ids"] = part["ids"]
        children.append(child)
    task.update(state="split", parts=children)


def independent(task, actor):
    if task["role"] != "reviewer":
        return True
    return all(actor.strip().casefold() != name.strip().casefold()
               for name in task.get("contributors", []))


def handoff(task):
    if "head" in task:
        return task["role"], task["head"]["revision"], frozenset(task["intended_ids"])


def check_assignment(task, event):
    if event["role"] != task["role"]:
        raise ValueError(f"expected a {task['role']} claim")
    if "head" in task:
        if event["revision"] != task["head"]["revision"]:
            raise ValueError("stale revision")
        if set(event["ids"]) != set(task["intended_ids"]):
            raise ValueError("claim the exact intended IDs")
        if not independent(task, event["actor"]):
            raise ValueError("need an independent reviewer, free of authorship and writer briefing")


def submit(task, event):
    text(event, "revision", "scope", "evidence")
    if event["type"] == "head":
        head = task["head"]
        if head["actor"] != event["actor"] or head["claim"] != event["claim"]:
            raise ValueError("the head must be updated by its author")
        if event["supersedes"] != head["id"]:
            raise ValueError("supersedes must identify the current head")
    else:
        author = task.pop("claim")
        task.setdefault("history", []).append(author)
        task.update(intended_ids=author["ids"], reservation=author["id"])
    if "head" in task:
        if event["revision"] == task["head"]["revision"]:
            raise ValueError("a repair requires a new revision")
        for field in ("writer_briefed", "independent_review"):
            if field in task:
                task.setdefault("stale", []).append(task.pop(field))
    task["history"].append(event)
    task.update(head=event, owner_acceptance="unassessed")
    if "claim" in task:
        task["stale_assignment"] = task["claim"]["id"]
    else:
        task.update(state="open", role="verifier")


def verdict(task, event):
    # A later briefing on another branch can disqualify an assigned reader.
    check_assignment(task, task["claim"])
    expected = {"verifier": "verify", "reviewer": "review", "writer": "submit"}[task["role"]]
    if event["type"] != expected or expected == "submit":
        raise ValueError(f"expected a {expected} event for this claim")
    text(event, "revision", "scope", "evidence", "exclusions")
    if event["revision"] != task["head"]["revision"]:
        raise ValueError("stale revision")
    if event["result"] not in ("passed", "changes"):
        raise ValueError("invalid result")
    task["history"].extend([task.pop("claim"), event])
    if expected == "verify":
        task.update(state="open", role="reviewer", writer_briefed=event)
    else:
        text(event, "findings", "resolution")
        task.update(state="finished", independent_review=event)
    if event["result"] == "changes":
        text(event, "findings")
        task.update(state="open", role="writer")


def advance(work, event, blocked):
    key, kind = event["key"], event["type"]
    task = work[key]
    if kind == "head":
        submit(task, event)
        return
    if task["state"] != "claimed" or task["claim"]["id"] != event["claim"]:
        raise ValueError(f"{key} needs a live matching claim")
    if kind != "recover" and task["claim"]["actor"] != event["actor"]:
        raise ValueError(f"{key} belongs to another worker")
    if kind == "recover":
        text(event, "checks")
        last = task.get("checkpoints", [{}])[-1]
        if (event["checkpoint"] != last.get("id") or last.get("claim") != event["claim"]
                or event["at"] < last["expires"]):
            raise ValueError("need the latest expired checkpoint for this claim")
        if event["claims_inactive"] is not True or event["branch_inactive"] is not True:
            raise ValueError("confirm both the claim and branch are inactive")
    if kind == "withdraw":
        text(event, "remaining")
    if kind in ("recover", "withdraw"):
        if task["claim"]["role"] == "verifier" and event.get("build_inactive") is not True:
            raise ValueError("confirm the build is inactive")
        former = task.pop("claim")
        task.setdefault("recoveries", []).append(dict(event, former_claim=former))
        if task.pop("stale_assignment", None):
            task["role"] = "verifier"
        task["state"] = "open"
        return
    if "stale_assignment" in task and kind != "checkpoint":
        raise ValueError("stale assignment on a changed head")
    if blocked and kind != "checkpoint":
        raise ValueError(f"{key} blocked by {blocked}")
    if kind == "checkpoint":
        text(event, "remaining", "revision")
        if task["role"] != "writer" and event["revision"] != task["claim"]["revision"]:
            raise ValueError("checkpoint the assigned revision")
        if type(event["expires"]) is not int or event["expires"] <= event["at"]:
            raise ValueError("checkpoint expiry must be later than its timestamp")
        task.setdefault("checkpoints", []).append(event)
    elif kind == "submit" and task["role"] == "writer":
        submit(task, event)
    elif "head" in task:
        verdict(task, event)
    elif kind == "split":
        split(work, event)
    elif kind == "finish":
        text(event, "evidence")
        if "exclusion" in event:
            text(event, "exclusion")
        task.update(state="finished", disposition=event)
    else:
        raise ValueError("unknown event type")


def reconcile(units, events):
    work = initial_work(units)
    conflicts = {}
    rejected = {}
    displaced_children = {}
    displaced_handoffs = {}
    displaced = {}
    owners = {}
    contributors = {}
    holds = {}
    build = None
    displaced_builds = {}

    # Keep the actual shared IDs. Their owners can change or release the work.
    overlaps = {}

    def refresh_contributors(key, task):
        subjects = [key, *task.get("intended_ids", ())]
        names = {name for subject in subjects for name in contributors.get(subject, ())}
        if names:
            task["contributors"] = sorted(names)

    def blockers(key, targets, *, check_owners=False):
        targets = set(targets).union(overlaps.get(key, ()))
        blocked = [i for i, hold in holds.items() if not targets.isdisjoint(hold["ids"])]
        if check_owners:
            reservation = work[key].get("reservation")
            blocked.extend(sorted({owners[i] for i in targets if i in owners
                                   and owners[i] != reservation}))
            if work[key]["role"] == "verifier":
                if build:
                    blocked.append(build)
                blocked.extend(displaced_builds)
        return blocked

    for event in events:
        text(event, "type", "id", "actor")
        if type(event["at"]) is not int or event["at"] < 0:
            raise ValueError("at must be a nonnegative UTC second")
        if event["type"] == "claim":
            text(event, "role", "branch", "revision", "overlap")
            check_targets(event)
            indexes = event.get("indexes", [])
            if not isinstance(indexes, list) or not all(isinstance(i, str) and i.strip() for i in indexes):
                raise ValueError("list the shared indexes as paths")
        elif event["type"] == "hold":
            text(event, "reason")
            check_targets(event)
    for event in sorted(events, key=lambda e: (e["at"], e["type"] == "claim",
                                               e.get("issue", 0), e["id"])):
        kind = event["type"]
        if kind == "hold":
            holds[event["id"]] = event
            continue
        if kind == "release":
            text(event, "evidence")
            holds.pop(event["hold"])
            continue
        key = event["key"]
        # Register writers and briefed verifiers before resolving races. A
        # displaced branch can introduce the same ID under a different key.
        if kind == "claim" and event["role"] in ("writer", "verifier"):
            for subject in (key, *event["ids"]):
                contributors.setdefault(subject, set()).add(event["actor"])
        # Validate a losing branch in isolation. Keep even its later splits and
        # child claims available without taking IDs or credit from the winner.
        if kind == "claim":
            previous = displaced_children.get(key) if key not in work else None
            # Claims following a submit, repair or verdict use the same key.
            # A fresh live child takes its first writer before it has a head.
            # Later stages match the exact live revision and intended IDs.
            live = work.get(key, {})
            fresh_writer = (event["role"] == "writer" and live.get("state") == "open"
                            and "head" not in live)
            requested = event["role"], event["revision"], frozenset(event["ids"])
            if not fresh_writer and requested != handoff(live):
                previous = displaced_handoffs.get((key, requested), previous)
        else:
            previous = event["claim"]
        if previous in rejected:
            losing, branch = rejected[previous]
            root = losing["id"]
            refresh_contributors(key, branch[key])
            if kind == "claim":
                # Each contender has its own dependent records. The split's
                # child remains a template for every claim on that child.
                check_assignment(branch[key], event)
                child = dict(deepcopy(branch[key]), state="claimed", claim=event)
                rejected[event["id"]] = losing, {**branch, key: child}
            else:
                advance(branch, event, [])
                # Losing a race cannot stop a process already using the cache.
                if kind == "checkpoint" and branch[key]["claim"]["role"] == "verifier":
                    displaced_builds[previous] = dict(claim=branch[key]["claim"], checkpoint=event)
                elif kind in ("verify", "recover", "withdraw"):
                    displaced_builds.pop(previous, None)
                if kind == "split":
                    for child in branch[key]["parts"]:
                        displaced_children[child] = previous
                elif branch[key]["state"] == "open" and "head" in branch[key]:
                    displaced_handoffs[key, handoff(branch[key])] = previous
            displaced.setdefault(root, [losing]).append(event)
            conflicts[event["id"]] = conflicts[root]
            continue
        task = work[key]
        refresh_contributors(key, task)
        if kind == "claim":
            check_assignment(task, event)
            targets = [key, *event["ids"], *task.get("ids", [])]
            blocked = blockers(key, targets, check_owners=task["state"] == "open")
            if task["state"] != "open":
                blocked.append(owners[key])
            if blocked:
                if task["state"] == "open":
                    shared = overlaps.setdefault(key, set())
                    shared.update(i for i in targets if i in owners)
                    for hold in holds.values():
                        shared.update(set(targets).intersection(hold["ids"]))
                conflicts[event["id"]] = blocked[0]
                branch = dict(deepcopy(task), state="claimed", claim=event, checkpoints=[])
                rejected[event["id"]] = event, {key: branch}
                continue
            task.update(state="claimed", claim=event)
            if event["role"] == "verifier":
                build = event["id"]
            if "head" in task:
                task["reservation"] = event["id"]
            for target in targets:
                owners[target] = event["id"]
            continue
        targets = {*task.get("claim", {}).get("ids", []), *task.get("ids", [])} - {key}
        advance(work, event, blockers(key, targets | {key}))
        if event["claim"] == build and task["state"] != "claimed":
            build = None
        if kind in ("split", "recover", "withdraw") and "head" not in task:
            for target in targets:
                owners.pop(target)
            if kind in ("recover", "withdraw"):
                owners.pop(key)
    for key, task in work.items():
        refresh_contributors(key, task)
        targets = {key, *task.get("ids", []), *task.get("claim", {}).get("ids", []),
                   *task.get("intended_ids", [])}
        blocked = blockers(key, targets, check_owners=task["state"] == "open")
        if blocked:
            task.update(blocked_by=blocked)
            if task["state"] == "open":
                task["state"] = "blocked"
    return work, conflicts, holds, displaced, displaced_builds
