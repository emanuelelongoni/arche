"""Reproducible work selection for #170 §VII."""
from collections import Counter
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
        work[key] = dict(item, unit=unit, state="open", task=OPENING.get(unit, item["task"]))
        if "continuations" in item:
            work[key]["backlinks"] = [f"{units[u]['assignment']}/{u}/survey/source"
                                      for u in item["continuations"]]
    return work


def frontier(work, args):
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
        if task["state"] == "open" and unit[1:3] in (".x", ".p") and unit[0] not in args.sources:
            task = dict(task, state="missing-source")
        selected[key] = task

    def priority(key):
        unit = selected[key]["unit"]
        rank = list(OPENING).index(unit) if unit in OPENING else len(OPENING)
        return rank, key

    available = sorted((k for k, v in selected.items() if v["state"] == "open"), key=priority)
    offers = available[:args.limit]
    assigned = {}
    for key, task in selected.items():
        if task["state"] == "claimed":
            assigned.setdefault(task["claim"]["actor"], []).append(key)
    return dict(next=offers, assigned=assigned, counts=Counter(x["state"] for x in selected.values()),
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
        work[child] = {k: v for k, v in task.items() if k not in ("claim", "checkpoints", "recoveries")}
        work[child].update(state="open", parent=key, task=part["task"])
        if task["kind"] == "return":
            work[child]["ids"] = part["ids"]
        children.append(child)
    task.update(state="split", parts=children)


def advance(work, event, blocked):
    key, kind = event["key"], event["type"]
    task = work[key]
    if task["state"] != "claimed" or task["claim"]["id"] != event["claim"]:
        raise ValueError(f"{key} needs a live matching claim")
    if kind == "recover":
        text(event, "checks")
        last = task.get("checkpoints", [{}])[-1]
        if (event["checkpoint"] != last.get("id") or last.get("claim") != event["claim"]
                or event["at"] < last["expires"]):
            raise ValueError("need the latest expired checkpoint for this claim")
        if event["claims_inactive"] is not True or event["branch_inactive"] is not True:
            raise ValueError("confirm both the claim and branch are inactive")
        former = task.pop("claim")
        task.setdefault("recoveries", []).append(dict(event, former_claim=former))
        task["state"] = "open"
        return
    if task["claim"]["actor"] != event["actor"]:
        raise ValueError(f"{key} belongs to another author")
    if blocked and kind in ("finish", "split"):
        raise ValueError(f"{key} blocked by {blocked}")
    if kind == "checkpoint":
        text(event, "remaining", "revision")
        if type(event["expires"]) is not int or event["expires"] <= event["at"]:
            raise ValueError("checkpoint expiry must be later than its timestamp")
        task.setdefault("checkpoints", []).append(event)
    elif kind == "split":
        split(work, event)
    elif kind == "finish":
        text(event, "evidence")
        task.update(state="finished", disposition=event)
    else:
        raise ValueError("unknown event type")


def reconcile(units, events):
    work = initial_work(units)
    conflicts = {}
    rejected = {}
    displaced_children = {}
    displaced = {}
    owners = {}
    holds = {}

    # Keep the actual shared IDs. Their owners can change or release the work.
    overlaps = {}

    def blockers(key, targets, *, check_owners=False):
        targets = set(targets).union(overlaps.get(key, ()))
        blocked = [i for i, hold in holds.items() if not targets.isdisjoint(hold["ids"])]
        if check_owners:
            blocked.extend(sorted({owners[i] for i in targets if i in owners}))
        return blocked

    for event in events:
        text(event, "type", "id", "actor")
        if type(event["at"]) is not int or event["at"] < 0:
            raise ValueError("at must be a nonnegative UTC second")
        if event["type"] == "claim":
            text(event, "role", "branch", "revision", "overlap")
            check_targets(event)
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
        # Validate a losing branch in isolation. Keep even its later splits and
        # child claims available without taking IDs or credit from the winner.
        if kind == "claim":
            previous = displaced_children.get(key) if key not in work else None
        else:
            previous = event["claim"]
        if previous in rejected:
            losing, branch = rejected[previous]
            root = losing["id"]
            if kind == "claim":
                # Each contender has its own dependent records. The split's
                # child remains a template for every claim on that child.
                child = dict(branch[key], state="claimed", claim=event)
                rejected[event["id"]] = losing, {**branch, key: child}
            else:
                advance(branch, event, [])
                if kind == "split":
                    for child in branch[key]["parts"]:
                        displaced_children[child] = previous
            displaced.setdefault(root, [losing]).append(event)
            conflicts[event["id"]] = conflicts[root]
            continue
        task = work[key]
        if kind == "claim":
            targets = [key, *event["ids"], *task.get("ids", [])]
            blocked = blockers(key, targets, check_owners=True)
            if blocked:
                if task["state"] == "open":
                    shared = overlaps.setdefault(key, set())
                    shared.update(i for i in targets if i in owners)
                    for hold in holds.values():
                        shared.update(set(targets).intersection(hold["ids"]))
                conflicts[event["id"]] = blocked[0]
                branch = dict(task, state="claimed", claim=event, checkpoints=[], recoveries=[])
                rejected[event["id"]] = event, {key: branch}
                continue
            task.update(state="claimed", claim=event)
            for target in targets:
                owners[target] = event["id"]
            continue
        targets = {*task.get("claim", {}).get("ids", []), *task.get("ids", [])} - {key}
        advance(work, event, blockers(key, targets | {key}))
        if kind in ("split", "recover"):
            for target in targets:
                owners.pop(target)
            if kind == "recover":
                owners.pop(key)
    for key, task in work.items():
        targets = {key, *task.get("ids", []), *task.get("claim", {}).get("ids", [])}
        blocked = blockers(key, targets, check_owners=task["state"] == "open")
        if blocked:
            task.update(blocked_by=blocked)
            if task["state"] == "open":
                task["state"] = "blocked"
    return work, conflicts, holds, displaced
