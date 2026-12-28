"""What the designs say about the way to a goal: the numbers on the start page. Run from the root of the repository."""
import collections
import glob
import statistics

import yaml

D = {}
for f in sorted(glob.glob("docs/proposals/levels/designs/*.yaml")):
    name = f.split("/")[-1][:-5]
    for r in yaml.safe_load(open(f))["readings"]:
        D[f"{name}/{r['id']}"] = [x for x in (r.get("needs") or {})]
need = {k: [x for x in v if x in D] for k, v in D.items()}
of = lambda k: k.split("/")[0]
size = collections.Counter(map(of, D))


def under(k, seen):
    for a in need[k]:
        if a not in seen:
            seen.add(a)
            under(a, seen)
    return seen


way = {k: under(k, set()) | {k} for k in D}
goals = [k for k in D if len(way[k]) >= 10]
rows = []
for g in goals:
    met = collections.Counter(map(of, way[g]))
    rows.append((len(way[g]), len(met), sum(m == size[q] for q, m in met.items())))
print(len(size), "inquiries,", len(D), "readings,", len(goals), "goals with at least nine readings under them")
print("median: readings, inquiries met, inquiries met whole:", [statistics.median(c) for c in zip(*rows)])
print("small-groups/order-pq:", len(way["small-groups/order-pq"]) - 1, "readings come first")

# Inquiries that need each other in a circle.
links = {q: {of(a) for k in D if of(k) == q for a in need[k]} - {q} for q in size}


def reach(q):
    seen, todo = set(), [q]
    while todo:
        for x in links[todo.pop()] - seen:
            seen.add(x)
            todo.append(x)
    return seen


far = {q: reach(q) for q in size}
circles = {frozenset({q} | {x for x in far[q] if q in far[x]}) for q in size if q in far[q]}
print("circles:", sorted((sorted(c) for c in circles), key=len, reverse=True))
