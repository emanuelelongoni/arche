#!/usr/bin/env python3
"""Check the drills in library/drills, and let Lean write the lists behind those whose numbers change.

    python3 tools/drills.py            check the files, and work every row of every list out again
    python3 tools/drills.py --write    let Lean print the lists first (needs a built Mathlib); names may follow
    python3 tools/drills.py --open     name the drills that have no certificate yet

The second calculation shares nothing with Lean. It reads a row as the reader sees it, so it also finds what the
theorem does not speak about: a sign, or a cycle written wrongly. The format is described in library/drills/README.md.
"""
import itertools as it
import json
import math
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[1]
DRILLS = ROOT / "library/drills"
FORMS = {"yesno", "choice", "numbers", "fault", "make", "tool"}
CAPABILITIES = {"read", "state", "recognise", "apply", "select", "reconstruct", "explain"}
PERMUTATIONS = {"same", "members", "apart"}

# ---------------------------------------------------------------- permutations, from the definitions


def mul(a, b):
    """b first, then a. Permutations are tuples of the images of 0, 1, …"""
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def even(p):
    return sum(p[i] > p[j] for i, j in it.combinations(range(len(p)), 2)) % 2 == 0


S3 = set(it.permutations(range(3)))
S4 = set(it.permutations(range(4)))
GROUPS = {"S_3": S3, "A_4": {p for p in S4 if even(p)},
          "D_4": {p for p in S4 if all((p[i] - p[(i + 1) % 4]) % 4 != 2 for i in range(4))}}


def perm(text, n):
    """Read a product of disjoint cycles as it is printed."""
    p = list(range(n))
    if text != "e":
        if not re.fullmatch(r"(\(\d(\\,\d)+\))+", text):
            raise AssertionError(f"unreadable permutation {text!r}")
        seen = [int(d) for d in re.findall(r"\d", text)]
        assert len(seen) == len(set(seen)) and max(seen) <= n, f"cycles not disjoint: {text!r}"
        for cycle in re.findall(r"\(([^)]*)\)", text):
            v = [int(x) - 1 for x in cycle.split("\\,")]
            for x, y in zip(v, v[1:] + v[:1]):
                p[x] = y
    return tuple(p)


def listed(text, n):
    items = [perm(x, n) for x in text.split(", ")]
    assert len(items) == len(set(items)), "an element is listed twice"
    return set(items)


def subgroup(H, G):
    return bool(H) and H <= G and all(mul(a, inv(b)) in H for a in H for b in H)


def subgroups(G):
    """All of them: in these groups two elements always generate."""
    found = set()
    for a, b in it.product(G, G):
        S = {a, b}
        while True:
            new = S | {mul(x, y) for x in S for y in S}
            if new == S:
                break
            S = new
        found.add(frozenset(S))
    return found


left = lambda g, H: {mul(g, h) for h in H}
right = lambda H, g: {mul(h, g) for h in H}
conj = lambda g, H: {mul(mul(g, h), inv(g)) for h in H}

# ---------------------------------------------------------------- one check for each family
# Each gets the slots and the row, asserts, and returns what names the case, so that none is missing or double.


def group_of(s):
    G = GROUPS[s["G"]]
    n = len(next(iter(G)))
    H = listed(s["H"], n)
    assert subgroup(H, G), "H is not a subgroup"
    return G, n, H


def same(s, row):
    G, n, H = group_of(s)
    a, b = perm(s["a"], n), perm(s["b"], n)
    assert {a, b} <= G
    eq, other = left(a, H) == left(b, H), right(H, a) == right(H, b)
    assert row["answer"] == eq and perm(s["p"], n) == mul(inv(a), b) and perm(s["q"], n) == mul(a, inv(b))
    assert row["variant"] == ("yes" if eq else "no") + ("" if eq == other else "-other")
    # In A4 the list holds each pair once.
    return s["G"], frozenset(H), frozenset((a, b)) if s["G"] == "A_4" else (a, b)


def same_cases():
    for name, G in GROUPS.items():
        e = tuple(range(len(next(iter(G)))))
        for H in subgroups(G):
            if 1 < len(H) < len(G):
                for a, b in it.permutations(G, 2):
                    if a != e and (name != "A_4" or b != e):
                        yield name, H, frozenset((a, b)) if name == "A_4" else (a, b)


def members(s, row):
    G, n, H = group_of(s)
    g = perm(s["g"], n)
    coset = left(g, H) if row["variant"] == "left" else right(H, g)
    shown = [perm(o.strip("$"), n) for o in row["options"]]
    assert set(shown) == G and len(shown) == len(G)
    assert {shown[i] for i in row["answer"]} == coset
    lines = [re.fullmatch(r"(.+)\\cdot (.+) = (.+)", x).groups() for x in s["products"].split(",\\; ")]
    lines = [[perm(x, n) for x in line] for line in lines]
    assert all(mul(x, y) == z for x, y, z in lines) and {z for _, _, z in lines} == coset
    assert all((x == g and y in H) if row["variant"] == "left" else (x in H and y == g) for x, y, _ in lines)
    return s["G"], frozenset(H), g, row["variant"]


def members_cases():
    for name in ("S_3", "D_4"):
        for H in subgroups(GROUPS[name]):
            if len(H) in (2, 3):
                for g in GROUPS[name] - H:
                    yield from ((name, H, g, side) for side in ("left", "right"))


def apart(s, row):
    G, n, H = group_of(s)
    g = perm(s["g"], n)
    sets = {"left": left(g, H), "right": right(H, g), "conjugate": conj(g, H)}
    shown = [listed(re.fullmatch(r"\$\\lbrace (.*) \\rbrace\$", o).group(1), n) for o in row["options"]]
    names = {"left": "That is $gH$.", "right": "That is $Hg$.", "conjugate": "That is $gHg^{-1}$."}
    assert g in G and len(shown) == 3 and len({frozenset(x) for x in shown}) == 3
    for i, x in enumerate(shown):
        which = [k for k, v in sets.items() if v == x]
        assert len(which) == 1 and (which[0] == row["variant"]) == (i == row["answer"])
        assert row["notes"][i] == ("" if i == row["answer"] else names[which[0]])
    return s["G"], frozenset(H), g, row["variant"]


def apart_cases():
    for name, G in GROUPS.items():
        for H in subgroups(G):
            if len(H) in (2, 3):
                for g in G:
                    if len({frozenset(x) for x in (left(g, H), right(H, g), conj(g, H))}) == 3:
                        yield from ((name, H, g, v) for v in ("left", "right", "conjugate"))


ints = lambda text: [int(x) for x in text.split(", ")]


def count(s, row):
    n, d = int(s["n"]), int(s["d"])
    H = {x for x in range(n) if x % d == 0}
    cosets = {frozenset((x + h) % n for h in H) for x in range(n)}
    assert ints(s["H"]) == sorted(H) and row["answer"] == [len(cosets), len(H)]
    assert (int(s["last"]), int(s["size"])) == (len(cosets) - 1, len(H))
    return n, d


count_cases = lambda: ((n, d) for n in range(6, 25) for d in range(2, n) if n % d == 0)


def relation(s, row):
    n, S = int(s["n"]), set(ints(s["S"]))
    R = {(a, b) for a in range(n) for b in range(n) if (b - a) % n in S}
    holds = [all((a, a) in R for a in range(n)), all((b, a) in R for a, b in R),
             all((a, c) in R for a, b in R for x, c in R if b == x)]
    assert row["answer"] == ([i for i in range(3) if holds[i]] or [3])
    assert row["variant"] == ("subgroup" if all(holds) else "other")
    assert s["refl"] == ("$0$ is in $S$, so each $a$ is related to itself." if holds[0]
                         else "$0$ is not in $S$, so nothing is related to itself.")
    if holds[1]:
        assert s["sym"] == "$S$ contains the negative of each of its elements."
    else:
        x, y, *rest = map(int, re.fullmatch(
            r"\$(\d+)\$ is in \$S\$ and \$-(\d+) = (\d+)\$ is not: \$0 \\sim (\d+)\$ but not \$(\d+) \\sim 0\$\.",
            s["sym"]).group(1, 3, 2, 4, 5))
        assert set(rest) == {x} and x in S and y not in S and (x + y) % n == 0
    if holds[2]:
        assert s["trans"] == "$S$ is closed under addition."
    else:
        m = re.fullmatch(r"\$(\d+)\$ and \$(\d+)\$ are in \$S\$ and their sum \$(\d+)\$ is not\.", s["trans"])
        m = m or re.fullmatch(r"\$(\d+)\$ is in \$S\$ and \$\1 \+ (\d+) = (\d+)\$ is not\.", s["trans"])
        x, y, z = map(int, m.groups())
        assert x in S and y in S and z not in S and (x + y - z) % n == 0
    return n, frozenset(S)


relation_cases = lambda: ((n, frozenset(S)) for n in (5, 6) for k in range(1, 5) for S in it.combinations(range(n), k))


def missed(s, row):
    X, Y, m = int(s["X"]), int(s["Y"]), int(s["m"])
    image = {x // m for x in range(X)}
    assert X % m == 0 and len(image) == int(s["i"]) and len(set(range(Y)) - image) == int(s["r"])
    assert row["answer"] == [int(s["r"])]
    return m, len(image), Y - len(image)


missed_cases = lambda: it.product(range(2, 7), range(3, 8), range(1, 5))


def uniform(s, row):
    n, kind = int(s["n"]), row["variant"].split("-")[0]
    f = (lambda x: int(s["k"]) * x % n) if kind == "multiple" else (lambda x: x * x % n)
    fibres = {}
    for x in range(n):
        if kind != "units" or math.gcd(x, n) == 1:
            fibres.setdefault(f(x), []).append(x)
    equal = len({len(v) for v in fibres.values()}) == 1
    assert row["answer"] == equal and (kind != "square" or row["variant"] == ("square-yes" if equal else "square-no"))
    assert s["fibres"] == "; ".join(f"${v}$ comes from ${', '.join(map(str, fibres[v]))}$" for v in sorted(fibres))
    return kind, n, int(s.get("k", 0))


def uniform_cases():
    yield from (("square", n, 0) for n in (*range(4, 13), 16))
    yield from (("multiple", n, k) for n in range(5, 13) for k in (2, 3, 4))
    yield from (("units", n, 0) for n in range(5, 13))


def squeeze(s, row):
    n, a, b = int(s["n"]), int(s["a"]), int(s["b"])
    divisors = [d for d in range(1, n + 1) if n % d == 0]
    fit = [d for d in divisors if d % a == 0 and d % b == 0]
    shown = [int(o.strip("$")) for o in row["options"]]
    assert shown == sorted(set(shown)) and set(fit) < set(shown) and ints(s["left"]) == fit
    assert [shown[i] for i in row["answer"]] == fit and set(shown) <= set(divisors) | {a + b, a * b}
    return n, a, b


def squeeze_cases():
    for n in (24, 30, 36, 40, 48, 60, 72, 84, 90, 120):
        ds = [d for d in range(2, 13) if n % d == 0]
        for a, b in it.combinations(ds, 2):
            if b % a and 2 <= sum(d % a == 0 and d % b == 0 for d in range(1, n + 1) if n % d == 0) <= 4:
                yield n, a, b


def tower(s, row):
    a, b, ab = int(s["a"]), int(s["b"]), int(s["ab"])
    window = range(-3 * ab, 3 * ab)
    assert ab == a * b and row["answer"] == [len({x % ab for x in window if (x - c) % a == 0}) for c in (0, 1)]
    return a, b


tower_cases = lambda: it.product(range(2, 10), range(2, 7))


def place(s, row):
    m, T, g, (t, h) = int(s["m"]), ints(s["T"]), int(s["g"]), row["answer"]
    assert sorted(x % m for x in T) == list(range(m)) and (int(s["t"]), int(s["h"])) == (t, h)
    assert [(x, g - x) for x in T if (g - x) % m == 0] == [(t, h)]
    return m, tuple(T), g


def place_cases():
    for m, T in ((3, (0, 1, -1)), (4, (0, 1, 2, -1)), (3, (5, 1, 3)), (2, (0, 7)), (5, (10, 11, 12, 13, 14))):
        yield from ((m, T, g) for g in range(-20, 21) if g not in T)


def euclid(s, row):
    a, b, d, x0, y0 = (int(s[k].strip("()")) for k in ("a", "b", "d", "xs", "ys"))
    n, x, y = row["answer"]
    assert n == d == max(t for t in range(1, b + 1) if a % t == b % t == 0)
    assert a * x + b * y == d and not any((d - a * u) % b == 0 for u in range(x)) and x >= 0
    assert a * x0 + b * y0 == d and row["variant"] == ("shifted" if x0 < 0 else "direct")
    assert (x, y) == ((x0 + b // d, y0 - a // d) if x0 < 0 else (x0, y0))
    assert (s["ys"][0] == "(") == (y0 < 0) and (int(s["bb"]), int(s["aa"])) == (b // d, a // d)
    lines = [tuple(map(int, re.fullmatch(r"(\d+) = (\d+) \\cdot (\d+) \+ (\d+)", t).groups())) for t in s["lines"].split(",\\; ")]
    pair = (a, b)
    for m, q, t, r in lines:
        assert (m, t) == pair and m == q * t + r and 0 < r < t
        pair = (t, r)
    assert pair[0] % pair[1] == 0 and pair[1] == d and len(lines) in (2, 3)
    return a, b


def euclid_cases():
    for a in range(30, 71):
        for b in range(10, a):
            m, n, k = a, b, 0
            while n:
                m, n, k = n, m % n, k + 1
            if k in (3, 4) and 3 <= m <= 9:
                yield a, b


# ---------------------------------------------------------------- the files

errors = []


def fail(where, what):
    errors.append(f"{where}: {what}")


def load(path):
    return yaml.safe_load(path.read_text())


def texts(x):
    if isinstance(x, dict):
        return [t for v in x.values() for t in texts(v)]
    if isinstance(x, list):
        return [t for v in x for t in texts(v)]
    return [x] if isinstance(x, str) else []


def owners():
    skip = {"background.yaml"}
    return {p: load(p) for p in sorted(DRILLS.glob("*.yaml")) if p.name not in skip}


def certificate(where, lean, waiting):
    if not isinstance(lean, dict) or lean.get("status") not in ("open", "certified"):
        return fail(where, "lean needs a status, open or certified")
    if lean["status"] == "open":
        return waiting.append(where)
    path = ROOT / str(lean.get("path"))
    name = str(lean.get("declaration", "")).rsplit(".", 1)
    if not path.is_file():
        fail(where, f"no such certificate: {lean.get('path')}")
    elif not re.search(rf"theorem\s+(\w+\.)*{re.escape(name[-1])}\b", path.read_text()) or \
            f"namespace {name[0]}" not in path.read_text():
        fail(where, f"{lean.get('declaration')} is not in {lean['path']}")
    if not lean.get("scope"):
        fail(where, "a certificate needs a scope")


def check_files():
    atoms = {p.stem for p in (ROOT / "library/atoms").glob("*/*.yaml")}
    readings = {p.stem for p in (ROOT / "library/developments").glob("*.md")}
    background = load(DRILLS / "background.yaml")
    background = set(background.get("background", background))
    families = {p.stem: load(p) for p in sorted((DRILLS / "families").glob("*.yaml"))}
    files, drills, waiting, marks = owners(), {}, [], []
    for path, d in files.items():
        for item in (i for pile in d["piles"] for i in pile["items"]):
            if "id" in item:
                if item["id"] in drills:
                    fail(item["id"], "is defined twice")
                drills[item["id"]] = item
    for path, d in files.items():
        owner = d.get("owner")
        if owner and owner != path.stem:
            fail(path.name, "owner is not the name of the file")
        if owner and owner not in ("practise", "placement") and owner not in atoms | readings:
            fail(path.name, "owner is no atom and no reading")
        for pile in d["piles"]:
            if not pile["items"] or not pile.get("name"):
                fail(path.name, "a pile needs a name and items")
            for item in pile["items"]:
                kinds = [k for k in ("id", "use", "check", "family") if k in item]
                if len(kinds) != 1:
                    fail(f"{path.name}, {pile.get('name')}", "an entry is one of id, use, check, family")
                elif kinds == ["use"] and item["use"] not in drills:
                    fail(path.name, f"uses {item['use']}, which nobody defines")
                elif kinds == ["family"] and item["family"] not in families:
                    fail(path.name, f"no family {item['family']}")
                elif kinds == ["check"]:
                    owner_id, name = item["check"].rsplit(".", 1)
                    if not (ROOT / f"library/developments/{owner_id}/checks/{name}.yaml").is_file():
                        fail(path.name, f"no check {item['check']}")
                    marks.append((path.stem, item["check"], item.get("marks", {})))
    for name, x in drills.items():
        if x.get("form") not in FORMS:
            fail(name, f"unknown form {x.get('form')}")
        n, key = len(x.get("options") or x.get("lines") or x.get("tools") or []), x.get("answer")
        keys = key if isinstance(key, list) else [key]
        if x["form"] == "yesno" and not isinstance(key, bool):
            fail(name, "the answer is true or false")
        if x["form"] == "choice" and not (keys and all(type(k) is int and 0 <= k < n for k in keys)):
            fail(name, "the answer is no place among the options")
        if x["form"] == "choice" and isinstance(key, list) != bool(x.get("many")):
            fail(name, "a list of answers goes with many: true, and nothing else")
        if x.get("notes") and len(x["notes"]) != n:
            fail(name, "there must be one note for each option, empty where there is none")
        if not x.get("explanation"):
            fail(name, "has no explanation")
        certificate(name, x.get("lean"), waiting)
        marks.append((name.rsplit("/", 1)[0], name, x.get("marks", {})))
    for name, f in families.items():
        if f.get("family") != name:
            fail(f"families/{name}", "family is not the name of the file")
        certificate(f"families/{name}", f.get("lean"), waiting)
        for world, needs in f["marks"]["needs_by_world"].items():
            marks.append(("families", f"families/{name}", {**f["marks"], "needs": needs, "world": world}))
    for _, where, m in marks:
        if not m.get("purpose") or m.get("needs") is None or not m.get("world") or m.get("load") not in (1, 2, 3):
            fail(where, "marks need purpose, needs, world and load")
        if "capability" in m and m["capability"] not in CAPABILITIES:
            fail(where, f"no capability {m['capability']}")
        for a in set(m.get("about", [])) - atoms:
            fail(where, f"no atom {a}")
        for b in set(m.get("needs") or []) - background:
            fail(where, f"{b} is not in background.yaml")
    # Whoever lacks something a drill needs must find another drill with the same purpose that needs nothing more.
    free = {m.get("purpose") for _, _, m in marks if m.get("needs") == []}
    for _, where, m in marks:
        if m.get("needs") and m.get("purpose") not in free:
            fail(where, f"needs {', '.join(m['needs'])}, and no drill has the purpose {m['purpose']} without it")
    for path in DRILLS.rglob("*.yaml"):
        for t in texts(load(path)):
            for f in re.findall(r"!\[([\w-]+)\]", t):
                if not (DRILLS / f"figures/{f}.svg").is_file() and not list((ROOT / "library/developments").glob(f"*/figures/{f}.svg")):
                    fail(path.name, f"no figure {f}")
            if t.count("$") % 2:
                fail(path.name, f"odd number of dollar signs: {t[:60]}")
    return families, drills, waiting


def filled(text, slots):
    """The words with the row's slots; a brace that LaTeX needs, as in ^{-1}, is no slot."""
    return re.sub(r"\{([A-Za-z]+)\}", lambda m: slots[m.group(1)] if m.group(1) in slots else m.group(0), text)


def check_bank(name, family):
    path = DRILLS / f"banks/{name}.json"
    if not path.is_file():
        return fail(name, "has no list: run python3 tools/drills.py --write")
    rows = json.loads(path.read_text())
    seen = []
    for row in rows:
        try:
            seen.append(globals()[name](row["slots"], row))
        except (AssertionError, KeyError, ValueError, AttributeError) as e:
            fail(f"{name} {row['case']}", f"does not agree with the second calculation {e!r}")
        for part in ("question", "explanation"):
            t = family[part]
            t = t if isinstance(t, str) else t.get(row.get("variant"))
            if t is None:
                fail(f"{name} {row['case']}", f"no {part} for the variant {row.get('variant')}")
            elif re.search(r"(?<![\\^_a-z}])\{[A-Za-z]+\}", re.sub(r"\\[a-z]+\{[^}]*\}", "", filled(t, row["slots"]))):
                fail(f"{name} {row['case']}", f"a slot of the {part} stays empty")
        if row["world"] not in family["marks"]["needs_by_world"]:
            fail(f"{name} {row['case']}", f"no marks for the world {row['world']}")
    if len({r["case"] for r in rows}) != len(rows) or len(set(seen)) != len(seen):
        fail(name, "a case stands in the list twice")
    want = set(globals()[name + "_cases"]())
    if set(seen) != want:
        fail(name, f"{len(want - set(seen))} cases are missing and {len(set(seen) - want)} do not belong")
    return len(rows)


def write(name):
    lean = "Arche.Drills." + name.capitalize()
    with tempfile.TemporaryDirectory() as tmp:
        main = pathlib.Path(tmp) / "Main.lean"
        main.write_text(f"import {lean}\ndef main : IO Unit := {lean}.print\n")
        out = subprocess.run(["lake", "env", "lean", "--run", str(main)], cwd=ROOT / "lean", text=True, capture_output=True)
    if out.returncode:
        raise SystemExit(f"{name}: Lean failed\n{out.stdout[-2000:]}{out.stderr[-2000:]}")
    rows = json.loads(out.stdout)
    (DRILLS / "banks").mkdir(exist_ok=True)
    (DRILLS / f"banks/{name}.json").write_text(
        "[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in rows) + "\n]\n")
    print(f"{name}: {len(rows)} rows from Lean")


def main(args):
    names = [a for a in args if not a.startswith("--")] or [p.stem for p in sorted((DRILLS / "families").glob("*.yaml"))]
    if "--write" in args:
        os.environ["PATH"] = str(pathlib.Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
        modules = ["Arche.Drills." + n.capitalize() for n in names]
        subprocess.run(["lake", "build", *modules], cwd=ROOT / "lean", check=True, stdout=subprocess.DEVNULL)
        with ThreadPoolExecutor(3) as pool:
            list(pool.map(write, names))
    families, drills, waiting = check_files()
    rows = {n: check_bank(n, f) for n, f in families.items()}
    if "--open" in args:
        print("\n".join(waiting))
    for e in errors[:40]:
        print("error:", e)
    if errors:
        raise SystemExit(f"{len(errors)} errors")
    print(f"{len(drills)} drills, {len(families)} families with {sum(rows.values())} rows, all worked out a second time; "
          f"{len(waiting)} without a certificate")


if __name__ == "__main__":
    main(sys.argv[1:])
