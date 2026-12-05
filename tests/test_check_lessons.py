"""tools/check_lessons.py, run on a tiny library built under tmp_path.

The library has one cluster whose directory differs from its id, a blueprint, a
technique registry, a proposals file and one good lesson. The good lesson cites one
id from every source a reference may resolve to, so that a false "unresolved" error
shows up here. Each other test plants one fault and looks for its message.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import pytest

from conftest import run_tool

LESSON = "lessons/groups/demonstration/01-basics.md"

CLUSTERS = """\
subject: grp
clusters:
  - id: grp.demo
    directory: demonstration
    title: A demonstration cluster
    depends_on: []
    anchors:
      - {id: grp.demo.lagrange, gist: "the order of a subgroup divides the order of the group"}
"""

BLUEPRINT = """\
cluster: grp.demo
route:
  - slug: basics
  - slug: later-lesson
statements:
  - id: grp.demo.index-formula
proofs:
  - of: grp.demo.lagrange
    slug: proof-counting
"""

REGISTRY = """\
techniques:
  - id: tech.count-two-ways
    name: Count two ways
    move: Count one set in two ways and compare.
  - id: tech.partition
    name: Partition and count
    move: Split a set into blocks of equal size.
"""

PROPOSALS = """\
techniques:
  - id: tech.new-move
    name: A new move
    move: Proposed by the cluster.
    instances: [x.grp.demo.basics.01]
"""

FORMS = ["compute", "true-false", "example-hunt", "order-lines", "find-flaw", "fill-step", "prove", "explore"]


def exercise(n: int) -> str:
    form = FORMS[n % len(FORMS)]
    marking = "judged" if form in ("prove", "explore") else "rule"
    level = 1 + n % 3
    return f"""\
<!-- unit: kind=exercise id=x.grp.demo.basics.{n:02d} form={form} marking={marking} level={level} check=none -->
**Exercise {n}.** Let $G$ be a group of order $2^{{{n}}}$ and $H \\le G$. Show that $|H|$ divides $|G|$.

<details><summary>Solution</summary>

The cosets of $H$ partition $G$ into blocks of size $|H|$, by [[grp.demo.lagrange]].

**Techniques.** [[tech.partition]]

**Where else.** [[grp.demo.index-formula]], [[lesson.grp.demo.later-lesson]]

</details>
"""


def lesson(lesson_id: str = "lesson.grp.demo.basics", prefix: str = "grp.demo") -> str:
    exercises = "\n".join(exercise(n) for n in range(1, 13))
    return f"""\
---
id: {lesson_id}
title: Cosets and Lagrange's theorem
cluster: grp.demo
state: draft
assumes:
  - id: grp.demo.index-formula
    reason: The proof counts cosets with the index formula.
techniques: [tech.count-two-ways, tech.new-move]
connections:
  - from: {prefix}.lagrange
    rel: generalises
    to: {prefix}.eg-klein
    reason: The example is the theorem for one subgroup of the Klein four-group.
checks:
  scripts: [checks/ok.py]
  attack: {{date: 2026-12-04, objections: 0, open: 0}}
---

# Cosets and Lagrange's theorem

## Two cases first

<!-- unit: kind=pair id={prefix}.pair-two-groups check=none -->
**Pair.** In $C_4$ the subgroup $\\lbrace 0, 2 \\rbrace$ has two cosets; in $S_3$ the subgroup
$\\langle (1\\,2) \\rangle$ has three. What do the two share?

<details><summary>Answer</summary>

In both, the cosets have equal size and cover the group.

</details>

## Statements

<!-- unit: kind=definition id={prefix}.coset check=none -->
**Definition.** For $H \\le G$ and $g \\in G$, the left coset is $gH = \\lbrace gh : h \\in H \\rbrace$.

<!-- unit: kind=theorem id={prefix}.lagrange check=attacked -->
**Theorem.** If $G$ is finite and $H \\le G$ then $|H|$ divides $|G|$.

## Proofs

<!-- unit: kind=proof id={prefix}.lagrange.proof-cosets-partition of={prefix}.lagrange check=attacked -->
*Idea.* The cosets split $G$ into blocks of equal size.

The map $h \\mapsto gh$ is a bijection from $H$ to $gH$, so

$$
|G| = [G:H]\\,|H|.
$$

*Uses.* [[{prefix}.coset]], [[grp.demo.lagrange.proof-counting]]. *Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id={prefix}.eg-klein check=script -->
**Example.** In $V_4$ every subgroup of order 2 has index 2.

<!-- unit: kind=false-statement id={prefix}.false-converse check=disputed -->
**False.** Every divisor of $|G|$ is the order of a subgroup. The witness is $A_4$.

> **Disputed.** The witness is not yet checked by a script.

## Exercises

{exercises}
## Techniques in this lesson

[[tech.count-two-ways]] and [[tech.new-move]]. Commutators such as $[[x,y],z]$ are not references.

## Connections

The theorem generalises the example [[{prefix}.eg-klein]]; see also the cluster [[grp.demo]].

## Check record

Nothing to record. `$not maths$` and ``[[not.a.reference]]`` are code.

```python
# ## not a heading, $ not maths, [[not.a.reference]]
```
"""


@dataclass
class Result:
    returncode: int
    errors: list[str]
    warnings: list[str]
    stdout: str


class Library:
    def __init__(self, root: Path):
        self.root = root

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def edit(self, rel: str, old: str, new: str) -> None:
        path = self.root / rel
        text = path.read_text(encoding="utf-8")
        assert old in text, f"{old!r} is not in {rel}"
        path.write_text(text.replace(old, new, 1), encoding="utf-8")

    def check(self, *args: str) -> Result:
        p = run_tool("check_lessons.py", "--root", str(self.root), *args)
        lines = p.stdout.splitlines()
        return Result(p.returncode, [ln for ln in lines if ": [E] " in ln],
                      [ln for ln in lines if ": [W] " in ln], p.stdout + p.stderr)


@pytest.fixture
def lib(tmp_path: Path) -> Library:
    lib = Library(tmp_path)
    lib.write("lessons/blueprint/clusters.yaml", CLUSTERS)
    lib.write("lessons/blueprint/grp.demo.yaml", BLUEPRINT)
    lib.write("lessons/techniques/registry.yaml", REGISTRY)
    lib.write("lessons/groups/demonstration/proposals.yaml", PROPOSALS)
    lib.write("lessons/groups/demonstration/README.md", "# Demonstration\n\nNot a lesson: $ unbalanced.\n")
    lib.write("lessons/groups/demonstration/checks/ok.py", "print('grp.demo.eg-klein: ok')\n")
    lib.write(LESSON, lesson())
    return lib


def test_empty_root_passes(tmp_path):
    r = Library(tmp_path).check()
    assert (r.returncode, r.errors, r.warnings) == (0, [], []), r.stdout
    assert "0 lessons" in r.stdout


def test_good_library_passes(lib):
    r = lib.check("--no-math", "--run-checks", "--report")
    assert (r.returncode, r.errors, r.warnings) == (0, [], []), r.stdout
    assert "1 lessons" in r.stdout and "12 exercises" in r.stdout and "1 check scripts run" in r.stdout


def test_good_library_passes_with_math(lib):
    r = lib.check()
    if "mathematics not checked" in r.stdout:
        pytest.skip("node or KaTeX is not available")
    assert (r.returncode, r.errors, r.warnings) == (0, [], []), r.stdout


def test_broken_formula(lib):
    lib.edit(LESSON, "**Example.** In $V_4$", "**Example.** In $\\frac{1}{$ and $V_4$")
    r = lib.check()
    if "mathematics not checked" in r.stdout:
        pytest.skip("node or KaTeX is not available")
    assert r.returncode == 1
    assert any(e.startswith(LESSON + ":") and "KaTeX" in e for e in r.errors), r.stdout


def test_unbalanced_dollar(lib):
    lib.edit(LESSON, "**Example.** In $V_4$", "**Example.** In $V_4")
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert any("unbalanced $" in e for e in r.errors), r.stdout


def test_duplicate_id_across_lessons(lib):
    copy = "lessons/groups/demonstration/02-copy.md"
    lib.write(copy, lesson("lesson.grp.demo.copy"))
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert any(e.startswith(copy + ":") and "duplicate id grp.demo.coset" in e and "01-basics.md:" in e
               for e in r.errors), r.stdout


def test_unresolved_reference(lib):
    lib.edit(LESSON, "see also the cluster [[grp.demo]]", "see also [[grp.demo.no-such-thing]]")
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert len(r.errors) == 1 and "unresolved reference [[grp.demo.no-such-thing]]" in r.errors[0], r.stdout


def test_reference_to_id_in_cluster_plan_resolves(lib):
    # a cluster with no blueprint file keeps its plan in its own directory; its ids may be cited
    lib.write("lessons/groups/demonstration/plan.yaml", "lessons:\n  - slug: later\n    owns: [grp.demo.planned-thing]\n")
    lib.edit(LESSON, "see also the cluster [[grp.demo]]", "see also [[grp.demo.planned-thing]]")
    r = lib.check("--no-math")
    assert r.returncode == 1, r.stdout  # the blueprint file exists, so the plan is not read
    (lib.root / "lessons/blueprint/grp.demo.yaml").unlink()
    r = lib.check("--no-math")
    assert not any("grp.demo.planned-thing" in e for e in r.errors), r.stdout


def test_missing_solution(lib):
    lib.edit(LESSON, "<details><summary>Solution</summary>", "")
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert any("exercise x.grp.demo.basics.01 has no solution" in e for e in r.errors), r.stdout


def test_state_reviewed(lib):
    lib.edit(LESSON, "state: draft", "state: reviewed")
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert r.errors == [f"{LESSON}:5: [E] front matter: state must be draft, not 'reviewed'"], r.stdout


def test_missing_section_heading(lib):
    lib.edit(LESSON, "## Connections\n", "")
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert r.errors == [f"{LESSON}:1: [E] missing section '## Connections'"], r.stdout


def test_proof_without_of(lib):
    lib.edit(LESSON, " of=grp.demo.lagrange", "")
    r = lib.check("--no-math")
    assert r.returncode == 1
    assert any("a proof needs of=<statement id>" in e for e in r.errors), r.stdout


def test_failing_check_script(lib):
    lib.write("lessons/groups/demonstration/checks/bad.py", "print('grp.demo.eg-klein: checking')\nassert 1 == 2\n")
    assert lib.check("--no-math").returncode == 0
    r = lib.check("--no-math", "--run-checks")
    assert r.returncode == 1
    assert any(e.startswith("lessons/groups/demonstration/checks/bad.py: [E] check script failed") for e in r.errors)
    assert "AssertionError" in r.stdout


def test_technique_named_in_exercise_statement_warns(lib):
    lib.edit(LESSON, "Show that $|H|$ divides $|G|$.", "Show that $|H|$ divides $|G|$ by [[tech.partition]].")
    r = lib.check("--no-math")
    assert r.returncode == 0 and r.errors == []
    assert any("names the technique [[tech.partition]]" in w for w in r.warnings), r.stdout
    assert lib.check("--no-math", "--strict").returncode == 1


def test_cluster_option_filters_report(lib):
    lib.edit(LESSON, "state: draft", "state: reviewed")
    assert lib.check("--no-math", "--cluster", "demonstration").returncode == 1
    lib.write("lessons/groups/other/README.md", "# Other\n")
    r = lib.check("--no-math", "--cluster", "other")
    assert (r.returncode, r.errors) == (0, []), r.stdout
