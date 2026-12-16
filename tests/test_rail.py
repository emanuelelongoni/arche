"""Roman I 5–6 at the public source and catalogue boundaries."""
import json

import yaml

from conftest import REPO, run_tool


def read(*args):
    result = run_tool(*args)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def needs(atom):
    record = REPO / f"library/atoms/rail/{atom}.yaml"
    return {r["atom"]: r["capability"] for r in yaml.safe_load(record.read_text())["requires"]}


def test_the_printed_projection_and_the_new_line_argument_have_separate_origins():
    source = read("source.py", "lin.rail.projection")
    assert source["assignment"] == "M032"
    assert source["edition"]["code"] == "L"
    assert source["edition"]["version"] == "2.2.0"
    definition = source["occurrences"]["L.p218-221.projection"]
    assert (definition["pdf"], definition["printed"], definition["y"]) == ([221, 221], [213, 213], 263.4)
    line = read("source.py", "lin.rail.closest.proof")
    result = line["occurrences"]["L.p222-225.rail"]
    assert (result["pdf"], result["printed"], result["y"]) == ([222, 222], [214, 214], 159.5)
    assert line["appearances"] == ["arche.rail.compare"]
    assert line["occurrences"]["arche.rail.compare"]["role"] == "independent-solution"
    assert "pdf" not in line["occurrences"]["arche.rail.compare"]
    assert needs("lin.rail.closest.proof")["lin.rail.pythagoras"] == "apply"
    assert "lin.rail.closest" not in needs("x.lin.rail.line")
    assert "lin.turn.fields" not in needs("x.lin.rail.hook")
    assert "lin.coords.basis" not in needs("x.lin.rail.line")


def test_return_reads_projection_and_orthogonality_after_the_unaided_task():
    assert needs("lin.rail.return")["lin.rail.projection"] == "read"
    assert needs("lin.rail.projection")["lin.rail.right"] == "read"
    for part in ("hook", "meter", "line"):
        assert "lin.rail.projection" not in needs(f"x.lin.rail.{part}")


def test_pythagoras_enters_at_the_line_solution():
    assert needs("x.lin.rail.line.solution")["lin.rail.pythagoras"] == "apply"
    for part in ("hook", "meter", "line"):
        assert "lin.rail.pythagoras" not in needs(f"x.lin.rail.{part}")


def test_614_asks_about_given_projections_not_only_lines():
    source = read("source.py", "x.lin.rail.exercise")
    prompt = source["occurrences"]["L.x6.14"]
    assert prompt["role"] == "prompt" and prompt["parts"] == ["exercise"]
    assert (prompt["pdf"], prompt["printed"], prompt["y"]) == ([274, 274], [267, 267], 146.1)
    assert {row["role"] for row in source["occurrences"].values()} == {"prompt", "independent-solution"}
    assert needs("x.lin.rail.exercise")["lin.rail.adjoint"] == "read"
    for atom in ("x.lin.rail.exercise", "lin.rail.move.proof"):
        assert "lin.rail.direction" not in needs(atom)
        assert "lin.rail.closest" not in needs(atom)
        assert "lin.rail.projection" in needs(atom)
    assert needs("lin.rail.slide.proof")["lin.rail.move"] == "apply"
    assert needs("lin.rail.slide.proof")["lin.rail.probes"] == "apply"
    assert needs("lin.rail.twice.proof")["lin.rail.move"] == "apply"
    assert needs("lin.rail.twice.proof")["lin.rail.inner"] == "apply"
    assert source["occurrences"]["arche.rail.twice"]["parts"] == ["twice", "twice.proof"]


def test_new_tasks_do_not_require_the_clock_or_their_solutions():
    for part in ("hook", "line", "phase", "exercise", "meter"):
        task = f"x.lin.rail.{part}"
        assert task + ".solution" not in needs(task)
        assert "lin.turn.families" not in needs(task)
    assert needs("x.lin.rail.phase")["lin.rail.pair"] == "read"
    assert needs("x.lin.rail.phase.solution")["lin.rail.closest"] == "apply"
    assert "lin.rail.closest" not in needs("x.lin.rail.meter")
    assert needs("lin.rail.unique.witness")["lin.rail.form"] == "apply"
    reading = read("source.py", "lin.rail.unique.witness")
    assert reading["appearances"] == ["arche.rail.changed"]
    assert "pdf" not in reading["occurrences"]["arche.rail.changed"]


def test_public_coverage_keeps_ten_scoped_proofs_and_five_tasks_separate():
    for passage, unit, proofs, tasks in (
        ("L.p202-205", "L.p202-205.slots", {"slots": "slots"}, ()),
        ("L.p222-225", "L.p222-225.rail",
         {"coefficient": "coefficient", "probes": "probes", "closest": "closest",
          "swapped": "swapped", "form": "form", "return": "hook"},
         ("hook", "line", "phase", "meter")),
        ("L.p274-276", "L.x6.14", {"move": "adjoint", "twice": "twice", "slide": "slide"}, ("exercise",)),
    ):
        is_exercise = unit.startswith("L.x")
        report = read("work.py", "coverage", "--edition", "L", "--passage", passage,
                      "--unit", unit if is_exercise else passage)
        for part, declaration in proofs.items():
            entry = report["formal"]["checks"][f"lin.rail.{part}.proof"]
            assert entry["declaration"] == "Arche.Rail." + declaration
            assert entry["status"] == "scope-limited"
            assert entry["test"] == "tests/rail.lean"
        detail = report["detail"] if is_exercise else report["detail"]["passage_maps"][unit]
        for task in tasks:
            assert detail["parts"][task]["solutions"] == [f"x.lin.rail.{task}.solution"]
        assert report["release"]["completed"] == 0
