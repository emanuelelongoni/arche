"""Follow a book exercise into a new investigation without conflating them."""

import json

import yaml

from conftest import REPO, run_tool


def read(key):
    result = run_tool("source.py", key)
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def test_trace_the_equivalence_back_to_the_intact_question():
    record = read("B.x2.1")
    assert record["assignment"] == "M061"
    assert record["passage"] == "B.p051-054"
    question = record["occurrences"]["B.x2.1"]
    assert question["pdf"] == [53, 53]
    assert question["printed"] == [53, 53]
    assert question["role"] == "prompt"
    assert read("top.trace.test.proof")["appearances"] == ["arche.trace.colours"]


def test_trace_the_printed_argument_separately_from_the_added_continuum():
    record = read("B.p039-042.trace")
    assert record["assignment"] == "M061"
    assert record["passage"] == "B.p039-042"
    for label, page in (("Definition 2.1", 39), ("Definition 2.2", 40),
                        ("Theorem 2.1", 40), ("Theorem 2.5", 42)):
        occurrence, = [v for v in record["occurrences"].values() if v.get("label") == label]
        assert occurrence["pdf"] == [page, page]
        assert occurrence["printed"] == [page, page]
    for part in ("close", "obstruction"):
        assert read(f"top.trace.{part}.proof")["appearances"] == [f"arche.trace.{part}"]
    for part in ("journey", "wall", "fold"):
        assert read(f"x.top.trace.{part}")["appearances"] == ["arche.trace.tasks"]


def coverage(passage, key):
    report = run_tool("work.py", "coverage", "--edition", "B", "--passage", passage, "--unit", key)
    assert report.returncode == 0, report.stdout + report.stderr
    return json.loads(report.stdout)


def test_keep_the_quoted_and_new_work_apart_in_chapter_two():
    owner = "B.p039-042"
    key = "B.p039-042.trace"
    chapter = coverage(owner, owner)
    tasks = chapter["detail"]["passage_maps"][key]["parts"]
    for part in ("wall", "fold", "journey"):
        assert tasks[part]["solutions"] == [f"x.top.trace.{part}.solution"]
    continuation = coverage("B.p043-046", "B.p043-046")
    assert continuation["detail"]["backlinks"][key]["owner"] == owner
    assert "B.p043-046.sine" in continuation["detail"]["backlinks"][key]["occurrences"]
    checks = chapter["formal"]["checks"]
    for role, name in (("close", "closeTrace"), ("whole", "curveConnected"),
                       ("compact", "curveCompact"), ("last", "lastZero"),
                       ("obstruction", "obstruction"), ("printed", "printed"),
                       ("escape", "escapes"), ("descend", "sameReport")):
        result = checks[f"top.trace.{role}.proof"]
        assert result["status"] == "scope-limited"
        assert result["declaration"] == f"Arche.SineCurve.{name}"
        assert result["test"] == "tests/sine_curve.lean"
    exercise = coverage("B.p051-054", "B.x2.1")
    assert exercise["formal"]["checks"]["top.trace.test.proof"]["status"] == "scope-limited"
    assert exercise["detail"]["parts"]["colour"]["solutions"] == ["x.top.trace.colour.solution"]


def needs(part):
    record = REPO / f"library/atoms/top-trace/{part}.yaml"
    atom = yaml.safe_load(record.read_text())
    return {entry["atom"]: entry["capability"] for entry in atom["requires"]}


def test_the_clock_has_a_compact_cut_and_the_crossing_uses_the_graph():
    last = needs("top.trace.last.proof")
    assert last["top.sep.cut"] == "apply"
    assert last["top.family.line"] == "apply"
    assert last["top.sep.silence"] == "apply"
    assert last["top.sep.singletons"] == "apply"
    record = REPO / "library/atoms/top-trace/top.trace.last.proof.yaml"
    assert any("IsClosed.preimage" in rule for rule in yaml.safe_load(
        record.read_text())["annotations"]["quoted"])
    assert "top.trace.curve" not in last
    crossing = needs("top.trace.obstruction.proof")
    for capability in ("top.trace.last", "top.trace.aim", "top.trace.full",
                       "top.limits.quoted-subspace", "top.limits.quoted-product"):
        assert crossing[capability] == "apply"
    assert "top.trace.compact" not in crossing
    assert "top.trace.compact" not in needs("top.trace.whole.proof")
    assert needs("top.trace.converse.witness")["top.trace.compact"] == "apply"


def test_direct_tasks_do_not_require_their_answers_or_the_optional_lamp():
    for part, convention in (("colour", "top.trace.connected"), ("journey", "top.trace.paths"),
                             ("wall", "top.trace.plane"), ("fold", "top.trace.absolute")):
        task = f"x.top.trace.{part}"
        assert needs(task)[convention] == "read"
        assert task + ".solution" not in needs(task)
    assert "top.trace.test" not in needs("x.top.trace.colour")
    assert "top.sierpinski.test" not in needs("x.top.trace.fold.solution")


def test_composition_and_optional_tools_belong_to_their_proof_consumers():
    image = needs("top.trace.image.proof")
    assert image["top.exponential.composite"] == "apply"
    assert needs("top.trace.forward.proof")["top.exponential.composite"] == "apply"
    assert image["top.limits.quoted-subspace"] == "apply"
    assert "top.limits.quoted-subspace" not in needs("x.top.trace.journey")
    wall = needs("x.top.trace.wall")
    for tool, proof in (("angles", "aim"), ("image", "whole"), ("clock", "obstruction"),
                        ("box", "compact")):
        assert f"top.trace.{tool}" not in wall
        assert needs(f"top.trace.{proof}.proof")[f"top.trace.{tool}"] == "apply"
