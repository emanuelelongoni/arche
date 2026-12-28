"""tools/hands.py: a proof on the bench agrees with itself, and what a text names exists."""
import copy
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import hands  # noqa: E402

GOOD = {
    "conditions": [{"id": "A", "says": "a"}, {"id": "B", "says": "b"}],
    "lines": [{"says": "one", "uses": ["A"]}, {"says": "two", "uses": [1, "B"]}, {"says": "three", "uses": ["B"]}],
    "without": {
        "A": {"instead": "-", "stands": [3], "why": "-", "still": "-", "example": "-"},
        "B": {"instead": "-", "stands": [1], "why": "-", "still": "-", "example": "-"},
    },
}


def broken(change):
    b = copy.deepcopy(GOOD)
    change(b)
    return hands.bench(b)


def test_a_bench_agrees_with_itself():
    assert hands.bench(GOOD) == []
    assert hands.rests(GOOD["lines"], 2) == {1, "A", "B"}


def test_what_a_bench_may_not_say():
    assert "does not rest on it" in broken(lambda b: b["without"]["A"].update(stands=[]))[0]
    assert "no line falls" in broken(lambda b: b["without"]["A"].update(stands=[1, 2, 3]))[0]
    assert "no earlier line" in broken(lambda b: b["lines"][0].update(uses=[2]))[0]
    assert "each condition" in broken(lambda b: b["without"].pop("B"))[0]


def test_a_text(tmp_path):
    (tmp_path / "x").mkdir()
    text = tmp_path / "x.md"
    text.write_text("## One\n\n:::aloud\n$x_n$ | x n\n:::\n")
    (tmp_path / "x/again.yaml").write_text("- {part: One, ask: a, say: b}\n")
    assert hands.check(text, tmp_path) == []
    (tmp_path / "x/again.yaml").write_text("- {part: Two, ask: a, say: b}\n")
    text.write_text("## One\n\n::bench y\n\n::worlds proof\n\n:::aloud\n$x_n$ | $x$ n\n:::\n")
    assert [f.split(":")[0] for f in hands.check(text, tmp_path)] == ["no proof of y on the bench", "", "again", "aloud"]
    (tmp_path / "x/again.yaml").write_text("- {part: One, ask: a, say: b}\n")
    text.write_text("## One\n\n:::aloud\n" + "$x$ | x\n" * 4 + ":::\n")
    assert len(hands.check(text, tmp_path)) == 1


def test_the_page_of_an_atom_may_ask_for_its_statement(tmp_path):
    page = tmp_path / "grp.x.md"
    page.write_text("## One\n")
    (tmp_path / "grp.x.again.yaml").write_text("- {part: The statement, ask: a, say: b}\n- {part: One, ask: a, say: b}\n")
    assert hands.check(page, tmp_path) == []
    (tmp_path / "grp.x.again.yaml").write_text("- {part: Two, ask: a, say: b}\n")
    assert len(hands.check(page, tmp_path)) == 1


def test_a_raised_reading(tmp_path):
    text = tmp_path / "x.md"
    text.write_text("---\nid: x\nraised: today\n---\n\n::live a-b/clock n=12\n")
    assert [f.split()[0] for f in hands.check(text, tmp_path)] == ["no", "`raised`", "a"]
    (tmp_path / "x").mkdir()
    (tmp_path / "x/again.yaml").write_text("[]\n")
    (tmp_path / "web/components/study/hands/a-b").mkdir(parents=True)
    (tmp_path / "web/components/study/hands/a-b/clock.tsx").write_text("")
    text.write_text("---\nid: x\nraised: 2026-12-27\n---\n\n::live a-b/clock n=12\n")
    assert hands.check(text, tmp_path) == []


def test_whether_the_mathematics_changed(tmp_path):
    text = tmp_path / "x.md"
    said = lambda word: text.write_text(f"---\nid: x\nmathematics-changed: {word}\n---\n") and hands.check(text, tmp_path)  # noqa: E731
    assert [len(said(w)) for w in ("yes", "no", "perhaps")] == [0, 0, 1]
    (tmp_path / "x").mkdir()
    (tmp_path / "x/mathematics.yaml").write_text("- id: m1\n  lean:\n    status: open\n")
    assert [len(said(w)) for w in ("yes", "no")] == [0, 1]


def test_an_image_with_points_to_take_hold_of():
    grip = '<svg ref={svg} onClick={(e) => e.x > 2} role="img" aria-label={`a > b`}>\n<Grip svg={svg} />\n</svg>'
    assert hands.hidden("\n" + grip) == [2]
    assert hands.hidden(grip.replace("img", "group")) == []
    assert hands.hidden('<svg ref={s} role="img"><Arrow svg={s} /></svg>') == [1]
    assert hands.hidden('const grip = (x) => <Grip svg={s} x={x} />;\n<svg ref={s} role="img">{grip(1)}</svg>') == [2]
    assert hands.hidden('({ box, over }: { box: RefObject<SVGSVGElement | null> }) => <svg ref={box} role="img">{over}</svg>') == [1]
    assert hands.hidden('<svg role="img"><path /></svg>' + grip.replace("img", "group")) == []
    assert hands.hidden('<div role="img"><div /><div>a</div><button /></div>') == [1]
    assert hands.hidden('<svg role="img" /><Grip svg={svg} />') == []


def test_the_library():
    assert hands.main() == 0
