"""How a text gets online: its route, the draw, and a log that holds only what the owner said yes to."""
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import astra  # noqa: E402
import release  # noqa: E402

RULES = release.load("routes.yaml", ROOT)


def test_every_kind_of_text_has_a_route():
    assert set(RULES["kinds"]) == set(astra.KINDS)
    assert all(rule["route"] in release.ROUTES and rule["why"] for rule in RULES["kinds"].values())


def test_routes():
    batches = [{"name": "b", "texts": ["reading:x"], "drawn": ["reading:x"]}]
    go = lambda *a: release.route(*a)[0]  # noqa: E731
    assert go("reading:x", RULES, batches, None, 0.05) == "automatic"
    assert release.route("reading:x", RULES, batches, None, 0.5) == ("lot", "Batch “b”.", "b")
    assert go("reading:x", RULES, batches, {"route": "yours", "why": "God"}, 0.01) == "yours"
    assert go("story:x", RULES, batches, None, 0.01) == "yours"


def test_the_share_that_changed():
    assert release.share_changed([[["=", "a b"], ["+", "c"]]], "a b c d e f g h i j") == 0.1
    assert release.share_changed([[["-", "a b c"]]], "d") == 1
    assert release.share_changed([], "") == 0


def test_a_draw_can_be_repeated_and_spreads():
    texts = [f"reading:dev.{s}.{i}" for s in "abc" for i in range(20)]
    subject = lambda u: u.split(".")[1]  # noqa: E731
    first = release.draw("b", texts, 5, "2026-12-28", subject)
    assert first == release.draw("b", texts[::-1], 5, "2026-12-28", subject) and len(set(first)) == 5
    assert {subject(u) for u in first} == set("abc")
    assert len(release.draw("b", texts[:2], 5, "s", subject)) == 2


class Site:
    """A commit of the site with a few texts."""

    def __init__(self, sha, **texts):
        self.sha, self.texts, self.atoms, self.files = sha, texts, {}, {}

    def units(self):
        return [f"reading:{name}" for name in self.texts]

    def fingerprint(self, unit):
        return self.texts[unit.split(":")[1]]

    def parts(self, unit):
        return []


SAID = """## Release approved
- A title (with brackets) (`reading:a` as of `aa-dd`): read; route yours; Its subject; is God.
- B (`reading:b` as of `bb`): batch; route lot; Batch “x”.
"""


def test_the_log_holds_only_what_has_a_yes():
    yes = release.approvals(SAID)
    assert yes["reading:a"] == ("aa", "read", "yours", "Its subject; is God.") and yes["drills:a"][0] == "dd"
    old, new = Site("s1", b="b0"), Site("s2", a="aa11", b="bb22")
    lines, wrong = release.release_lines(old, new, "2026-12-28T10:00+00:00", "t", yes, [{"unit": "reading:a", "text": "aa11", "url": "u"}])
    assert not wrong and [(e["how"], e["approved"], e["astra"]) for e in lines[1:]] == [("new", "read", "u"), ("changed", "batch", None)]
    assert release.release_lines(old, Site("s2", a="other", b="b0"), "", "", yes, [])[1]
    assert release.release_lines(old, Site("s2", c="cc", b="b0"), "", "", yes, [])[1]
    assert release.release_lines(old, Site("s2"), "", "", {}, [])[1], "taking a text down needs a yes too"


def test_a_log_that_contradicts_itself_is_refused():
    head = {"release": "s", "at": "2"}
    line = {"release": "s", "text": "reading:a", "before": None, "version": "v", "approved": "read", "route": "yours"}
    assert release.state([head, line]) == {"reading:a": "v"}
    for log in ([line], [head, line, line], [head, {**line, "before": "w"}], [head, {**line, "approved": "yes"}], [head, line, {"release": "r", "at": "1"}]):
        with pytest.raises(ValueError):
            release.state(log)


def test_a_time_always_names_its_zone():
    assert release.moment("2026-12-27T21:41") == "2026-12-27T21:41+00:00"
    assert release.moment("2026-12-27T22:41+01:00") == "2026-12-27T21:41+00:00"
    assert release.moment().endswith("+00:00")


def test_the_log_is_whole():
    assert release.state(release.entries(ROOT))
