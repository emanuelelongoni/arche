"""The tree of a release: approved texts as they were approved, everything else as it is online."""
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import release_tree  # noqa: E402

DESIGN, UNIT = "docs/proposals/levels/designs/loops.yaml", "docs/proposals/levels/units/01-top.yaml"
READING, DRILLS, ATOM = "library/developments/{}.md", "library/drills/{}.yaml", "library/atoms/top/{}.yaml"


class Commit:
    """A commit whose files are given as {path: text}; the text stands for its own object."""

    def __init__(self, sha, files):
        self.sha, self.files = sha, files
        self.atoms = {Path(p).stem: p for p in files if p.startswith("library/atoms/")}
        self.beside = {Path(p).stem: [p] for p in files if p.startswith("library/developments/")}

    def read(self, path):
        return self.files[path]

    def units(self):
        kinds = {"library/developments": "reading", "library/drills": "drills", "docs/proposals/levels/designs": "design", "web/components/days/stories": "story",
                 "library/subjects": "subject", "library/treatises": "treatise"}
        return [f"{kinds[str(Path(p).parent)]}:{Path(p).stem}" for p in self.files if str(Path(p).parent) in kinds]

    def parts(self, unit):
        kind, name = unit.split(":")
        return [{"reading": READING, "drills": DRILLS, "design": "docs/proposals/levels/designs/{}.yaml", "story": "web/components/days/stories/{}.tsx",
                 "subject": "library/subjects/{}.md", "treatise": "library/treatises/{}.md"}[kind].format(name)]

    def fingerprint(self, unit):
        return self.files[self.parts(unit)[0]]


@pytest.fixture(autouse=True)
def plain(monkeypatch):
    commits = {}
    monkeypatch.setattr(release_tree, "listing", lambda sha: {p: ("100644", t) for p, t in commits[sha].files.items()})
    monkeypatch.setattr(release_tree.astra, "blob", lambda text: text)
    monkeypatch.setattr(Commit, "__init__", lambda self, sha, files, make=Commit.__init__: (make(self, sha, files), commits.__setitem__(sha, self))[0])


def words(files):
    return {p: t for p, (_, t) in files.items()}


def test_only_what_was_approved_changes():
    old = Commit("old", {READING.format("a"): "a1", READING.format("b"): "b1", "web/page.tsx": "1"})
    new = Commit("new", {READING.format("a"): "a2", READING.format("b"): "b2", READING.format("c"): "c1", "web/page.tsx": "2"})
    files, held, _, faults = release_tree.compose(old, new, {"reading:a": "a2"})
    assert words(files) == {READING.format("a"): "a2", READING.format("b"): "b1", "web/page.tsx": "1"}
    assert held == ["reading:b", "reading:c"] and not faults
    assert release_tree.compose(old, new, {"reading:a": "a3"})[3]  # approved in another version


def test_a_text_that_was_withdrawn_stays_without_a_yes():
    old, new = Commit("old", {READING.format("a"): "a1"}), Commit("new", {})
    assert words(release_tree.compose(old, new, {})[0]) == old.files


def test_atoms_without_a_certificate_stay_as_they_are():
    old = Commit("old", {ATOM.format("s"): "kind: statement\nold"})
    new = Commit("new", {ATOM.format("s"): "kind: statement\nnew", ATOM.format("t"): "kind: statement", ATOM.format("t.proof"): "kind: proof\nproves: t\nlean:\n",
                         ATOM.format("u"): "kind: statement", ATOM.format("u.proof"): "kind: proof\nproves: u", ATOM.format("d"): "kind: definition"})
    found = release_tree.grouped(*(release_tree.listing(c) for c in ("old", "new", "new")), {ATOM.format(n) for n in ("s", "u", "u.proof")})
    assert words(release_tree.compose(old, new, {})[0]) == old.files  # nothing without a yes
    assert release_tree.compose(old, new, {"entries:top": "0000000000"})[3]
    files, _, atoms, faults = release_tree.compose(old, new, {"entries:top": release_tree.mark(found["entries:top"])})
    assert sorted(atoms) == ["s", "u", "u.proof"] and not faults
    assert words(files)[ATOM.format("s")].endswith("old") and {Path(p).stem for p in files} == {"s", "t", "t.proof", "d"}


def test_the_site_changes_only_with_a_yes_and_only_by_what_is_merged():
    tool, listed = "web/components/study/new.tsx", release_tree.REGISTER
    old = Commit("old", {"web/app/page.tsx": "1", "web/lib/gone.ts": "1", listed: "1", "tools/x.py": "1"})
    main = Commit("main", {"web/app/page.tsx": "2", listed: "2", "tools/x.py": "2", "library/clusters/top.json": "{}"})
    new = Commit("new", {**main.files, "web/app/page.tsx": "3", "web/app/lab/page.tsx": "1", tool: "1", listed: "3", "library/techniques/a.yaml": "1"})
    came = {tool: "1", listed: "3", "tools/x.py": "2"}  # what a text shows, and what no reader sees
    assert words(release_tree.compose(old, new, {}, "main")[0]) == {**old.files, **came}
    found = release_tree.grouped(*(release_tree.listing(c) for c in ("old", "new", "main")))
    assert set(found) == {"site:web", "entries:techniques"}
    files, _, _, faults = release_tree.compose(old, new, {"site:web": release_tree.mark(found["site:web"])}, "main")
    assert words(files) == {"web/app/page.tsx": "2", **came} and not faults


def test_a_new_tool_brings_what_it_is_made_of():
    tool = "web/components/study/hands/new.tsx"
    old, main = Commit("old", {"web/lib/old.ts": "1"}), Commit("main", {"web/lib/old.ts": "1"})
    new = Commit("new", {"web/lib/old.ts": "2", tool: 'import { a } from "../../../lib/a";\nimport { b } from "../../../lib/old";', "web/lib/a.ts": 'import "./b"; import("./c");',
                         "web/lib/c.ts": "", "web/lib/other.ts": ""})
    files = release_tree.compose(old, new, {}, "main")[0]
    assert set(files) == {"web/lib/old.ts", tool, "web/lib/a.ts", "web/lib/c.ts"} and words(files)["web/lib/old.ts"] == "1"
    assert not release_tree.grouped(*(release_tree.listing(c) for c in ("old", "new", "main")))


def test_an_approved_text_waits_for_the_page_around_it():
    old, new = {"web/lib/render.ts": "1"}, {"web/lib/render.ts": "2"}
    assert release_tree.frame(old, new, {"reading:a": "", "drills:a": ""}) == ["reading:a"]
    assert not release_tree.frame(old, new, {"reading:a": "", "site:web": ""}) and not release_tree.frame(new, new, {"reading:a": ""})


def test_stories_that_are_online_change_together():
    story = "web/components/days/stories/{}.tsx"
    old = Commit("old", {story.format("A"): "1", story.format("B"): "0", "web/lib/days/days.ts": "1"})
    new = Commit("new", {story.format("A"): "2", story.format("B"): "1", "web/lib/days/days.ts": "2"})
    assert release_tree.compose(old, new, {"story:A": "2"})[3]
    assert words(release_tree.compose(old, new, {})[0]) == old.files
    assert words(release_tree.compose(old, new, {"story:A": "2", "story:B": "1"})[0]) == new.files


def test_a_new_story_can_wait():
    story, page = "web/components/days/stories/{}.tsx", "web/components/days/DayPage.tsx"
    line = '  {}: dynamic(() => import("./stories/{}")),\n'
    old = Commit("old", {story.format("Pair"): "1", page: line.format("pair", "Pair")})
    new = Commit("new", {story.format("Pair"): "2", story.format("Names"): "1", story.format("Names2"): "1",
                         page: line.format("pair", "Pair") + line.format("names", "Names") + line.format("more", "Names2")})
    files, held, _, faults = release_tree.compose(old, new, {"story:Pair": "2", "story:Names2": "1"})
    assert held == ["story:Names"] and not faults
    assert set(files) == {story.format("Pair"), story.format("Names2"), page}
    assert release_tree.untold(files, lambda p: files[p][1], held) == {page: line.format("pair", "Pair") + line.format("more", "Names2")}
    assert release_tree.untold(files, lambda p: files[p][1], []) == {}


def plan(design=None, outline=()):
    out = {UNIT: yaml.safe_dump({"treatises": [{"inquiries": [{"id": "loops", "question": "Q", "readings": list(outline)}]}]})}
    return out | ({DESIGN: yaml.safe_dump({"question": "Q", "readings": design})} if design else {})


def link(old, target, files):
    here = {p: ("100644", t) for p, t in files.items()}
    made, lost = release_tree.link(here, lambda p: files[p], target.files.__getitem__, target.files, old)
    return {p: yaml.safe_load(t) for p, t in made.items()}, lost


def test_a_reading_finds_its_place_although_the_design_is_held_back():
    reading = {READING.format("dev.x"): ""}
    target = Commit("new", plan([{"id": "r", "question": "New?", "exists": "dev.x"}, {"id": "s", "question": "?", "exists": "dev.y"}]) | reading)
    old = Commit("old", plan([{"id": "r", "question": "Old?"}]))
    made, lost = link(old, target, old.files | reading)
    assert made[DESIGN]["readings"] == [{"id": "r", "question": "Old?", "exists": "dev.x"}] and not lost
    assert release_tree.without_links(made[DESIGN]) == release_tree.without_links(yaml.safe_load(old.files[DESIGN]))
    # A place that the design online does not have: after the reading that comes before it, with its question and no more.
    old = Commit("old", plan([{"id": "s", "question": "?"}, {"id": "t", "question": "Last?"}]))
    more = plan([{"id": "s", "question": "?"}, {"id": "r", "question": "New?", "exists": "dev.x", "answer": "Not approved."}, {"id": "t", "question": "Other?"}])
    made, lost = link(old, Commit("new", more | reading), old.files | reading)
    was, now = yaml.safe_load(old.files[DESIGN]), made[DESIGN]
    assert [r["id"] for r in now["readings"]] == ["s", "r", "t"] and not lost
    assert now["readings"][1:] == [{"id": "r", "question": "New?", "exists": "dev.x"}, {"id": "t", "question": "Last?"}]
    assert release_tree.without_links(was) == release_tree.without_links(now, {"s", "t"}) != release_tree.without_links(now)
    bare = Commit("bare", plan())
    made, lost = link(bare, target, bare.files | reading)
    assert made[UNIT]["treatises"][0]["inquiries"][0]["readings"] == [{"id": "r", "question": "New?", "exists": "dev.x"}] and not lost


def test_next_asks_only_what_is_there():
    asked, steps, paths = "library/placement/top.yaml", "library/placement/steps/top.yaml", "library/paths/ideas.yaml"
    files = plan([{"id": "r"}, {"id": "s"}]) | {
        DRILLS.format("dev.x"): yaml.safe_dump({"piles": [{"items": [{"id": "dev.x/one"}]}]}), ATOM.format("top.a"): "",
        asked: yaml.safe_dump({"readings": {"loops/r": [{"drill": "dev.x/one"}, {"drill": "dev.x/two"}], "loops/s": [{"check": "dev.y.check-01"}], "loops/t": [{"drill": "dev.x/one"}]}}),
        steps: yaml.safe_dump({"deepen": {"loops/r": [{"to": "top.a"}, {"to": "top.b"}, {"to": "top.a", "after": ["loops/s"]}], "loops/s": [{"to": "top.a"}]}}),
        paths: yaml.safe_dump({"paths": [{"id": "whole", "stations": [{"read": ["loops/r", "loops/s"]}]}, {"id": "hole", "stations": [{"read": ["loops/r"]}, {"read": ["loops/s"]}]}]})}
    made = {p: yaml.safe_load(t) for p, t in release_tree.trim(files, files.__getitem__).items()}
    assert made[asked]["readings"] == {"loops/r": [{"drill": "dev.x/one"}]}
    assert made[steps] == {"deepen": {"loops/r": [{"to": "top.a"}]}}
    assert made[paths]["paths"] == [{"id": "whole", "stations": [{"read": ["loops/r"]}]}]


def test_the_order_of_the_plan_names_only_readings_that_are_in_it():
    text = "# Traced.\nloops/r:\n  loops/s: a uses b\n  loops/gone: a uses c\nloops/gone:\n  loops/r: c uses a\nloops/s:\n  loops/r: b uses a\n"
    files = plan([{"id": "r"}, {"id": "s"}]) | {release_tree.ORDER: text}
    assert release_tree.trim(files, files.__getitem__) == {release_tree.ORDER: "# Traced.\nloops/r:\n  loops/s: a uses b\nloops/s:\n  loops/r: b uses a\n"}


def test_a_link_of_the_site_that_leads_nowhere_is_named():
    files = {"web/app/layout.tsx": '<a href="/guide/there">x</a><a href="/guide/gone#how">x</a>', "library/guides/there.md": ""}
    assert release_tree.nowhere(files, files.__getitem__) == ["web/app/layout.tsx: /guide/gone"]


def test_an_approved_text_that_needs_what_is_held_back_is_named():
    target = Commit("new", {READING.format("dev.x"): "Shows `dev.y` and `top.a`.", READING.format("dev.y"): "", ATOM.format("top.a"): ""})
    made = Commit("made", {READING.format("dev.x"): target.files[READING.format("dev.x")]})
    assert release_tree.wants(made, target, {"reading:dev.x": ""}) == (["reading:dev.x: dev.y, top.a (in entries:top)"], {})


def test_a_plain_link_to_a_reading_that_is_held_back_is_shown_as_to_come():
    target = Commit("new", {READING.format("dev.x"): "See [this](/read/dev.y#part).", READING.format("dev.w"): "Shows `dev.y`.", READING.format("dev.y"): ""})
    made = Commit("made", {p: target.files[p] for p in (READING.format("dev.x"), READING.format("dev.w"))})
    assert release_tree.wants(made, target, {"reading:dev.w": "", "reading:dev.x": ""}) == (["reading:dev.w: dev.y"], {"dev.y": ["reading:dev.x"]})


def test_so_is_a_link_to_a_treatise():
    page, there = "library/subjects/groups.md", "library/treatises/table.md"
    target = Commit("new", {page: "[This](/treatise/table) begins here.", there: ""})
    assert release_tree.wants(Commit("made", {page: target.files[page]}), target, {"subject:groups": ""}) == ([], {"treatise table": ["subject:groups"]})


# ---- a target that loses nothing that is online ----

ENTRY = "kind: proof\nbody: |-\n  {}\nsource: here\n"
CERT = "lean:\n  path: lean/A.lean\n  scope: all of it\n"


def target(ours, live, base, here=None, there=None):
    files, notes = release_tree.joined(*({p: ("100644", t) for p, t in side.items()} for side in (ours, live, base)), here, there)
    return words(files), notes


def test_the_target_keeps_what_only_the_site_has():
    hand, web = "web/components/study/hands/wheel.tsx", "web/lib/a.ts"
    files, notes = target({web: "2"}, {web: "1", hand: "h"}, {web: "1"})
    assert files == {web: "2", hand: "h"} and notes["kept"] == [hand]
    assert target({}, {web: "1"}, {web: "1"})[0] == {}  # taken away on the working branch
    assert target({web: "1"}, {web: "2"}, {web: "1"})[0] == {web: "2"}
    assert release_tree.lost_tools({web: "2"}, {web: "1", hand: "h"}) == [hand]


def test_the_side_that_went_on_from_the_other_counts():
    path = ATOM.format("a")
    was, one, two = (ENTRY.format(w) for w in ("old", "one", "two"))
    assert target({path: two}, {path: one}, {path: was}, here={path: {one}})[0] == {path: two}
    assert target({path: one}, {path: two}, {path: was}, there={path: {one}})[0] == {path: two}
    assert target({path: one}, {path: two}, {path: was})[0] == {path: two}  # apart, on the same line: as it is online


def test_the_site_goes_on_from_the_later_version():
    path = "web/app/next/page.tsx"
    files, notes = target({path: "2"}, {path: "3"}, {path: "1"}, there={path: {"2"}})
    assert files == {path: "3"} and notes["site"] == [path]
    assert target({path: "3"}, {path: "2"}, {path: "1"}, here={path: {"2"}})[0] == {path: "3"}


def test_a_certificate_that_is_online_stays_with_its_words():
    path, was, new = ATOM.format("a"), ENTRY.format("old"), ENTRY.format("new")
    files, notes = target({path: new}, {path: was + CERT}, {path: was})
    assert files == {path: was + CERT} and notes["look"] == [path]
    sides = [{path: ("100644", t)} for t in (new, was + CERT, was)]
    assert words(release_tree.joined(*sides, chosen=[path])[0]) == {path: new}
    assert not target({path: new}, {path: new + CERT}, {path: was})[1]["look"]


def test_what_was_changed_online_in_the_site_is_named():
    path = "web/app/page.tsx"
    files, notes = target({path: "2"}, {path: "3"}, {path: "1"})
    assert files == {path: "2"} and notes["site"] == [path]
    assert release_tree.lost_files({}, {path: "3", "web/components/study/hands/a.tsx": "h"}) == [path]


def test_a_reading_stays_as_it_is_online_with_all_that_is_its_own():
    text, figure, drill = READING.format("a"), "library/developments/a/figure.yaml", DRILLS.format("a")
    ours, live = {text: "2", figure: "2", drill: "2", READING.format("a.b"): "2"}, {text: "3", figure: "1", drill: "1", READING.format("a.b"): "1"}
    files, notes = target(ours, live, {p: "1" for p in ours})
    assert files == {**live, READING.format("a.b"): "2"} and notes["online"] == [text]


def test_certificates_go_with_the_version_of_their_text():
    text, sheet = "library/atlas/lists.md", "library/atlas/certificates/lists.json"
    assert target({text: "2", sheet: "2"}, {sheet: "3"}, {sheet: "1"})[0] == {text: "2", sheet: "2"}
    assert target({text: "2", sheet: "2"}, {text: "3", sheet: "3"}, {text: "1", sheet: "1"})[0] == {text: "3", sheet: "3"}


def test_an_entry_that_links_to_nothing_gives_way():
    path = ATOM.format("a")
    assert target({path: "x: 1"}, {path: "x: '[[gone.away]]'"}, {path: "x: 1"})[0] == {path: "x: 1"}


def test_the_list_of_the_things_that_compute_keeps_those_of_both():
    head, end = 'import { Lamp } from "./Lamp";\n\nexport const OBJECTS = {\n', "};\n"
    lamp, wheel = "  lamp: {\n    view: Lamp,\n  },\n", "  wheel: {\n    view: Wheel,\n  },\n"
    found = release_tree.register_of_both(head + lamp + end, 'import { Lamp, Wheel } from "./Wheel";\n' + head + lamp + wheel + end)
    assert found == 'import { Wheel } from "./Wheel";\n' + head + lamp + wheel + end


def test_a_reading_that_only_the_site_has_keeps_its_place():
    plan = lambda readings: yaml.safe_dump({"treatises": [{"id": "t", "inquiries": [{"id": "loops", "question": "?", "readings": readings}]}]})  # noqa: E731
    live = {UNIT: plan([{"id": "one", "question": "1", "exists": "a", "note": "n"}, {"id": "two", "question": "2", "exists": "b"}]), READING.format("a"): "a"}
    files = {UNIT: plan([]), DESIGN: yaml.safe_dump({"readings": [{"id": "one", "question": "1"}]}), READING.format("a"): "a", READING.format("b"): "b"}
    made = release_tree.placed(files, files.get, live, live.get)
    assert yaml.safe_load(made[DESIGN])["readings"] == [{"id": "one", "question": "1", "exists": "a"}, {"id": "two", "question": "2", "exists": "b"}]


def test_the_owner_can_let_atoms_without_a_certificate_through():
    old, new = Commit("old", {}), Commit("new", {ATOM.format("s"): "kind: statement"})
    group = release_tree.mark(release_tree.grouped(*(release_tree.listing(c) for c in ("old", "new", "new")), set())["entries:top"])
    files, held, atoms, faults = release_tree.compose(old, new, {"entries:top": group}, unproved=True)
    assert words(files) == new.files and not (held or atoms or faults)
