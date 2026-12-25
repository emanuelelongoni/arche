"""The proposed units of levels 1 to 6: tools/levels.py and docs/proposals/levels."""
import copy

from tools import levels


def test_the_proposal_is_sound_and_its_pages_are_current():
    assert levels.main([]) == 0


def test_a_broken_link_a_second_name_and_a_circle_are_found():
    trees, plan = copy.deepcopy(levels.load())
    loose = [q for *_, q in levels.walk(trees) if not q.get("designed")]
    first, second = levels.name(loose[0], loose[0]["readings"][0]), levels.name(loose[1], loose[1]["readings"][0])
    plan["order"] = {first: {second: "a reason"}, second: {first: "a reason", "no/such": "a reason"}}
    loose[0]["after"] = [loose[1]["id"]]
    loose[0]["readings"][0]["joins"] = ["no-such-inquiry"]
    trees[-1]["treatises"][-1]["inquiries"][-1]["readings"][0]["role"] = "ornament"
    plan["turns"].append(plan["turns"][0])
    faults = "\n".join(levels.check(trees, plan))
    for part in ("circular", "no-such-inquiry", "no such reading: no/such", "stands on the readings", "unknown role ornament", "turn named twice"):
        assert part in faults


def designed():
    reading = {"id": "a", "question": "Why?", "role": "spine", "answer": "Because.", "opening": "Look.", "able": ["say why"], "atoms": ["x.y"]}
    return {"id": "q", "title": "Whys", "question": "Why?", "answer": "Because.", "belongs": "Whys.", "readings": [reading, {**reading, "id": "b"}]}


def test_the_form_of_a_designed_inquiry():
    assert levels.form(designed()) == []
    q = designed()
    q["readings"][0].update(needs={"q/b": "It is used."}, answer="", helps={"p/c": " "}, atoms=[f"x.{n}" for n in range(12)],
                            leaves={"x.1": "Not now."}, shows={"ornaments": []})
    faults = "\n".join(levels.form(q))
    for part in ("does not come before it", "without answer", "no reason for p/c", "12 statements", "both shown and left out", "ornaments"):
        assert part in faults


def test_the_library_is_asked_for_every_atom_of_a_designed_reading(tmp_path):
    q = designed()
    q["designed"] = True
    q["readings"][0].update(shows={"proofs": ["x.y"], "terms": ["x.z"]}, exists="dev.no.such")
    trees = [{"treatises": [{"inquiries": [q]}]}]
    faults = "\n".join(levels.held(trees, {"x.y": ("statement", None, set())}, tmp_path))
    for part in ("x.y is a statement, listed under proofs", "no such atom: x.z", "no such finished reading: dev.no.such"):
        assert part in faults


def test_the_order_is_traced_from_the_proofs_and_never_circular():
    reading = lambda i, *atoms: {"id": i, "question": "?", "role": "spine", "atoms": list(atoms)}
    trees = [{"treatises": [{"inquiries": [{"id": "p", "readings": [reading("a", "s"), reading("b", "t")]}, {"id": "q", "readings": [reading("c", "u")]}]}]}]
    library = {"s": ("statement", None, set()), "t": ("statement", None, set()), "u": ("statement", None, set()),
               "s.dear": ("proof", "s", {"t", "u"}), "s.cheap": ("proof", "s", {"t"}), "t.only": ("proof", "t", {"s"}), "u.only": ("proof", "u", {"t"})}
    made, left = levels.order(trees, library)
    assert made == {"p/b": {"p/a": "t uses s"}, "q/c": {"p/b": "u uses t"}}
    assert left == [("p/a", "p/b")]


def test_circle():
    assert levels.circle({"a": ["b", "c"], "b": ["c"], "c": []}) is None
    assert set(levels.circle({"a": ["b"], "b": ["c"], "c": ["b"]})) == {"b", "c"}


def test_an_inquiry_counts_only_in_the_first_iteration_that_takes_it():
    trees, plan = levels.load()
    ids = [i for group in levels.iterations(trees, plan).values() for i in group]
    assert len(ids) == len(set(ids)) == len(levels.walk(trees))


def test_what_can_be_written_now_and_what_is_joined_to_nothing(monkeypatch, tmp_path):
    def reading(i, **more):
        return {"id": i, "question": i + "?", "role": "spine", "atoms": ["x.y"], **more}

    def tree(i, *readings):
        return {"id": i, "treatises": [{"id": "t" + i, "inquiries": [{"id": "q" + i, "designed": True, "readings": list(readings)}]}]}

    trees = [tree("a", reading("one", exists="dev.one"), reading("two", needs={"qa/one": "r"}), reading("three", needs={"qa/two": "r"})),
             tree("b", reading("four", exists="dev.four"), reading("five", needs={"qa/one": "r"}), reading("six", missing=[{"kind": "statement"}]))]
    assert [(high, n) for high, _, n, _ in levels.to_write(trees, {"order": {}})] == [(1, "qa/two"), (1, "qb/five")]
    assert [n for _, _, n, _ in levels.to_write(trees, {"order": {}}, ["b"])] == ["qb/five"]
    monkeypatch.setattr(levels, "ROOT", tmp_path)
    (tmp_path / "library/developments").mkdir(parents=True)
    assert [(n, me) for n, _, me, _, _ in levels.joined(trees)] == [(0, "qb/four"), (1, "qa/one")]
    (tmp_path / "library/developments/dev.four.md").write_text("As [there](/read/dev.one#part).")
    assert {me: (out, back) for _, _, me, out, back in levels.joined(trees)} == {"qa/one": (["qb/five"], ["qb/four"]), "qb/four": (["qa/one"], [])}
