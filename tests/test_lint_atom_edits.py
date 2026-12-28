"""The edit lint: each rule fires on the mistake it names and is quiet on a sound edit."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from lint_atom_edits import lint

LONG = " ".join(f"word{n}" for n in range(80))
OLD = {"id": "t.proof", "kind": "proof", "body": f"**Proof.** By [[t.lemma]] and [[t.other]]. {LONG}",
       "steps": [{"id": "s1", "output": "A."}, {"id": "s2", "output": "B."}]}
LINKS = [{"atom": a, "capability": "apply", "reason": f"Supplies a half ({a})."} for a in ("t.lemma", "t.other")]
NEW = {"id": "t.proof", "kind": "proof", "title": "Proof by a lemma", "gist": "The lemma gives both halves.", "requires": LINKS,
       "body": f"*Step 1.* By [[t.lemma]], A holds.\n\n*Step 2.* By [[t.other]], B. {LONG} $\\blacksquare$",
       "steps": [{"id": "s1", "output": "A."}, {"id": "s2", "output": "B."}],
       "hypotheses": [{"hypothesis": "H is a subgroup", "used_in": ["s1"], "note": "Through the lemma, in s1."}]}


def rules(new, old=None, shown=None):
    errors, review = lint({a["id"]: a for a in new}, {a["id"]: a for a in old or []}, shown)
    return {rule for _, rule, _ in errors}, {rule for _, rule, _ in review}


def test_a_sound_edit_is_quiet():
    assert rules([NEW], [OLD]) == (set(), set())


def test_rules_on_one_atom():
    def broken(**changes):
        return rules([dict(NEW, **changes)], [OLD])[0]
    assert broken(body=NEW["body"] + " So we are done.") == {"square"}
    assert broken(body=NEW["body"].replace("A holds.", "A holds, as shown above.")) == {"positional"}
    assert broken(body=NEW["body"].replace("By [[t.lemma]]", "Bounded above by [[t.lemma]]")) == set()
    assert broken(gist="*Step 1.* By [[t.lemma]], A holds.") == {"gist"}
    assert broken(hypotheses=[{"hypothesis": "h", "used_in": ["s1"], "note": "Step 2 holds in every group."}]) == {"step-number"}
    assert broken(relations=[{"relation": "uses", "target": "t.lemma", "reason": "The action on G/grp.homs."}]) == {"dangling-prefix"}
    assert broken(steps=NEW["steps"][:1]) == {"steps"}


def test_rules_that_compare_with_the_base():
    short = dict(NEW, body="By [[t.lemma]] and [[t.other]], done. $\\blacksquare$", steps=[{"id": "s1", "output": "A."}])
    assert rules([short], [OLD])[1] == {"shrunk", "ids"}
    assert rules([dict(NEW, body=NEW["body"].replace("[[t.other]]", "the other lemma"))], [OLD])[1] == {"references"}
    assert rules([NEW], [OLD], {"t.proof": {"dev.t"}})[1] == {"shown"}
    old = {"id": "x.t.1.solution", "kind": "solution", "body": "**Answer.** Two.\n\nBecause one and one."}
    assert rules([dict(old, body="*Step 1.* One and one make two.")], [old])[0] == {"answer"}
    tech = {"id": "tech.t", "kind": "technique", "body": "Do it.", "details": {"instances": ["t.a", "t.b"]}}
    assert rules([dict(tech, details={"instances": ["t.a"]})], [tech])[1] == {"instances"}


def test_remarks_may_follow_the_square():
    parts = [{"id": "argument", "title": "The argument"}, {"id": "remarks", "title": "Remarks"}]
    good = "*The argument*\n\nSo. $\\blacksquare$\n\n*Remarks*\n\nFiniteness was not used."
    bad = "*The argument*\n\nSo.\n\n*Remarks*\n\nFiniteness was not used. $\\blacksquare$"
    base = {"id": "t.p", "kind": "proof", "title": "T", "parts": parts}
    assert "square" not in rules([dict(base, body=good)])[0]
    assert "square" in rules([dict(base, body=bad)])[0]


def test_a_new_mention_needs_a_link():
    assert rules([dict(NEW, requires=LINKS[:1])])[1] == {"unlinked"}
    # A mention the earlier body already made is not this edit's doing.
    assert "unlinked" not in rules([dict(NEW, requires=LINKS[:1])], [OLD])[1]


def test_a_comparison_is_linked_to_what_it_compares():
    atom = dict(NEW, kind="comparison", requires=LINKS[:1], compares=[LINKS[1]["atom"]])
    assert "unlinked" not in rules([atom])[1]


def test_rules_across_atoms():
    twins = [dict(NEW, id="t.one"), dict(NEW, id="t.two")]
    assert "duplicate" in rules(twins)[0]
    stock = [{"id": f"t.{n}", "kind": "statement", "title": "T", "body": f"Claim {n}.",
              "parts": [{"id": "p", "title": "P", "reason": "The main observation explains the choice."}]} for n in range(4)]
    assert rules(stock)[0] == {"stock"}
    assert rules(stock[:3])[0] == set()
    # A reason the atoms already carried is not reported against this edit.
    assert rules(stock, stock)[0] == set()
    proofs = [{"id": f"t.{n}.proof", "kind": "proof", "title": "T", "proves": f"t.{n}", "body": "So. $\\blacksquare$",
               "requires": [{"atom": f"t.{n}", "capability": "read", "reason": "This is the assertion to be proved."}]}
              for n in range(5)]
    assert rules(proofs)[0] == set()
    problem = {"id": "x.t.2", "kind": "problem", "title": "P", "body": "Do.",
               "exercises": [{"atom": "x.t.1", "capability": "apply"}]}
    assert rules([problem])[0] == {"exercises"}


def test_an_inherited_atom_is_only_compared():
    assert rules([dict(OLD, body=OLD["body"] + " As shown above.")], [OLD]) == (set(), set())


def test_no_proof_is_called_by_a_letter():
    lettered = dict(OLD, body=OLD["body"] + " Proof B needs less.")
    assert rules([lettered], [OLD])[0] == {"proof-letter"}
    assert rules([dict(OLD, relations=[{"relation": "uses", "target": "t.lemma", "reason": "Proofs A and B rest on it."}])], [OLD])[0] == {"proof-letter"}
    assert rules([dict(OLD, body=OLD["body"] + " The counting proof needs less.")], [OLD])[0] == set()
