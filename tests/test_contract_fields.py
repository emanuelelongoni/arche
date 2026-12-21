"""The optional fields of the gluing contract: accepted when consistent, refused when not."""
import json
from pathlib import Path
import sys

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import validate_atoms

BASE = dict(cluster="test", status="draft", source={"path": "test.md"}, references=[])


@pytest.fixture
def library(tmp_path, monkeypatch):
    lib = tmp_path / "library"
    monkeypatch.setattr(validate_atoms, "LIB", lib)
    atoms = {
        "t.claim": dict(BASE, kind="statement", title="A claim", gist="Every thing is a thing.",
                        body="Let $x$ be a thing. Then $x$ is a thing."),
        "t.claim.proof-direct": dict(
            BASE, kind="proof", proves="t.claim", title="Proof by looking",
            gist="Read the hypothesis; see [[t.claim]].",
            body="*The idea*\n\nLook.\n\n*The argument*\n\n*Step 1.* It is a thing. $\\blacksquare$",
            parts=[{"id": "idea", "title": "The idea"},
                   {"id": "argument", "title": "The argument", "reason": "It carries out the idea."}],
            steps=[{"id": "s1", "title": "Read the hypothesis", "output": "x is a thing."}],
            hypotheses=[{"hypothesis": "x is a thing", "used_in": ["s1"]},
                        {"hypothesis": "x is finite", "used_in": [], "note": "Not assumed."}],
            techniques=[{"atom": "t.tech.look", "citation": "Step 1", "span": ["s1"]}]),
        "t.tech.look": dict(BASE, kind="technique", title="Look", body="Look at it.", grain="move"),
        "t.tech.look-twice": dict(BASE, kind="technique", title="Look twice", body="Look, then look.",
                                  grain="chain", components=["t.tech.look"]),
        "x.t.1": dict(BASE, kind="problem", title="Is it a thing", body="Decide.", cue="unnamed",
                      difficulty=["idea"], exercises=[{"atom": "t.claim", "capability": "apply"}]),
    }
    files = {
        "clusters/test.json": {"inventory": {"statement": 1, "proof": 1, "technique": 2, "problem": 1}},
        "migration/target-status.json": {}, "migration/pending-references.json": {},
        "migration/pending-technique-links.json": [], "migration/crosswalk.json": {},
    }
    for path, value in files.items():
        (lib / path).parent.mkdir(parents=True, exist_ok=True)
        (lib / path).write_text(json.dumps(value))
    (lib / "atoms/test").mkdir(parents=True)

    def write(changes=None):
        for key, atom in atoms.items():
            atom = dict(atom, id=key, **(changes or {}).get(key, {}))
            (lib / "atoms/test" / f"{key}.yaml").write_text(yaml.safe_dump(atom, allow_unicode=True))
    return write


def test_consistent_contract_fields_are_accepted(library, capsys):
    library()
    validate_atoms.check()
    assert capsys.readouterr().out.startswith("5 atoms")


PROOF = "t.claim.proof-direct"


@pytest.mark.parametrize("key, change, message", [
    (PROOF, {"parts": [{"id": "idea", "title": "The plan"}]}, "no heading line"),
    (PROOF, {"parts": [{"id": "argument", "title": "The argument"}, {"id": "idea", "title": "The idea"}]},
     "out of order"),
    (PROOF, {"hypotheses": [{"hypothesis": "x is a thing", "used_in": ["s9"]}]}, "unknown step"),
    (PROOF, {"hypotheses": [{"hypothesis": "x is finite", "used_in": []}]}, "unused without a note"),
    (PROOF, {"techniques": [{"atom": "t.tech.look", "citation": "Step 1", "span": ["s2"]}]}, "technique span"),
    (PROOF, {"techniques": [{"atom": "t.claim", "citation": "Step 1", "span": "whole"}]}, "technique atom"),
    (PROOF, {"gist": "See [[t.absent]]."}, "does not resolve"),
    (PROOF, {"body": "**Proof.**\n\n*The idea*\n\nLook.\n\n*The argument*\n\nDone."}, "own heading"),
    ("t.claim", {"title": "A claim."}, "full stop"),
    ("t.tech.look-twice", {"components": ["t.claim"]}, "not another technique"),
    ("x.t.1", {"exercises": [{"atom": "t.absent", "capability": "apply"}]}, "unknown atom"),
])
def test_inconsistent_contract_fields_are_refused(library, key, change, message):
    library({key: change})
    with pytest.raises(ValueError, match=message):
        validate_atoms.check()


@pytest.mark.parametrize("key, change", [
    ("t.claim", {"grain": "move"}),                      # only a technique has a grain
    ("t.claim", {"cue": "named"}),                       # only a problem has a cue
    ("t.claim", {"hypotheses": [{"hypothesis": "h", "used_in": []}]}),   # only a proof or solution
    ("x.t.1", {"exercises": [{"atom": "t.claim", "capability": "use"}]}),  # not one of the seven
    ("x.t.1", {"difficulty": ["hard"]}),
    ("t.tech.look", {"grain": "trick"}),
])
def test_schema_refuses_misplaced_or_unknown_values(library, key, change):
    from jsonschema import ValidationError
    library({key: change})
    with pytest.raises(ValidationError):
        validate_atoms.check()
