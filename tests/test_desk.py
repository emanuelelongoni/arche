"""An approval at the editor's desk counts for one state of a text, and only once Astra has settled it."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools" / "desk"))
import approved  # noqa: E402


def text(name, mark="1", ready=True):
    return {"id": f"reading:{name}", "title": name, "mark": mark, "ready": ready, "review": "read" if ready else "unread", "left": 0}


def verdict(name, say="approve", mark="1", words=""):
    return {"text": f"reading:{name}", "title": name, "say": say, "mark": mark, "words": words}


def test_only_an_approved_settled_unchanged_text_is_free():
    free, held = approved.sort(
        [verdict("good"), verdict("changed"), verdict("early"), verdict("gone"), verdict("bad", "reject", words="too long")],
        [text("good"), text("changed", mark="2"), text("early", ready=False), text("bad"), text("silent")])
    assert list(free) == ["reading:good"]
    why = dict(held)
    assert set(why) == {"changed", "early", "gone", "bad"}
    assert "changed since" in why["changed"] and "Astra" in why["early"] and why["bad"] == "rejected: too long"


def test_both_forms_of_the_database_answer_are_read():
    row = {"id": "a", "data": verdict("good"), "version": 1}
    assert approved.documents(json.dumps({"docs": [row]})) == [row]
    assert approved.documents("{\"count\": 1}\n<untrusted-document-x>\n" + json.dumps(row) + "\n</untrusted-document-x>") == [row]
