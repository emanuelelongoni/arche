"""The reader of the editors' comments (tools/editorial.py), against a small stand-in for the site."""
import json
import sys
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import editorial

ID = "3f0a1c5e-0000-4000-8000-00000000000{}"


def comment(n, **more):
    return {"id": ID.format(n), "page": "/read/x", "title": "A reading", "spot": {"kind": "Words", "quote": "so $G$\n is cyclic", "heading": None},
            "words": "Why?\nIt is not.", "version": "0123456789abcdef", "at": "2026-12-31T10:00:00Z", "changed": f"2026-12-31 10:00:00.12345{n}+00",
            "handed": None, "reply": None, **more}


@pytest.fixture
def site(monkeypatch, tmp_path):
    got = []

    class Site(BaseHTTPRequestHandler):
        comments, stale, status = [comment(1), comment(2, handed="x", reply="Which one?")], [], 200

        def answer(self, body):
            self.send_response(self.status)
            self.end_headers()
            self.wfile.write(json.dumps(body if self.status == 200 else {"why": "closed"}).encode())

        def do_GET(self):
            got.append(self.headers["authorization"])
            self.answer({"comments": self.comments})

        def do_POST(self):
            sent = json.loads(self.rfile.read(int(self.headers["content-length"])))
            got.append(sent)
            self.answer({"done": [a["id"] for a in sent if a["id"] not in self.stale]})

        def log_message(self, *_):
            pass

    server = HTTPServer(("127.0.0.1", 0), Site)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    for name, value in {"EDITORIAL_SITE": f"http://127.0.0.1:{server.server_port}", "EDITORIAL_SEEN": str(tmp_path / "seen.json"), "NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}.items():
        monkeypatch.setenv(name, value)
    monkeypatch.delenv("EDITORIAL_KEY", raising=False)
    yield Site, got
    server.shutdown()


def test_the_list_leaves_out_what_waits_for_its_editor(site, capsys):
    assert editorial.main(["list"]) == 0
    text = capsys.readouterr().out
    assert ID.format(1) in text and "words: so $G$ is cyclic" in text and "    > It is not." in text
    assert ID.format(2) not in text


def test_an_answer_names_the_comment_as_it_was_read(site, tmp_path):
    Site, got = site
    editorial.main(["list"])
    file = tmp_path / "answer.md"
    file.write_text("Repaired.\n", encoding="utf-8")
    assert editorial.main(["reply", ID.format(1), "--file", str(file), "--settle"]) == 0
    assert got[-1] == [{"id": ID.format(1), "changed": "2026-12-31 10:00:00.123451+00", "reply": "Repaired.", "settles": True}]
    Site.stale = [ID.format(1)]
    assert editorial.main(["take", ID.format(1)]) == 1


def test_nothing_is_answered_that_was_not_read(site):
    with pytest.raises(SystemExit, match="Run `list` first"):
        editorial.main(["take", ID.format(1)])


def test_a_refused_key_is_said_in_words(site):
    site[0].status = 403
    with pytest.raises(SystemExit, match="refused the key"):
        editorial.main(["list"])


def test_the_states():
    states = [editorial.state(comment(1, handed=h, reply=r)) for h, r in ((None, None), ("x", None), ("x", "?"), (None, "?"))]
    assert states == ["new", "taken", "asked", "reopened"]
