"""tools/begun.py: what an open pull request has begun is found, and what is only near is not called begun."""
import base64
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import begun  # noqa: E402

PATCH = """@@ -0,0 +1,9 @@
+---
+id: dev.ana.contract.inverse-function.arm-and-elbow
+title: What does an invertible derivative give?
+commission: the reading "what-invertible-derivative-give" of the inquiry "implicit" in docs/proposals/levels
+---
+
+Text."""
ENTRY = {"id": "what-invertible-derivative-give", "atoms": ["ana.contract.inverse-function"]}


def text(**changed):
    return {"id": "dev.ana.contract.inverse-function.arm-and-elbow", "pull": 1, **begun.head(PATCH), **changed}


def test_the_first_lines_of_a_patch_say_what_it_is():
    assert begun.head(PATCH) == {"title": "What does an invertible derivative give?",
                                 "entry": "what-invertible-derivative-give", "inquiry": "implicit"}
    assert begun.head("") == {"title": "", "entry": None, "inquiry": None}


def kinds(found, question="What does an invertible derivative give?"):
    return [kind for kind, _ in begun.compare(ENTRY, "implicit", question, found)]


def test_begun_by_name_or_by_question():
    assert kinds([text(title="Another title")]) == ["begun"]
    assert kinds([text(entry=None, inquiry=None)]) == ["begun"]


def test_the_same_atom_is_only_near():
    assert kinds([text(entry=None, inquiry=None, title="How is a map undone?")]) == ["near"]
    assert kinds([text(id="dev.top.a.b.c", entry="x", inquiry="y", title="What is a knot?")]) == []


# ---- the whole tool, against a stand-in for GitHub ----

ID = "dev.ana.contract.inverse-function.arm-and-elbow"
FREE = "dev.top.knots.first.shoelace"
DESIGN = """title: Solving
readings:
  - id: what-invertible-derivative-give
    question: What does an invertible derivative give?
    atoms: [ana.contract.inverse-function]
  - id: old
    question: What is written already?
    exists: dev.ana.old.a.b
    atoms: [ana.old.a]
  - id: other
    question: What does nobody ask yet?
    atoms: [ana.none]
"""


def page(title="What does an invertible derivative give?", commission=True):
    named = 'commission: the reading "what-invertible-derivative-give" of the inquiry "implicit" in docs/proposals/levels\n'
    return f"---\nid: x\ntitle: {title}\n{named if commission else ''}---\n\nText.\n"


def sha_of(text):
    data = text.encode()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


class GitHub:
    """Answers what `gh api` asks for. `git` knows no file of this checkout unless `local` holds it."""

    def __init__(self):
        self.trees = {name: {} for name in begun.BRANCHES}
        self.trees[begun.BASE] = {f"{begun.DESIGNS}/implicit.yaml": DESIGN, f"{begun.READINGS}/dev.ana.old.a.b.md": page("Old", False)}
        self.pulls, self.files, self.blobs, self.local, self.commits = [], {}, {}, {}, {}
        self.fails, self.cut, self.asked, self.before = set(), set(), [], {}

    def pull(self, number, files, base=begun.BASE, draft=False, head=None, status="added", patch=True):
        """`files` is {ID: text}."""
        self.pulls = [p for p in self.pulls if p["number"] != number] + [dict(
            number=number, draft=draft, base=dict(ref=base, sha="b" * 40), head=dict(sha=(head or f"{number:x}").ljust(40, "0")))]
        self.files[number] = [self.file(name, text, status, patch) for name, text in files.items()]

    def file(self, name, text, status="added", patch=True):
        self.blobs[sha_of(text)] = text
        shown = f"@@ -0,0 +1,{len(text.splitlines())} @@\n" + "\n".join("+" + line for line in text.splitlines())
        return {"filename": f"{begun.READINGS}/{name}.md", "status": status, "sha": sha_of(text), **({"patch": shown} if patch else {})}

    def commit(self, name):
        sha = sha_of(name + repr(sorted(self.trees[name].items())))
        self.commits[sha] = dict(self.trees[name])  # GitHub keeps what a branch was before
        return sha

    def tree(self, sha):
        for commit, files in self.commits.items():
            for path in {"", *(p.rsplit("/", n)[0] for p in files for n in range(1, p.count("/") + 1))}:
                if sha == (sha_of(commit + path) if path else commit):
                    start = path + "/" if path else ""
                    out = {}
                    for file, text in files.items():
                        if file.startswith(start):
                            part, _, more = file[len(start):].partition("/")
                            self.blobs[sha_of(text)] = text
                            out[part] = sha_of(commit + start + part) if more else sha_of(text)
                    return {"tree": [dict(path=p, sha=s) for p, s in out.items()], "truncated": path in self.cut}
        raise AssertionError(sha)

    def answer(self, path):
        where, _, query = path.partition("?")
        n = int(dict(q.split("=") for q in query.split("&") if q).get("page", 1))
        parts = where.split("/")
        if where == "pulls":
            return self.pulls[(n - 1) * 100:n * 100]
        if parts[0] == "pulls" and len(parts) == 3:
            return self.files[int(parts[1])][:3000][(n - 1) * 100:n * 100]
        if parts[0] == "pulls":
            return {**next(p for p in self.pulls if p["number"] == int(parts[1])), "changed_files": len(self.files[int(parts[1])])}
        if where.startswith("git/ref/heads/"):
            return {"object": {"sha": self.commit(where.removeprefix("git/ref/heads/"))}}
        if where.startswith("git/trees/"):
            return self.tree(parts[2])
        return {"content": base64.b64encode(self.blobs[parts[2]].encode()).decode()}

    def __call__(self, *command, data=None):
        if command == ("git", "rev-parse", "--is-shallow-repository"):
            return subprocess.CompletedProcess(command, 0, "true\n", "")
        if command == ("git", "cat-file", "--batch"):
            rows = []
            for sha in data.decode().splitlines():
                if sha in self.local:
                    text = self.local[sha].encode()
                    rows.append(f"{sha} blob {len(text)}\n".encode() + text + b"\n")
                else:
                    rows.append(f"{sha} missing\n".encode())
            return subprocess.CompletedProcess(command, 0, b"".join(rows), b"")
        assert command[:2] == ("gh", "api") and len(command) == 3, "the check only reads"
        path = command[2].removeprefix(begun.REPO + "/")
        self.asked.append(path)
        self.before.pop(len(self.asked), lambda: None)()
        if any(re.search(f, path) for f in self.fails):
            return subprocess.CompletedProcess(command, 1, "", "gh: Bad Gateway (HTTP 502)")
        return subprocess.CompletedProcess(command, 0, json.dumps(self.answer(path)), "")


@pytest.fixture
def hub(monkeypatch):
    hub = GitHub()
    monkeypatch.setattr(begun, "run", hub)
    monkeypatch.setattr(begun, "PAUSES", (0, 0))
    return hub


@pytest.fixture
def ask(hub, monkeypatch, capsys):
    def ask(*words):
        monkeypatch.setattr(sys, "argv", ["begun.py", *words])
        code = begun.main()
        return code, capsys.readouterr().out
    return ask


def test_an_id_that_nobody_has(hub, ask):
    hub.pull(5, {ID: page()})
    code, said = ask("--id", FREE)
    assert code == 0 and f"{FREE}: nothing found" in said and "free" not in said.replace(FREE, "")
    assert "one writer" in said


@pytest.mark.parametrize("draft", [False, True])
def test_an_id_is_taken_whatever_the_title_and_without_a_commission(hub, ask, draft):
    hub.pull(5, {ID: page("How is a map undone?", commission=False)}, base="main", draft=draft)
    code, said = ask("--id", ID)
    assert code == 1 and f"{ID}: taken\n" in said and f"{begun.READINGS}/{ID}.md" in said
    assert f"#5{' (draft)' if draft else ''} into main at bbbbbbbbbbbb, added, at 500000000000" in said


@pytest.mark.parametrize("name", begun.BRANCHES)
def test_an_id_on_a_branch(hub, ask, name):
    hub.trees[name][f"{begun.READINGS}/{ID}.md"] = page()
    code, said = ask("--id", ID)
    assert code == 1 and f"{name} at {hub.commit(name)[:12]}" in said and hub.commit(name) in said


def test_mirrors_stand_together_and_still_block(hub, ask):
    hub.pull(5, {ID: page()}, base="main")
    hub.pull(6, {ID: page()})
    code, said = ask("--id", ID)
    assert code == 1 and said.count("the same file") == 1 and "#5" in said and "#6" in said and "different" not in said
    hub.pull(7, {ID: page("Another title")})
    code, said = ask("--id", ID)
    assert code == 1 and "taken, with 2 different contents" in said and "#7" in said


def test_a_rename_takes_the_new_id(hub, ask):
    hub.pull(5, {ID: page()}, status="renamed")
    hub.files[5][0].update(previous_filename=f"{begun.READINGS}/{FREE}.md", patch="@@ -3 +3 @@\n-title: A\n+title: B")
    assert ask("--id", ID)[0] == 1 and ask("--id", FREE)[0] == 0
    code, said = ask("implicit")  # its text comes from the file, not from the patch
    assert code == 1 and "begun: " + ID in said and "title: B" not in said


def test_a_change_counts_only_where_its_base_is_not_read(hub, ask):
    hub.pull(5, {ID: page()}, status="modified", base="claude/a-branch")
    assert ask("--id", ID)[0] == 1
    hub.pull(5, {ID: page()}, status="modified")  # then the branch itself says whether it is there
    assert ask("--id", ID)[0] == 0
    hub.pull(5, {ID: page()}, status="removed", base="claude/a-branch")
    assert ask("--id", ID)[0] == 0


def test_a_design(hub, ask):
    hub.pull(5, {ID: page("Another title")})
    code, said = ask("implicit")
    assert code == 1 and re.search(r"begun +what-invertible", said) and "#5 into" in said
    assert re.search(r"written +old", said) and f"dev.ana.old.a.b  {begun.BASE} at" in said
    assert re.search(r"nothing found other", said) and sha_of(DESIGN)[:12] in said


def without_the_written_one(hub):
    text = DESIGN.replace("    exists: dev.ana.old.a.b\n", "").replace("ana.old.a]", "ana.x]")
    hub.trees[begun.BASE][f"{begun.DESIGNS}/implicit.yaml"] = text


def test_what_is_only_near_warns_and_does_not_block(hub, ask):
    without_the_written_one(hub)
    hub.pull(5, {ID: page("How is a map undone?", commission=False)})
    code, said = ask("implicit")
    assert code == 0 and "near: " + ID in said and "begun:" not in said


def test_a_merged_reading_that_the_design_forgot(hub, ask):
    without_the_written_one(hub)
    for name in begun.BRANCHES:
        hub.trees[name][f"{begun.READINGS}/{ID}.md"] = page()
    code, said = ask("implicit")
    assert code == 1 and said.count("begun: " + ID) == 1 and "main at" in said


def test_later_pages_of_pull_requests_and_of_files(hub, ask):
    for n in range(1, 120):
        hub.pull(n, {})
    hub.pull(120, {**{f"dev.a.b.c.n{i}": page(str(i)) for i in range(230)}, ID: page()})
    code, said = ask("--id", ID)
    assert code == 1 and "#120" in said and "Not read" not in said and "120 open" in said


def test_a_file_list_that_github_cuts_off(hub, ask):
    many = {f"dev.a.b.c.n{i}": "x" for i in range(3000)}
    hub.pull(5, {**many, ID: page()})
    code, said = ask("--id", ID)
    assert code == 2 and "3000 of its 3001 files are listed" in said
    code, said = ask("--id", "dev.a.b.c.n7")
    assert code == 1 and "3000 of its 3001" in said  # what was found is said all the same


@pytest.mark.parametrize("folder", ["", "library", begun.READINGS])
def test_a_folder_that_github_cuts_off(hub, ask, folder):
    hub.cut.add(folder)
    hub.pull(5, {ID: page()})
    assert ask("--id", FREE)[0] == 2
    code, said = ask("--id", ID)
    assert code == 1 and "cut off the list of files" in said


def test_a_head_that_moves_during_the_look(hub, ask):
    hub.pull(5, {ID: page()}, head="aaa")
    hub.before[3] = lambda: hub.pull(5, {FREE: page()}, head="ccc")  # after its files were read
    code, said = ask("--id", ID, FREE)
    assert code == 1 and f"{ID}: nothing found" in said and f"{FREE}: taken" in said and "at ccc" in said


def test_a_pull_request_that_is_opened_or_merged_during_the_look(hub, ask):
    def merged():
        hub.pulls.clear()
        hub.trees[begun.BASE][f"{begun.READINGS}/{ID}.md"] = page()
        hub.pull(6, {FREE: page()})
    hub.pull(5, {ID: page()})
    hub.before[8] = merged
    code, said = ask("--id", ID, FREE)
    assert code == 1 and f"{ID}: taken\n" in said and "#5" not in said and "#6" in said


def test_a_head_that_never_rests(hub, ask):
    hub.pull(5, {})
    answer = hub.answer

    def moving(path):
        out = answer(path)
        if path.startswith("pulls?"):
            hub.pull(5, {}, head=f"{len(hub.asked):x}")
        return out
    hub.answer = moving
    code, said = ask("--id", ID)
    assert code == 2 and "changed during each" in said


def test_the_branches_of_this_checkout_are_never_asked(hub, ask):
    """A stale or missing local branch cannot mislead: only GitHub names revisions, and git is asked for exact files."""
    hub.local[sha_of(DESIGN)] = DESIGN
    hub.pull(5, {ID: page()})
    ask("implicit")
    assert "git/ref/heads/main" in hub.asked and f"git/blobs/{sha_of(DESIGN)}" not in hub.asked


def test_a_patch_that_github_does_not_show(hub, ask):
    hub.pull(5, {ID: page("Another title")}, patch=False)
    code, said = ask("implicit")  # this checkout lacks the file, so it comes from GitHub
    assert code == 1 and "begun: " + ID in said
    hub.fails.add("git/blobs/" + sha_of(page("Another title")))
    without_the_written_one(hub)
    code, said = ask("implicit")
    assert code == 2 and f"{ID} in #5" in said and "near: " + ID in said  # the atom is in its ID
    assert ask("--id", ID)[0] == 1 and "Not read" not in ask("--id", FREE)[1]  # an ID needs no text


@pytest.mark.parametrize("broken", ["^pulls\\?", "^pulls\\?.*page=2", "^pulls/7/files", "^git/ref/heads/main", "^git/trees/"])
def test_a_request_that_fails_never_reads_as_nothing_found(hub, ask, broken):
    for n in range(1, 102):
        hub.pull(n, {ID: page()} if n == 1 else {})
    hub.fails.add(broken)
    code, said = ask("--id", FREE)
    assert code == 2 and "Not read" in said and "no answer" in said
    if broken != "^pulls\\?":
        code, said = ask("--id", ID)
        assert code == 1 and "#1 into" in said and "Not read" in said


def test_a_request_that_fails_once_is_asked_again(hub, ask):
    hub.fails.add("^pulls")
    hub.before[2] = hub.fails.clear
    assert ask("--id", FREE)[0] == 0


def test_an_answer_that_is_cut_off(hub, ask, monkeypatch):
    def cut(*command):
        done = hub(*command)
        done.stdout = done.stdout[:-2] if "/pulls/5/files" in command[-1] else done.stdout
        return done
    hub.pull(5, {ID: page()})
    monkeypatch.setattr(begun, "run", cut)
    code, said = ask("--id", ID)
    assert code == 2 and "#5" in said


def test_a_design_that_is_not_there_does_not_hide_what_was_found(hub, ask):
    hub.pull(5, {ID: page()})
    assert ask("no-such")[0] == 2
    code, said = ask("no-such", "--id", ID)
    assert code == 1 and "no design of this name" in said


def test_a_design_only_in_this_checkout(hub, ask, monkeypatch, tmp_path):
    (tmp_path / begun.DESIGNS).mkdir(parents=True)
    (tmp_path / begun.DESIGNS / "new.yaml").write_text(DESIGN.replace("    exists: dev.ana.old.a.b\n", ""))
    monkeypatch.setattr(begun, "ROOT", tmp_path)
    code, said = ask("new")
    assert code == 0 and "in this checkout only" in said


def test_what_is_no_reading_id_is_refused(hub, ask):
    for wrong in ("grp.a.b", "library/developments/dev.a.b.md", "dev.a.b.md"):
        with pytest.raises(SystemExit) as stop:
            ask("--id", wrong)
        assert stop.value.code == 2
    assert not hub.asked


def test_a_fault_of_the_tool_is_not_a_match(tmp_path):
    """Without `gh` nothing is known, and a crash must not exit with 1."""
    tool = Path(begun.__file__)
    done = subprocess.run([sys.executable, tool, "--id", ID], capture_output=True, text=True, env={"PATH": str(tmp_path)})
    assert done.returncode == 2 and "gh is not installed" in done.stdout


def test_all_lists_every_text(hub, ask):
    hub.pull(5, {ID: page()}, draft=True)
    code, said = ask("--all")
    assert code == 0 and re.search(rf"implicit +{ID}  What does", said) and "#5 (draft)" in said


def test_a_partial_header_reloads_the_exact_blob_or_says_unknown(hub, ask):
    without_the_written_one(hub)
    original = page("A different title")
    hub.pull(5, {FREE: original}, draft=True)
    row = hub.files[5][0]
    row["patch"] = row["patch"].split("+commission:")[0]
    code, said = ask("implicit")
    assert code == 1 and f"begun: {FREE}" in said and "#5 (draft)" in said
    hub.fails.add("git/blobs/" + row["sha"])
    assert ask("implicit")[0] == 2
    assert ask("--id", FREE)[0] == 1


@pytest.mark.parametrize("padding", ["# comment\n" * 17, ""])
def test_a_commission_can_wrap_or_follow_a_long_header(hub, ask, padding):
    without_the_written_one(hub)
    text = page("A different title").replace("commission:", padding + "commission:")
    hub.pull(5, {FREE: text.replace(" of the inquiry", "\n  of the inquiry")}, patch=False)
    assert ask("implicit")[0] == 1


def test_a_commission_quoted_in_the_body_is_not_a_match(hub, ask):
    without_the_written_one(hub)
    hub.pull(5, {FREE: page("Another title", False) + page()})
    assert ask("implicit")[0] == 0


@pytest.mark.parametrize("commission", [True, False])
def test_a_merged_reading_can_have_a_different_atom(hub, ask, commission):
    without_the_written_one(hub)
    text = page("A different title") if commission else page(commission=False)
    hub.trees["main"][f"{begun.READINGS}/{FREE}.md"] = text
    code, said = ask("implicit")
    assert code == 1 and f"begun: {FREE}" in said


@pytest.mark.parametrize("repeat", [True, False])
def test_incomplete_short_file_lists_are_unknown_but_keep_the_hits(hub, ask, repeat):
    hub.pull(5, {ID: page(), FREE: page("Another title")})
    original = hub.answer

    def partial(path):
        response = original(path)
        if path.startswith("pulls/5/files"):
            return response[:1] * (2 if repeat else 1)
        return response

    hub.answer = partial
    code, said = ask("--id", FREE)
    assert code == 2 and "1 of its 2 files" in said
    assert ask("--id", ID)[0] == 1


def test_recheck_files_when_only_the_base_revision_moves(hub, ask):
    hub.pull(5, {ID: page()})
    original = hub.answer

    def moving(path):
        if path.startswith("pulls?") and "pulls/5" in hub.asked:
            hub.pulls[0]["base"]["sha"] = "c" * 40
            hub.files[5] = [hub.file(FREE, page(), "added", True)]
        return original(path)

    hub.answer = moving
    code, said = ask("--id", ID, FREE)
    assert code == 1 and f"{FREE}: taken" in said and f"{ID}: nothing found" in said
    assert "cccccccccccc" in said and "bbbbbbbbbbbb" not in said


def test_mismatched_remote_blob_is_not_evidence(hub, ask):
    without_the_written_one(hub)
    hub.pull(5, {FREE: page()}, patch=False)
    hub.blobs[sha_of(page())] = page("An unrelated reading", False)
    code, said = ask("implicit")
    assert code == 2 and "mismatched blob" in said


def test_local_history_reads_only_the_requested_commits(tmp_path, monkeypatch):
    monkeypatch.setattr(begun, "ROOT", tmp_path)

    def git(*args):
        return subprocess.check_output(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                                        "-c", "commit.gpgSign=false", *args], cwd=tmp_path, text=True).strip()

    git("init", "-q")
    folder = tmp_path / begun.READINGS
    folder.mkdir(parents=True)
    old, new = folder / f"{ID}.md", folder / f"{FREE}.md"
    old.write_text(page("An entrée"))
    git("add", ".")
    git("commit", "-qm", "base")
    base = git("rev-parse", "HEAD")
    old.rename(new)
    git("add", "-A")
    git("commit", "-qm", "move")
    tip = git("rev-parse", "HEAD")
    new.write_text("uncommitted")
    before = git("show-ref"), git("status", "--porcelain")
    sha = sha_of(page("An entrée"))
    assert begun.local_files(base, tip) == [dict(filename=f"{begun.READINGS}/{FREE}.md", sha=sha, status="added")]
    assert begun.local_files(tip, tip) == []
    assert begun.local_files(base, "a" * 40) is None
    assert begun.local_blobs(["a" * 40, sha, sha]) == {sha: page("An entrée").encode()}
    assert before == (git("show-ref"), git("status", "--porcelain"))


def test_a_partial_scan_does_not_clear_a_second_id(hub, ask):
    hub.pull(5, {ID: page()})
    hub.fails.add("git/ref/heads/main")
    code, said = ask("--id", ID, FREE)
    assert code == 1 and f"{ID}: taken" in said and f"{FREE}: unknown" in said and "Incomplete scan" in said


def test_one_blob_is_compared_for_all_its_locations(hub, ask):
    without_the_written_one(hub)
    hub.pull(5, {ID: page()}, patch=False)
    hub.trees["main"][f"{begun.READINGS}/{FREE}.md"] = page()
    code, said = ask("implicit", "--all")
    assert code == 1 and f"begun: {ID}" in said and f"begun: {FREE}" in said
    assert hub.asked.count("git/blobs/" + sha_of(page())) == 1


def test_repeated_full_page_is_a_gap(hub, ask):
    hub.pull(5, {f"dev.a.b.c.n{i}": "x" for i in range(100)})
    original = hub.answer
    hub.answer = lambda path: hub.files[5] if path.startswith("pulls/5/files") else original(path)
    code, said = ask("--id", FREE)
    assert code == 2 and "same page" in said
