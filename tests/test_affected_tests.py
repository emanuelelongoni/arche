"""tools/affected_tests.py chooses tests from changed paths, on a small invented tree."""
import sys
from pathlib import Path

import pytest

from conftest import run_tool

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import affected_tests  # noqa: E402

FILES = {
    "tools/shared.py": "import json\n",
    "tools/reader.py": "from shared import load\n",
    "tools/report.py": "import reader\n",
    "tools/lonely.py": "import json\n",
    "tools/unused.py": "import json\n",
    "tests/test_reader.py": 'run_tool("reader.py", "mod.cone.chase")\n',
    "tests/test_report.py": 'run_tool("report.py")\nopen("tests/fixtures/work/a.jsonl")\n# Arche.SwapField.order\n',
    "tests/test_lonely.py": "import lonely\n# reads clusters/cone and S.p216-219\n",
    "tests/test_plain.py": 'assert "tests/cone.lean" and "Arche.Cone.lift" and "crosswalk.json"\n',
    "tests/fixtures/work/a.jsonl": "",
}
EVERY = ["tests"]
PLAIN = "tests/test_plain.py"  # names no tool, so any tool change selects it


@pytest.fixture
def tree(tmp_path):
    for name, text in FILES.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def select(*changed):
        return affected_tests.select(changed, root=tmp_path)

    select.root = tmp_path
    return select


@pytest.mark.parametrize("path", [
    "tests/conftest.py", "schema/atom.schema.json", ".github/workflows/validate.yml",
    "pyproject.toml", "tests/helpers.py", "tests/fixtures/loose.json",
])
def test_shared_and_unrecognised_paths_select_the_whole_suite(tree, path):
    assert tree(path) == EVERY
    assert tree("docs/note.md", path, "tools/lonely.py") == EVERY


def test_a_tool_selects_its_own_tests_and_those_of_the_tools_that_import_it(tree):
    assert tree("tools/lonely.py") == ["tests/test_lonely.py", PLAIN]
    assert tree("tools/report.py") == [PLAIN, "tests/test_report.py"]
    assert tree("tools/reader.py") == [PLAIN, "tests/test_reader.py", "tests/test_report.py"]
    assert tree("tools/shared.py") == [PLAIN, "tests/test_reader.py", "tests/test_report.py"]
    assert tree("tools/unused.py") == [PLAIN]
    assert tree("tools/reader.py", "tools/lonely.py") == sorted(
        name for name in FILES if name.startswith("tests/test_"))


def test_a_deleted_tool_selects_the_tests_that_still_name_it(tree):
    assert tree("tools/retired.py") == []
    (tree.root / "tools/reader.py").unlink()
    assert tree("tools/reader.py") == ["tests/test_reader.py"]


def test_a_test_selects_itself_and_a_fixture_selects_its_readers(tree):
    assert tree("tests/test_lonely.py") == ["tests/test_lonely.py"]
    assert tree("tests/test_deleted.py") == []
    assert tree("tests/fixtures/work/a.jsonl") == ["tests/test_report.py"]
    assert tree("tests/fixtures/work/new.jsonl") == ["tests/test_report.py"]
    assert tree("tests/fixtures/other/x.json") == []


@pytest.mark.parametrize("path", [
    "docs/research/report.md", "lessons/groups/a.md", "web/app/page.tsx", "AGENTS.md",
    "library/README.md", "commission/README.md", ".claude/skills/x/SKILL.md",
    "library/atoms/cosets/grp.cosets.lagrange.yaml", "library/developments/lagrange.yaml",
    "lean/Arche/Developments/Lagrange/Check01.lean", "library/evidence/replays/lagrange.sage",
])
def test_documents_and_content_no_test_names_select_nothing(tree, path):
    assert tree(path) == []


@pytest.mark.parametrize("path, expected", [
    ("library/atoms/cone/mod.cone.chase.yaml", "tests/test_reader.py"),
    ("library/atoms/cone/mod.cone.chase.proof.yaml", "tests/test_reader.py"),
    ("library/atoms/cone/x.mod.cone.fold.solution.yaml", "tests/test_reader.py"),
    ("library/clusters/cone.json", "tests/test_lonely.py"),
    ("library/sources/S.p216-219.json", "tests/test_lonely.py"),
    ("commission/coverage/S.p216-219.json", "tests/test_lonely.py"),
    ("library/migration/crosswalk.json", PLAIN),
    ("tests/cone.lean", PLAIN),
    ("tests/swap_field.lean", "tests/test_report.py"),
    ("lean/Arche/Lessons/Cone.lean", PLAIN),
])
def test_content_selects_only_the_tests_that_name_it(tree, path, expected):
    assert tree(path) == [expected]
    assert tree("docs/a.md", path) == [expected]


def test_data_read_by_one_tool_counts_as_that_tool(tmp_path):
    for name, text in {"tools/commission.py": "", "tools/mmgraph.py": "",
                       "tools/work.py": "from commission import x\n",
                       "tests/test_work.py": 'run_tool("work.py")\n',
                       "tests/test_validate.py": "import mmgraph\n"}.items():
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / name).write_text(text)
    assert affected_tests.select(["commission/starts.csv"], root=tmp_path) == ["tests/test_work.py"]
    assert affected_tests.select(["graph/nodes/a/b.yaml"], root=tmp_path) == ["tests/test_validate.py"]
    assert affected_tests.select(["commission/programme.md"], root=tmp_path) == []


def test_the_command_prints_one_file_per_line_or_nothing():
    quiet = run_tool("affected_tests.py", "docs/research/report.md", "README.md")
    assert (quiet.returncode, quiet.stdout) == (0, "")
    everything = run_tool("affected_tests.py", "schema/atom.schema.json")
    assert (everything.returncode, everything.stdout) == (0, "tests\n")
    own = run_tool("affected_tests.py", "tools/affected_tests.py").stdout.splitlines()
    assert "tests/test_affected_tests.py" in own and "tests/test_source.py" not in own
    for example in ("tools/source.py", "library/atoms/cone/mod.cone.chase.yaml"):
        others = run_tool("affected_tests.py", example).stdout.splitlines()
        assert others and "tests/test_affected_tests.py" not in others
    skipped = run_tool("affected_tests.py", "--run", "docs/research/report.md")
    assert skipped.returncode == 0 and "No Python test is affected" in skipped.stdout
