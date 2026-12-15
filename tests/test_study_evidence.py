"""A broken proof map must stop publication even when both endpoints have the same type."""
import shutil
import subprocess
import sys

import pytest

from conftest import REPO, run_tool


@pytest.mark.parametrize("old,new,missing", [
    ("Arche.OrbitCounting.countFirst", "Arche.OrbitCounting.splitFirst", "countFirst"),
    ("<code>Nonempty X</code>", "", "Nonempty X"),
])
def test_incomplete_study_evidence(tmp_path, old, new, missing):
    # A test-only copy of the real study entry. The shared validator must
    # reject it before running Lake or issuing any build status.
    page = tmp_path / "orbit-counting.html"
    source = (REPO / "library/study" / page.name).read_text()
    assert source.count(old) == 1
    page.write_text(source.replace(old, new))
    result = run_tool("validate_atoms.py", "--study", str(page))
    assert result.returncode != 0
    assert "grp.actions.orbit-counting.proof-" in result.stderr
    assert missing in result.stderr


@pytest.mark.parametrize("edit,missing", [
    ("swap", "countFirst"),
    ("drop", "Nonempty X"),
])
def test_synchronised_page_and_atoms_cannot_change_the_proof(tmp_path, edit, missing):
    # Copy just the editable parts, sharing the remaining inputs read-only.
    for folder in ("tools", "library", "library/atoms", "lean"):
        (tmp_path / folder).mkdir()
    for path in ("schema", "tests", "lean/Arche", "library/sources", "library/clusters",
                 "library/evidence", "library/migration"):
        (tmp_path / path).symlink_to(REPO / path)
    for path in (REPO / "tools").glob("*.py"):
        shutil.copyfile(path, tmp_path / "tools" / path.name)
    for path in (REPO / "library/atoms").iterdir():
        if path.name != "actions":
            (tmp_path / "library/atoms" / path.name).symlink_to(path)
    for folder in ("library/atoms/actions", "library/study"):
        shutil.copytree(REPO / folder, tmp_path / folder)

    page = tmp_path / "library/study/orbit-counting.html"
    atoms = tmp_path / "library/atoms/actions"
    if edit == "swap":
        for path in [page, atoms / "grp.actions.orbit-counting.proof-count-pairs-two-ways.yaml",
                     atoms / "grp.actions.orbit-counting.proof-reduce-to-one-orbit.yaml"]:
            source = path.read_text().replace("countFirst", "temporaryName")
            path.write_text(source.replace("splitFirst", "countFirst").replace("temporaryName", "splitFirst"))
    else:
        page.write_text(page.read_text().replace("<code>Nonempty X</code> and", ""))
        path = atoms / "grp.actions.orbit-counting.proof-reduce-to-one-orbit.yaml"
        path.write_text(path.read_text().replace("Nonempty X, ", ""))

    result = subprocess.run([sys.executable, "tools/validate_atoms.py", "--study", "orbit-counting"], cwd=tmp_path,
                            capture_output=True, text=True)
    assert result.returncode != 0
    assert "grp.actions.orbit-counting.proof-" in result.stderr
    assert missing in result.stderr
    assert not (tmp_path / "build/study").exists()
