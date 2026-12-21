"""The tree check: conflict markers and home-directory paths are refused, ordinary text is not."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_tree import problems


def test_conflict_markers_and_home_paths():
    assert problems("a.md", "x\n<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> origin/main\n") == ["merge conflict markers"]
    assert len(problems("a.md", "see /Users/somebody/arche/file")) == 1
    assert len(problems("a.md", "see /home/somebody/arche/file")) == 1


def test_ordinary_text_passes():
    assert problems("a.md", "A heading\n=======\nand the path ~/arche or /Users/ alone") == []
    assert problems("a.yml", "runs in /home/runner/work/") == []
    assert problems("tools/check_tree.py", "/Users/somebody/x") == []
