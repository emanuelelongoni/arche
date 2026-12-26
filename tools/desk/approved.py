#!/usr/bin/env python3
"""Which texts may go online: those that the editor approved at the desk, Astra has settled, and nobody has changed since.

    python3 tools/desk/approved.py <verdicts.json> <texts.json>

<verdicts.json> is what db_list (collection "verdicts", as_file) gives for the desk; <texts.json> is a fresh one from
collect.py, since an approval holds for the text as it was read. Prints the approved texts, then what holds others back.
"""
import json
import re
import sys
from pathlib import Path


def documents(text):
    """The documents in an answer of db_list, whether whole JSON or one object to a line between other lines."""
    try:
        found = json.loads(text)
        return found["docs"] if isinstance(found, dict) and "docs" in found else found
    except json.JSONDecodeError:
        rows = [json.loads(line) for line in text.splitlines() if re.match(r'\{.*"data"', line)]
        return rows


def sort(verdicts, texts):
    """({text id: text} that may go online, [(title, why not)])"""
    now, free, held = {t["id"]: t for t in texts}, {}, []
    for v in verdicts:
        text = now.get(v["text"])
        if v["say"] != "approve":
            held.append((v["title"], {"changes": "needs changes", "reject": "rejected"}[v["say"]] + (f": {v['words']}" if v.get("words") else "")))
        elif text is None:
            held.append((v["title"], "is online already, or gone"))
        elif text["mark"] != v["mark"]:
            held.append((v["title"], "approved, but changed since: the editor has to look again"))
        elif not text["ready"]:
            held.append((v["title"], f"approved, but not settled by Astra ({text['review']}, {text['left']} claims open)"))
        else:
            free[text["id"]] = text
    return free, held


if __name__ == "__main__":
    verdicts = [d["data"] for d in documents(Path(sys.argv[1]).read_text())]
    free, held = sort(verdicts, json.loads(Path(sys.argv[2]).read_text())["texts"])
    print(f"{len(free)} may go online")
    for i, t in free.items():
        print(f"  {i}  {t['title']}")
    print(f"{len(held)} may not")
    for title, why in held:
        print(f"  {title}: {why}")
