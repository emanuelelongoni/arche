"""Compare the published techniques-b values with a replay, lesson by lesson."""

import json
import re
from collections import defaultdict
from itertools import zip_longest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
FINDINGS = ROOT / "lessons/audit/cas/techniques-b-findings.md"
REPLAY = Path(__file__).with_suffix("").with_suffix(".json")
CUT = " ... (cut; full line in the run output)"
ROW = re.compile(r"\| `([^`]+)` \| (.*?)`([^`]*)` \| .* \|")


def historical_rows(lines):
    lessons = defaultdict(list)
    counts = {}
    for number, line in enumerate(lines, 1):
        header = re.fullmatch(r"## (.+\.md)", line)
        if header:
            lesson = header[1]
        count = re.match(r"\| (.+\.md|total) \| (\d+) \|", line)
        if count:
            counts[count[1]] = int(count[2])
        if line.startswith("| `"):
            match = ROW.fullmatch(line)
            if match is None:
                raise ValueError(f"Unparsed historical row on line {number}")
            unit, description, value = match.groups()
            description = description.removesuffix(" | ")
            # An unescaped pipe in a few descriptions moved their tail
            # inside the backticks, before the escaped value separator.
            tail, separator, final_value = value.rpartition(r" \| ")
            if separator:
                description += " | " + tail
                value = final_value
            unit, description, value = (part.replace(r"\|", "|") for part in
                                        (unit, description, value))
            repaired = bool(separator)
            lessons[lesson].append((number, unit, description, value, repaired))
    return lessons, counts


def replay_rows(lines):
    lessons = defaultdict(list)
    for line in lines:
        if line.startswith("##### "):
            lesson = line.removeprefix("##### ")
        elif " | " in line:
            unit, rest = line.split(" | ", 1)
            description, value = rest.rsplit(" | ", 1)
            lessons[lesson].append((unit, description, value))
        elif line and not line.startswith(("GAP ", "#time ")):
            raise ValueError(f"Unparsed replay line: {line!r}")
    return lessons


def main():
    historical, counts = historical_rows(FINDINGS.read_text().splitlines())
    replay = replay_rows(json.loads(REPLAY.read_text())["output"])
    differences = compared = truncated = repaired = 0

    for lesson in dict.fromkeys([*historical, *replay, *counts]):
        if lesson == "total":
            continue
        old_rows = historical.get(lesson, [])
        new_rows = replay.get(lesson, [])
        if len(old_rows) != counts.get(lesson) or len(new_rows) != counts.get(lesson):
            print(f"{lesson}: claim counts (summary, findings, replay) "
                  f"{counts.get(lesson)}, {len(old_rows)}, {len(new_rows)}")
            differences += 1
        for old, new in zip_longest(old_rows, new_rows):
            if old is None or new is None:
                print(f"{lesson}: unmatched row {old!r} -> {new!r}")
                differences += 1
                continue
            number, unit, description, value, fixed_markup = old
            new_unit, new_description, new_value = new
            prefix = value.endswith(CUT)
            matches = new_value.startswith(value.removesuffix(CUT).rstrip()) if prefix else new_value == value
            compared += 1
            truncated += prefix
            repaired += fixed_markup
            if (unit, description) != (new_unit, new_description) or not matches:
                print(f"{lesson}:{number}: {(unit, description, value)!r} -> {new!r}")
                differences += 1

    historical_total = sum(map(len, historical.values()))
    replay_total = sum(map(len, replay.values()))
    if historical_total != counts.get("total") or replay_total != counts.get("total"):
        print(f"Total claims (summary, findings, replay): "
              f"{counts.get('total')}, {historical_total}, {replay_total}")
        differences += 1
    print(f"{compared} rows compared ({truncated} published prefixes, "
          f"{repaired} repaired table delimiters), {differences} differences.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
