# What would still be unfinished if every opening issue closed?

Try [the two teams’ maps](../library/study/gluing.html) and
[the field tower](../library/study/finite-towers.html) before reading
the report. It names steps of the solutions.

Run from the root with Python 3, PyYAML and jsonschema. No PDF, network,
Git history or running service is needed. This command never claims work.

```sh
python3 tools/work.py programme --summary --limit 3 | python3 -m json.tool
python3 tools/work.py programme --assume-openings-closed --summary --require-complete
```

The second command prints the report and exits 1 for an incomplete
programme. An invalid input exits 2. Without `--require-complete` a
successful report exits 0 even when it finds work. Opening issue state
is unknown offline. The simulation treats every opening issue as closed
without changing a single continuing assignment.

## Find a small next task

Use the full output for the original units, all journal descendants, the
six [edition reports](coverage/README.md), group changes and any census
findings. Repeated `--unit` selects detail rows only. Counts, holds, build
capacity and offers always cover the commission. To inspect one row use

```sh
python3 tools/work.py programme --unit F.x11.19 | python3 -c \
  'import json,sys; print(json.dumps(json.load(sys.stdin)["rows"], indent=2, ensure_ascii=False))'
python3 tools/work.py coverage --edition F --unit F.x11.19 --part closure
```

In Roman IV, PDF 215, can a strictly increasing sequence of degrees
directed by divisibility still miss degree three? Compare `demands.closure`
with `demands.field`. The latter uses a common stage for two elements.
The former still needs an independent check of the cubic witness and a
teaching proof of the quoted primitive element theorem. The worked field
step cannot settle exhaustion. Return to the intact task and try the
cofinality repair. The preceding exercise needed a different repair. Follow
`F.x11.18` to `splitting-field` for the first root and splitting argument,
now drafted and awaiting an independent reading.

| Continuing owner | A bounded next inspection |
| --- | --- |
| M047 · #210 | Check the two uses of the common stage and the generator step above against the public map. |
| M054 · #217 | In A.xVII.5.16 start with the prime case and list the exceptions before assuming a primitive divisor exists. Preserve the closing suggestion separately. |
| M066 · #229 | Start M066.q01 with a neighbourhood test for bases and subbases. Check for an existing outcome before writing. |
| M083 · #245 | In G.actions.030 follow the orbit–stabiliser coset bijection to its consumer. Check group claims and #120 first. No held group work is released here. |

`offers` gives the stable key, assignment, opening issue, role and next
action. A claim in `rows` identifies the actor and branch. The assignment
owns the survey even after its opening ticket closes. With no journal the
allocator starts empty. Before taking a task, refresh issues, claims,
branches, source access and existing outcomes, including the drafts in
that row. Supply the [shared journal](README.md) as the first positional
argument. `--sources F` declares local access to F for offers. The other
editions remain visible. `--actor`, `--role` and `--limit` refine offers.

## Read the denominators

- `original` reconstructs 611 page blocks, 1,846 provisional numbered
  starts, 1,471 return batches and 205 inquiries. `units` always uses those
  4,133 origins. A split leaves its parent visible. `allocation.counts`
  includes descendants, and `finished` is an allocation disposition only.
  An optional non-empty `exclusion` reason on a `finish` event appears
  under `allocation.excluded`. It never waives a required result.
  Without sources or a journal the 2,457 source surveys need access.
  The other 1,676 are initial candidates, including returns to products,
  permutations and p-groups. Their names resemble page keys.
- `editions` retains separate source and mathematical populations. Follow
  `parts`, `demands`, `residuals` and `unmatched` to named gaps. A missing
  printed answer can be diagnosed when another record names it. A map
  alone cannot reveal an omitted occurrence no one has recorded. A
  partial passage still needs its survey, including informal questions.
- In `obligations`, `demands` counts mapped problem parts and explicit
  additional demands. `assumptions` counts flags for quoted inputs and
  absent prerequisite assessments. `evidence` counts mapped proofs,
  witnesses and solutions, including unassessed ones. A scope-limited
  import is a historical observation. Check the exact revision in
  `editions` and re-read the taught argument. Missing links require
  investigation even when an embedded proof exists. No semantic audit of
  prose, exercise completeness or hidden hypotheses follows from this scan.
- `groups.changes` compares current filenames against 17,557 original
  return IDs. Reconcile each changed identity once, keeping the original
  batch and any later origins. Use `coverage --cluster actions` for the
  catalogue and blueprint. An unchanged filename still needs assessment.
- A required gap, even if assigned, blocks completion. The current public
  inputs index no complete unit release readings. All 4,133 still require
  assessment at that scope. Keep independent review, the integrated Lake
  check and the owner's decision separate. A passed replay cannot supply
  any of them.

For another census, use `programme --compare census.json`. Supply the
[edition comparison fields](README.md#reconcile-a-revision) plus
`observed_pages`, one physical page number per observation. Retain
duplicates. Findings pair each discrepancy with a unit, owner and next
action. Compare physical positions as well as labels. A later edition
requires alignment. The original denominators survive the comparison.

## Rehearse a stop, a finish and a withdrawal

All claims and verdicts below are fictional. Use the same entry point
after an interruption. This exercise runs no Lean build.

```sh
recovery=tests/fixtures/work/recovery-simulation.jsonl
python3 tools/work.py programme "$recovery" --sources F --summary --limit 2
mini=tests/fixtures/work/gluing-verdicts-simulation.jsonl
python3 tools/work.py programme --miniature "$mini" --summary | python3 -c \
  'import json,sys; r=json.load(sys.stdin); print(r["miniature"], r["units"])'
paused="$(mktemp)"
sed '$d' "$mini" > "$paused"
python3 tools/work.py programme --miniature "$paused" --summary | python3 -c \
  'import json,sys; print(json.load(sys.stdin)["miniature"]["remaining"])'
```

The [recovery rehearsal](README.md#resume-a-build-or-independent-reading)
offers an independent reading at `locate/degree` and a rebuild at
`field/together`. Check the stale verdicts and the hold on the cubic.
The separate miniature reruns the [merge rehearsal](rehearsal.md).
Its only inquiry asks where to test a rival map in the two constructions.
It uses two simulated work keys, one for the two proofs and one for the
assembled comparison. Each needs its own writer-briefed check and a
different independent reader. The checks name the exact steps, assumptions,
attempt, transfer, return and scope. The revision uses the
[coverage digest](coverage/README.md) of gluing.html, reader.js,
reader.css, the shared analogy technique and the three Lake and Lean pins.
M098 checks the two contributing revisions separately.

The closed miniature has one complete inquiry. Its verdicts never enter
the real ledger. Removing the final event leaves the join review pending.
Run `python3 -m pytest -q tests/test_programme.py` to also withdraw a
specific proof witness, hide a prerequisite, remove an answer and solution,
reuse a reviewer, change the target list and balance a missing page and
heading with duplicates.
