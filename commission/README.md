# Choosing continuing work

Run from the repository root with Python 3 on macOS or Linux. This is the offline allocation tool for #175 (M008), following #170 §§VI–VII. Its input is a shared journal of observations and claims. It does not contact GitHub, alter branches or set atom statuses.

## Inspect the commission

```sh
python3 tools/work.py inventory | python3 -m json.tool
python3 tools/work.py replay --sources ABR --limit 4 | python3 -m json.tool
```

The first command rebuilds the 4,133 original units. Add `--all` for their keys and locators. The second offers an author with access to A, B and R four initial inspections.

| Unit | First unanswered question |
| --- | --- |
| A.xVIII.1.24 | How do the object and morphism tests for faithful exactness compare? The exercise starts on PDF 522 in M055 and continues into M056 on 523. Follow the backlink from A.p523-526. |
| B.p047-050 | How can we supply the omitted argument about Hausdorff quotient presentations in theorem 2.13 on PDF 47? Account for the remaining occurrences too. |
| R.x1.6 | Does the answer labelled 7 on PDF 37 address the unique left identity question in 6? Preserve the discrepancy until the argument is checked. |
| G.actions.030 | What does the coset bijection contribute to orbit–stabiliser? Assess the consumer and the rest of the batch against live group work. |

Omit a source code to leave that edition visible as `missing-source`. No source access is assumed. The stable key is assignment/unit/demand/route. Each initial survey names its first demand or the scope to inspect. Split a large survey before undertaking a proof. Use repeated `--unit` flags for a focused list, or `--all` for every state. The first four examples take priority, then open keys sort lexically. Set `--limit` to the number of offers needed.

## Find the missing proof

After trying the [finite tower problem](../library/study/finite-towers.html),
follow the [coverage report](coverage/README.md) from Roman IV to an
unfinished splitting-field argument. From the repository root run

```sh
python3 tools/work.py coverage --edition F --summary | python3 -m json.tool
```

This report reads the catalogue and uses the same optional journal as
`replay`. It never records an event or changes an atom.

## Rehearse a handoff

The [simulation](../tests/fixtures/work/simulation.jsonl) is isolated test data. All decisions, names, claims and evidence in it are fictional. It uses real unit keys.

```sh
python3 tools/work.py replay tests/fixtures/work/simulation.jsonl --sources ABR \
  --unit A.xVIII.1.24 --unit B.p047-050 --unit R.x1.6 --unit G.actions.030 \
  | python3 -m json.tool
```

Ben wins the timestamp tie on the lower issue number. Ada takes the omitted proof. Cy's first attempt still loses after the handoff expires. Only after the explicit inactivity checks can Cy resume Ben's exercise, including his exact remaining question. The old group claim holds its whole batch. A simulated disposition of the independent ring argument leaves exactly `M037/R.x1.6/pairing/source` open in this selection. Repeat with `--sources AB` and it remains visible without being offered.

To try writing a **local simulation**, use a fresh journal and one event from the fixture. The second command should fail because it lacks access to A. The third records the claim. Repeating it is safe.

```sh
journal="$(mktemp)"
event="$(sed -n '2p' tests/fixtures/work/simulation.jsonl)"
python3 tools/work.py record "$journal" "$event" --sources B
python3 tools/work.py record "$journal" "$event" --sources AB --unit A.xVIII.1.24
python3 tools/work.py replay "$journal" --sources AB --unit A.xVIII.1.24
```

## Coordinate authors

Give all local writers the same absolute journal path on a filesystem supporting advisory locks and atomic rename. Keep it outside the repository. A named replay requires that file to exist. An unqualified replay is the initial state. `record` creates a new file if needed, serialises updates under an adjacent lock, validates the entire proposed history, then replaces the journal atomically. An invalid event or damaged history fails the command. Do not edit the file concurrently by hand.

Before claiming, refresh the native issues, open PRs, closed outcomes, existing claims and branches. Record overlapping work, held group assignments, stale assumptions and real dependencies as holds. The `opening_blockers` snapshot applies to opening demonstrations. A descendant needs its own assessment. Never infer that a closed issue supplied its result. Check mathematical identity, use the same intended IDs across origins and follow the project's signed issue and worktree conventions. This local replay cannot synchronise different journals or authenticate a steward's observations.

Each line is one JSON object with a unique string `id`, `type`, `actor` and integer `at` in UTC seconds. Use increasing timestamps for dependent transitions. Replaying the same event ID with different contents fails. The fixture provides copyable event shapes.

* A `hold` records `issue`, `reason` and `ids` containing exact work keys or proposed atom IDs. A `release` names the `hold` event ID and supplies checked `evidence`. A group batch reserves each ID it names. When a claim reveals that an inquiry overlaps a held or already claimed atom, the inquiry stays blocked while the shared ID remains reserved.
* A `claim` specifies `key`, `issue`, `role`, `branch`, `revision`, intended `ids` and the `overlap` check. The earliest live claim wins, then lower issue, then event ID. A recorded event can lose. Re-read `assigned`, `conflicts` and the exact unit before writing. A loser retains a record and selects from `next` with a fresh event ID. If a winning claim arrives after a checkpoint or split, inspect `displaced` for the losing claim and dependent records. Competing child claims keep their own records, separate from the winner’s active work. Reconcile cross-machine races against the authoritative issue history.
* A `checkpoint` names the current `key`, `claim` event ID, `revision`, `remaining` work and `expires` timestamp. A `recover` names that key, claim and latest expired `checkpoint`, records `checks` and requires both `claims_inactive` and `branch_inactive` to be true. The old claim and checkpoint remain available. No timed takeover occurs.
* The claimant may `split` a key with its `claim` and ordered `parts`. Give each part a stable `demand` slug, `route` slug and exact `task`. Group parts must partition the batch's `ids`. The original remains linked to every part. A `finish` applies only to its named key and claim and requires `evidence` describing the disposition. It records allocation progress. Formal checking, independent review, integration and owner acceptance remain separate.

## Reconcile a revision

The public inputs are a projection of the #170 work index, opening assignments, source fingerprints and physical heading locators. No PDF, checkout history or private path is needed. The four-page blocks restart at each interval in [editions.json](editions.json). [Starts](starts.csv) give provisional exercise keys and physical page and vertical coordinate in points. Smith's zero numbered starts leave informal work unassessed. [Extents](extents.csv) give inspected endings only. [Inquiries](inquiries.csv) retain the supplied order. [Groups](groups.csv) preserves all 17,557 IDs at ca3c72a996b6fadbabe880b0076e010af96aa146 for shallow clones. The tool sorts within cluster, batches by twelve and checks assignment counts and a digest over the published assignments, issue numbers, keys and kind-specific identifiers.

`inventory --catalogue OTHER/library/atoms` compares another checkout's filenames within the 19 original group and technique clusters. The default compares this checkout. Additions and missing IDs require manual successor reconciliation. No baseline IDs move.

`inventory --compare census.json` compares one complete candidate heading census. Supply `code` (the original edition to compare), the candidate's lowercase `sha256`, integer `pages` and `starts`, a list of objects such as `{"unit":"R.x1.6","page":37,"y":191.3}`. The delta separates changed fingerprint, page change, moved headings, additions and missing starts. Duplicate printed labels require distinct physical positions. A matching label on a new edition is only a comparison candidate. Keep the candidate separately and inspect the alignment before reusing a locator.

The original 611 passages, 1,846 provisional starts, 1,471 return batches and 205 inquiries are allocation units. Open, missing-source, blocked, claimed, split and finished counts include any named descendants. Use M011 for mathematical coverage and M012 for scheduling review and build recovery. This tool cannot judge whether an author listed every genuine mathematical residual or supplied adequate evidence.
