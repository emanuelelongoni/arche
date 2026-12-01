# Scripts used by the orchestrating session

These are the scripts the orchestrating session of the first research wave used to brief, check, merge and synthesise reports. They are kept here so that a later session can resume the wave if the first one's container is gone. Paths inside them that point at `/tmp/claude-0/...` or `/root/.claude/...` belong to the first session's scratch space; a resuming session must change them to its own scratch directory and its own workflow-journal directory.

| File | What it does |
|---|---|
| `brief-template.md`, `gen_briefs.py` | The round-one brief template and the script that filled it from each ticket (`docs/research/briefs/round-1/`). |
| `followup-template.md`, `gen_followups.py` | The round-two brief template and the script that filled it from `round-1-data/resolved.json`; it also wrote each follow-up's ticket comment (`docs/research/briefs/round-2/`). |
| `merge-check-report.js` | Workflow: two agents check a finished round-one report against its ticket and the four report criteria. Args `{slug, file, branch, ticket}`. |
| `merge-check-revision.js` | Workflow: two agents check a round-two revision against its follow-up question; they also list verdicts the revision would change. Args `{slug, file, branch, rank}`. |
| `mc.py` | Prints a merge check's verdicts and notes from its workflow journal. |
| `merge.py` | Merges a round-one report, adds its index row, closes its ticket with a comment. |
| `merge_rev.py` | Merges a round-two revision, appends to its index row, saves the check to `round-2-data/checks/`, closes its ticket with a comment. |
| `synthesis-digests.js`, `savedig.py` | Workflow: one structured digest per report (36 hypothesis rows each); the script saves them to `round-1-data/digests/`. |
| `matrix.py`, `slice.py` | Build the bearing matrix and the per-hypothesis slices and pooled lists from the digests. |
| `synth-main.js` | Workflow: verdicts per hypothesis group (draft, skeptic, revise), the crossing of fields O and P, follow-up selection, a follow-up skeptic, a separate critic and a resolver. |
| `synthesis-writer.js` | Workflow: a writer drafts the synthesis file, two checkers check it, a corrector applies the checks. |
