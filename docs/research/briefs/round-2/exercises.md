You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/exercises-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/exercises-r2` (or `git checkout research/exercises-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/exercises.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/exercises-r2` only: `git push -u origin research/exercises-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/exercises.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 9). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #13 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/13/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 9 of the first synthesis)

<followup target="#13" ticket="13">
What item forms could give evidence that a learner sees what a piece of mathematics illuminates, sees a connection unprompted, and chooses a technique unprompted, at the level of proofs? Which of them can be marked by rule, and which need a judge? Start from the case study's attempts (F6), from D's account of illumination as a relation distinct from explanation, and from the facets in the one named model of proof comprehension (B6). State at the outset that, without the owner's ruling on what 'illuminates' means (H1's settle_by), the answer can only be candidate forms. Tag each form as rule-markable or judge-needed and give its evidence. Validity is left to a prototype. If #12's rider on technique agreement has reported, use it for the technique-choice item.

Findings of other fields it relies on: D: D7; D: D8; D: D11; D: D12; A: A12; O: O2; O: O8; O: O9; G: G15; G: G17; C: C2; J: J4; B: B6; #12: F9
Hypotheses it bears on: H1, H2, H3.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- The one tested item form is an item that does not name the connection, scored before and after a hint (A12). It is one strand of controlled studies outside proofs. Adapted to proofs, it could test unprompted connection, with a judge needed only for the free answer.
- That 'illuminates' splits into checkable parts and a judged remainder is the synthesis's inference. The candidate parts are which step of a later proof a result does (D12) and the near neighbours mathematicians generate by asking standard questions (C2, testimony). D12 itself says that illumination may be symmetric and that nothing makes it checkable on its own (testimony and philosophical argument). The case study found no item of any kind for it (F6).
- B6's facets, 'transfer of its method' and 'illustration with examples', are the nearest existing templates. Their evidence is testimony from 9 mathematicians plus one observational study of 64 students, in which the local and holistic facets did not separate. The validated tests (Mejía-Ramos 2017) are withheld.
- Unprompted choice of technique can be measured only if the item does not name the technique before the attempt (J4). Even then, an attempt shows the choice, not the grasp, and direct link measures reach only association (G15). Marking the choice needs technique recognition, which has not been measured on proofs (#12 F9). Nothing studied the fixed audience.
Inclusion test: how understanding is measured; how it is practised
Why now: H1's sharpened wording says 'illuminates' has no tested measure, and its settle_by asks for an operational meaning and a test of whether rule-checked items reach the three legs. H2 is 'unsettled'. H3 is 'against in part' on naming techniques before the attempt. This does not duplicate rank 2: rank 2 concerns judging whole proofs, and this concerns items for single facets.
Housekeeping to bundle into the same revision (from the merge check): Add case-study rows for Q117, Q159, Q27, Q52 and Q88, and reconsider Q72 and Q73. Reconcile Ericson 2018's read label. Mark the Edwards and Ward 2004 and Schoenfeld 1979 quotations as not located verbatim. Add populations for Frisbie 1971, Sinha and Kapur 2021, Evans and Dietrich 2022, and PD2004. Update synthesis-20, synthesis-21 and findings-1-06, and the line 'often in less time'. Soften the figure of '100 learners per item', which is the author's testimony. Add H numbers to summary items 3, 5 and 10.
</followup>

## What the revision must do

1. **Answer the question** in a new section of the report headed `## Follow-up (round two): <short title>`, placed before the objections section. Give findings in the report's own style: labels after each finding giving kind of evidence, who was studied, hypotheses, and sources; name the other fields' findings you use by their ids (for example "G: G2"). Say plainly where the evidence goes against a hypothesis or against another field's finding.
2. **Correct the body** where the answer changes an earlier finding, its confidence, or the case-study table; mark each such change in place with "(revised in round two)".
3. **Update the summary for the owner** so it reflects the answer, keeping it to at most one page.
4. **Do the bundled housekeeping** listed above, where it holds.
5. **Sources**: every new claim tied to a source, each source labelled honestly with how it was read (read in full, read in part, abstract only, search snippet only, or known only from another source's account). Add new sources to the report's source list. A source that matters and could not be read is flagged for the owner to fetch.
6. **Objections and answers**: the new section and every body change are attacked (below); add the objections and answers to the report's objections section under a round-two heading.
7. **How the report was made**: add a round-two paragraph with the agents run, what was refused or failed, and the cost record.

## How to work

- **Use several agents, with verification.** Multi-agent workflow mode should be on (it is set in `.claude/settings.json`). If the Workflow tool is not available, use ordinary subagents. A sensible shape: plan; read the other fields' findings and their sources; search where the question needs new sources; draft; attack; correct.
- **The attack is required.** After the draft is pushed, separate agents that did not write it try to show each new or changed finding wrong, overstated or unsupported. Give them the report and the sources, not your conclusions. Answer every objection, and check that corrections you mark as made actually appear in the body.
- **Judge "covered" by the question's own test.** Stricter bars of your own produce uniform verdicts that a later pass has to undo.
- **Reading the web.** WebFetch returns a model's account of a page, not the page. Raw text is seen only when a PDF or page is downloaded (for example with `curl -L -o`) and its text extracted. Label each source by how it was actually read, and never upgrade a label. Downloads go in a scratch directory, never in the repository.
- **Search budget.** Searches draw on a budget shared with up to three other sessions. Run at most three search-heavy agents at once. If a search is refused, record it and do not fall back silently on memory; anything stated from memory is labelled as such and graded as our own inference.
- **Size.** This is a revision, not a new report. Keep the whole session to roughly 12 to 15 agent runs, including the attack. The usage allowance is shared and is running low this week: if it runs out, stop cleanly (see "Finishing").
- **Model.** This session runs on Opus 5.5 (claude-opus-5-5), the model the owner chose for all research sessions. Leave workflow agents on the session's model unless a stage is purely mechanical. Record every model that did work, and any fallback.
- **Model and usage limits.** If a limit stops an agent or workflow, resume it with its run id once the limit allows, or rerun only the failed agents. Do not start over.
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Exercises report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/exercises.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Exercises report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Exercises report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
