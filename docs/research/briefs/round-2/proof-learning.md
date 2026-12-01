You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/proof-learning-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/proof-learning-r2` (or `git checkout research/proof-learning-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/proof-learning.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/proof-learning-r2` only: `git push -u origin research/proof-learning-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/proof-learning.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 5). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #15 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/15/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 5 of the first synthesis)

<followup target="B" ticket="15">
What is known about how knowledge of proofs and proof techniques is kept or lost over months and years? Which form of review protects it: repeating the same item, a new variant, rebuilding the proof from its idea, or later use in other proofs? Search the proof-education literature for delayed post-tests, and report the searches run if none is found. Rider: has the generic self-explanation training for reading proofs (B3) been repeated by a group other than its authors? First try to obtain the three candidates known by title: a 2016 Helsinki study, chapter 9 of a 2025 Springer volume, and Samkoff and Weber 2015. Then search by citation for any other study of self-explanation training on proofs that the Loughborough group did not run. If neither works, keep the flag.

Findings of other fields it relies on: A: A1; A: A2; A: A4; A: A17; P: P4; G: G8; G: G10; F: LS2; C: C4; #13: F14; I: I12; R: F2
Hypotheses it bears on: H23; the rider bears on H5's default and on R's strongest stand-in.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- No controlled study of proof skill runs past about three weeks (B17), and A found nothing on memory for proofs (A17). A targeted search that again finds no delayed post-tests would confirm that no forgetting curve exists for proof knowledge. H23's first job would then have to be defined and measured by Archē itself, for example as failure on a delayed, uncued variant. The search leaves forgetting unmeasured; it cannot show un-learning to be undefined.
- The only proof-adjacent evidence on loss in B is testimony from programme designers that knowledge is lost after an examination closes it (Bosch 2021, one source, B15). It is not a decay rate.
- The form of review is open. A2's finding that identical and isomorphic re-testing were no better than restudy comes from one experiment in VanGog and Kester 2015, on pre-service teachers learning number theory, not proofs. Preferring variants rests on the reports' inference (#13 F14).
- Protection by later use is weak for proofs, because proof work often does not practise its prerequisites (LS2; G10, makers' associations only). Rebuilding from the idea rests on one hedged witness, and another contradicts it (C4).
- Rider: B3 rests on one group (Hodds 2014; d = 0.95 in the lab and about 0.4 in lectures; undergraduates; cited by A, B, O, P, R and the case study and counted once). Finding P7 of field P adds that generic reading training worked. Nothing studied the fixed audience.
Inclusion test: how it is practised; how understanding is measured
Why now: H23 is 'sharpened' at low confidence, and its settle_by names this research. Finding P4 of field P and G8 say that no forgetting model covers proofs. H5's default and R's strongest stand-in rest on the one group the rider checks. H23's settle_by named field A, but A already carries Q, and A itself asked B for proof-retention studies.
Housekeeping to bundle into the same revision (from the merge check): Give summary items 1, 2 and 9 a meaning for Archē, and add B6, B9, B12, B14 and B16 to the summary. For B4's 'about 0.18', name the source (the metacomprehension meta-analysis, Yang et al. 2023, read in full by G) instead of the scouting report. Add 'named from memory' rows for Rohrer on interleaving, Chi, Feltovich and Glaser 1981, and Cheng et al. 1986. Source 'rapid flitting' and the Q56 row. Change the Q127 row from 'does not bear' to 'not searched'. Add the missing kind and population tags. Give B16's Moore-method description a source key. Name B15's testimony in the H23 row of section 5.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field B report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/proof-learning.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field B report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field B report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
