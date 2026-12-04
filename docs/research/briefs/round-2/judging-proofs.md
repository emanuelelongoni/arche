You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/judging-proofs-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/judging-proofs-r2` (or `git checkout research/judging-proofs-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/judging-proofs.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/judging-proofs-r2` only: `git push -u origin research/judging-proofs-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/judging-proofs.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 2). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #12 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/12/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 2 of the first synthesis)

<followup target="#12" ticket="12">
For each route in judging-proofs section 4, collect the measured false-pass and false-fail figures that exist and say on what kind of proof and population each was measured. The routes are: A, no judge of free prose, including the learner comparing an attempt with prepared criteria; B, formal or controlled-language entry; C, a model as error-finder; D, prose translated into Lean; and E, a measured judge. The sources include QEDBench (Gonzalez et al. 2026), the Open Proof Corpus, Hard2Verify, Mahinpei's 30 scripts and the LeanSide classroom trial (F11). Search for reported base rates of flawed submissions among undergraduates' proofs in proof courses. Write the formula that links a judge's two rates and a base rate to the chance that a profile entry is false, with worked cases, and leave the acceptable risk to the owner. Say what the profile and the learner should see when a route falls short of a bar the owner sets: a flag, an 'unjudged' state or an attempt record. Say what recourse a contested rejection needs. Rider, revising F9: search the literature on coding solution and proof strategies (coding schemes in mathematics education; contest-solution classifiers) for measured agreement on technique labels. Say whether it changes H20's clause on recognising techniques in learners' proofs, or whether recognition stays unmeasured on proofs. Do not set the threshold. That choice belongs to the owner, like the standard of rigour in H20's settle_by.

Findings of other fields it relies on: G: G1; G: G2; G: G3; G: G12; G: G13; A: A3; A: A5; #13: F1; #13: F11; #13: F12; H: AI19; H: AI20; H: AI21; I: I5; R: F4; B: B4; B: B5; K: K5; K: K11
Hypotheses it bears on: H20, H22, proposal P3; the rider bears on H3 and H20's technique clause.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- Only Routes B and D have measured rates on learners' proofs, and Route D's come from one course. LeanSide had 137 submissions from 23 people in supervised sessions, so the submissions are not independent. It passed no submission with a wrong step and 2 of 24 incomplete ones, and it failed 27% of correct ones. No stand-alone model judge has a measured false-pass rate on learners' proofs (F1). On flawed university proofs, frontier judges passed 38 to 46% (QEDBench = Gonzalez et al. 2026, cited under several keys and counted once; observation, model-written proofs).
- The base rate of flawed submissions has not been measured for learners. Measured base rates exist only for model-written proofs on curated problems: QEDBench about 32% pooled, the Open Proof Corpus chosen to be about 50%, and Hard2Verify about 79%. The arithmetic in Route E and K5 is our own inference: at an assumed 5%, about 2% of passed proofs are flawed; at a third, about 1 in 6. Even with a reliable judge, one judged proof is one item. G2 finds that variance across tasks and occasions dominates, so a judged proof supports only a dated record of one task.
- The learner-as-judge route over-credits. G13 rests on one research group with two papers, on university students outside mathematics (Froese and Roelle 2022, N = 131; Froese 2024, N = 139 and 170). B4 is one conference paper. This route can record an attempt but cannot move 'produced'.
- Errors cost the learner in both directions. Li 2023 (read in part from the full text; quasi-experimental; paid volunteers from an introductory programming course for non-majors answering short code-explanation questions; not proofs) found that false passes harmed learning, largely because students did not notice them. Wrong rejections also harmed learning for students working alone and often led them to conclude that their correct answers were wrong. So recourse is needed for contested rejections, not only a guard against false passes. I5 (Kluger and DeNisi 1996) supports only a separate point: feedback of any kind is not shown to improve performance on complex tasks.
- Technique recognition: agreement on proof steps so far is 0.24 to 0.52, and none has been measured on proof techniques. StrategyDiversity reached a kappa of about 0.8 on contest answers. A strategy-coding search may find reliabilities for solution strategies, but probably none for proofs. None of these sources studied the fixed audience.
Inclusion test: how understanding is measured
Why now: H22 is 'against in part' for stated confidence on prose proofs judged by a machine or by the learner, and its settle_by names #12 for judges' error rates and base rates. H20 is 'against in part' on free prose, and its settle_by names the research on recognising techniques. Proposal P3 is 'unsettled' until the owner rules on H20 against P3, and that ruling needs the measured figures and the formula. Route E already sets out the interval arithmetic. What is new here is the collected figures for each route, the base-rate search, the formula for profile entries and the technique-agreement search.
Housekeeping to bundle into the same revision (from the merge check): Trim the summary, which is at the one-page limit. Do not add a fetch flag for Li 2023: section 8.2 records it as read in part from the full text, with no fetch needed. Keep the fetch flag on Lawrence 2023.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Judging written proofs report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/judging-proofs.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Judging written proofs report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Judging written proofs report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
