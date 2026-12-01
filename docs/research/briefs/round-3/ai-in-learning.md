You are an unattended follow-up session in the first research wave (round three, the second follow-up round; the wave allows at most three) of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/ai-in-learning-r3`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/ai-in-learning-r3` (or `git checkout research/ai-in-learning-r3` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/ai-in-learning.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/ai-in-learning-r3` only: `git push -u origin research/ai-in-learning-r3` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/ai-in-learning.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-2.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 1). The structured data behind it is in `docs/research/synthesis/round-2-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #21 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/21/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 1 of the second synthesis)

<followup target="H" ticket="21">
Field H (ai-in-learning): has any randomised trial compared unsupervised live language-model help with prepared help of the same content (worked solutions, a hint ladder, prepared feedback on the same items) on an outcome measured later without AI? Three parts. (1) Search 2025-2026 work for such trials, in mathematics first and at proof level if any exist. Match studies by author, year and venue: at least three different 2026 papers share the author-year 'Chen' or 'Cheng' (the proof-course trial in AI8, the crowdworker study 'Practice less, explain more', arXiv 2604.00142, and VerificationGap2026). (2) Code the control arm and the delay of the outcome for each of the 14 trials in Contractor and Reyes 2026, using only its Appendix B.7, which H has already read in part. Control-arm codes: no AI, class teaching, the same materials without help, one prepared message, or prepared help with the same content. Do not re-derive Dang and Do 2026 or LearnLM 2026; both are known only by account. (3) State as given the cells that AI2, AI5, AI8, #12 F15 and R F17 already fill. Rider, a separate leg that bears on the wording of P2 and H22, not on P3: search for studies that measured learners' undisclosed AI use in unsupervised work against what they declared, or assisted against unaided performance. Start from Bastani 2025, Nie 2025, Klawa 2026 and Brandenberger 2026, which H already cites. Report which cells of the table hold any distinct source, and how many.

Findings of other fields it relies on: R: F15; R: F17; R: R2.5 (P3 row); #12: F8 (proof-course trial: 308 enrolled, 155 randomised, 153 analysed); #12: F13; #12: F16; #13: F10 (Chen et al. 2026, arXiv 2604.00142, 92 adult crowdworkers); B: B20; A: section 6 P3 row (hints written at authoring untested); #13: F18 (panel keys made at authoring, untested for 'illuminates'); K: K9 (reliability, not cost, binds); I: I20 (Mills 2024)
Hypotheses it bears on: P3, P2, H22 (the rider bears on P2 and H22)
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- On the reports' current text, no distinct source sits in the cell P3 turns on: unsupervised live language-model help against prepared help of the same content, outcome measured later without AI, on proofs. One or two controlled sources come near, and neither is on proofs or measured after a delay. (a) Johnson 2026: 5,596 e-textbook readers; the authors work for the platform's maker; no detected difference; the outcome was a correct retry after feedback, not a later AI-free test. (b) Chen et al. 2026, arXiv 2604.00142: 92 adult crowdworkers, calculus, one session, practice time equated, read in part. Menu, model-fed and open-ended self-explanation with live model feedback showed no difference in post-test accuracy. The live arm gave better explanations on one transfer type (d = 0.44), with fewer problems practised. #13's text leaves unclear whether the 'model-fed' arm was itself live, so the session should check the arms before it counts this as a live-against-prepared comparison. Neither VanLehn 2007 nor Pardos and Bhandari 2024 is counted. VanLehn 2007 (physics undergraduates, read in part from a preprint) compares human tutors and dialogue programs that are not language models with prepared text: no difference within the learners' level, with power of .90 only for a one-SD difference in Experiment 1. Pardos and Bhandari 2024 compares authors of hints, not live help with prepared help.
- Working hypothesis: in the 14-trial pool, the positive effects come from controls that had no AI, had class teaching, or had the same materials without help. Coding B.7 is expected to leave no comparison with matched prepared help. Contractor's pool is 0.19 SD over 14 trials, two of them in school mathematics and none on proofs. Already coded in AI2 and F17: the medical and dental trials' controls had the same videos alone or a literature search; Kestin 2025 (194 undergraduates) was compared with class teaching; Fischer 2025, Lehmann 2025, Bassner 2026, Steindl 2025 and Contractor's own proctored trial were compared with no AI. Dang's 0.21 SD comes from Dang and Do 2026, known second hand.
- Where live help beat prepared help, a person supervised it. In Eedi 2025 (165 UK pupils aged 13 to 15), tutors edited 25.6% of the model's messages, some for content, and the prepared arm was thin: one message per wrong option.
- At proof level the only trial stays Chen 2026's proof course (#12 F8: 308 enrolled, 155 randomised, 153 analysed, 75 against 78; AI8 gives 145 completed, which the session should reconcile). It gave access to a bundle that was not randomised part by part: a proof-review tool given the instructor's solution, and a Socratic chatbot. The control could use other outside resources and is not shown to be AI-free. Homework rose; the unaided examination did not. The trial is not in the live-against-matched-prepared cell. A proof-level comparison of live with prepared help is expected not to be found.
- Rider: assisted performance overstated unaided performance (Bastani 2025, high-school pupils, controlled field trial), and an offer of AI lowered diagnostic participation (Nie 2025, adults in a coding MOOC). No study is expected to have measured undisclosed against declared AI use in unsupervised mathematics work.
- Nothing studied the fixed audience. The nearest is one self-taught adult crediting daily talk with language models (Mills 2024, testimony, n = 1).
Inclusion test: How it is practised, how understanding is measured, and how the library is made and trusted. The main leg asks whether help is written once at authoring or generated live in each sitting (P3), and so what the library must contain. The rider asks whether a profile drawn from ordinary work can treat that work as unaided (P2, H22).
Why now: P3 is 'unsettled' (low). This search can change its verdict word by one route only: a trial found comparing unsupervised live help with matched prepared help that favours live help would move P3 to 'against in part'. A null leaves P3 'unsettled' behind the owner ruling that comes first in its settle_by. The null would then be on record as searched, not assumed, and the final synthesis could word P3 from F17 and AI5. Either outcome settles the H-against-R conflict, which F17 says lies in the comparison arm, not the data. Field H has not been revised since round one, so the session also carries the corrections other fields owe it. The rider can sharpen how P2 and H22 treat 'assisted' evidence ahead of the owner's ruling. Kumar 2023/2025 stays abstract only; the session does not wait for the owner's fetch.
Housekeeping to bundle into the same revision (from the merge check): Corrections owed to field H:
- AI19: 'erred towards harshness' should say the directions were described, not counted, and that Mao 2026 points to leniency (#12 F13).
- AI21: Pathak 2026's figures are mean absolute differences on physics examinations, not error rates (#12 F16).
- AI27: in Flores-Cruz 2026, slower reading raised hits through a more liberal bias, not better discrimination (K R2.2).
- Section 3 and AI5: 'only prepared help' is narrower than H's own evidence, in which supervised live help won (R F17).
- AI23 shows strictness, not false passes (E27).
- AI26: confidence that readers over-read verification labels is now low (K17; Ayers 2021 points the other way).
- Lu2024 and FormalAlign2024 are one paper.
- Keep Kumar 2025 flagged as abstract only, and do not reopen it.
- Chen 2026 (the AI8 proof course), Chen et al. 2026 (#13 crowdworkers) and Cheng 2026 (VerificationGap) are three different papers.
- Reconcile AI8's '145 completed' with #12 F8's '155 randomised, 153 analysed', and AI8's control wording ('other outside resources'), which is not shown AI-free.
</followup>

## What the revision must do

1. **Answer the question** in a new section of the report headed `## Follow-up (round three): <short title>`, placed before the objections section. Give findings in the report's own style: labels after each finding giving kind of evidence, who was studied, hypotheses, and sources; name the other fields' findings you use by their ids (for example "G: G2"). Say plainly where the evidence goes against a hypothesis or against another field's finding.
2. **Correct the body** where the answer changes an earlier finding, its confidence, or the case-study table; mark each such change in place with "(revised in round three)".
3. **Update the summary for the owner** so it reflects the answer, keeping it to at most one page.
4. **Do the bundled housekeeping** listed above, where it holds.
5. **Sources**: every new claim tied to a source, each source labelled honestly with how it was read (read in full, read in part, abstract only, search snippet only, or known only from another source's account). Add new sources to the report's source list. A source that matters and could not be read is flagged for the owner to fetch.
6. **Objections and answers**: the new section and every body change are attacked (below); add the objections and answers to the report's objections section under a round-three heading.
7. **How the report was made**: add a round-three paragraph with the agents run, what was refused or failed, and the cost record.

## How to work

- **Use several agents, with verification.** Multi-agent workflow mode should be on (it is set in `.claude/settings.json`). If the Workflow tool is not available, use ordinary subagents. A sensible shape: plan; read the other fields' findings and their sources; search where the question needs new sources; draft; attack; correct.
- **The attack is required.** After the draft is pushed, separate agents that did not write it try to show each new or changed finding wrong, overstated or unsupported. Give them the report and the sources, not your conclusions. Answer every objection, and check that corrections you mark as made actually appear in the body.
- **Judge "covered" by the question's own test.** Stricter bars of your own produce uniform verdicts that a later pass has to undo.
- **Reading the web.** WebFetch returns a model's account of a page, not the page. Raw text is seen only when a PDF or page is downloaded (for example with `curl -L -o`) and its text extracted. Label each source by how it was actually read, and never upgrade a label. Downloads go in a scratch directory, never in the repository.
- **Search budget.** Searches draw on a budget shared with up to three other sessions. Run at most three search-heavy agents at once. If a search is refused, record it and do not fall back silently on memory; anything stated from memory is labelled as such and graded as our own inference.
- **Size.** This is a revision, not a new report. Keep the whole session to roughly 12 to 15 agent runs, including the attack. The usage allowance is shared and is running low this week: if it runs out, stop cleanly (see "Finishing").
- **Model.** This session runs on Opus 5.5 (claude-opus-5-5), the model the owner chose for all research sessions. Leave workflow agents on the session's model unless a stage is purely mechanical. Record every model that did work, and any fallback.
- **Model and usage limits.** If a limit stops an agent or workflow, resume it with its run id once the limit allows, or rerun only the failed agents. Do not start over.
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field H report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/ai-in-learning.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field H report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field H report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
