You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/engineering-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/engineering-r2` (or `git checkout research/engineering-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/engineering.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/engineering-r2` only: `git push -u origin research/engineering-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/engineering.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 1). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #24 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/24/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 1 of the first synthesis)

<followup target="K" ticket="24">
Reconcile the provisional ruling in engineering.md section 3 (what each content state may claim) with the reports merged after K's base: philosophy-of-practice (D), ai-in-learning (H) and judging-proofs (#12), and with formal-knowledge (E) and formal-to-informal (M) where they bear on it. For each state, say what it may claim, what it must say it did not check, and on what evidence. Say whether machine checks come before human review. Say whether the standard of the check that admits a proof may depend on its recorded provenance (H8). Mark each clause as evidence or as K's own inference. Say in advance that the provenance clause will come back as K's inference: reading yields only one curated library's written policy (pi-Base, K14, testimony) and D16's 'an AI author has no track record', which is D's own inference in its 'Means' line. That clause therefore needs the owner ruling named in H8's settle_by. Add one clause: for each state, list the human or measured checks it requires, so that the synthesis can set them against the review budget (Q100). Do not estimate the budget.

Findings of other fields it relies on: D: D5; D: D16; D: D17; D: D18; H: AI17; H: AI24; H: AI25; H: AI26; H: AI27; #12: F6; #12: F10; #12: F11; E: E4; E: E18; E: E19; M: M2; M: M3; F: LS8; J: J10; B: B8
Hypotheses it bears on: H8, H10, proposal P4; the list of checks per state is set against the review budget (Q100).
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- 'Reviewed by a human' must name the reader, the background assumed, the written standard and how far the reading went. D16 rests on three independent observational sources on research mathematicians: Greiffenhagen 2024 (interviews with editors), Geist 2010 (13 editors) and Mejía-Ramos and Weber 2014 (self-report survey). Löwe 2022 adds a model (testimony). On contested proofs there is one judgement-task study, Inglis 2013, cited by B, #12, D, K and scouting, counted once and read in part only by B. Its counterweight, Weber and Czocher 2019, is known second-hand. None of these studied the fixed audience.
- Whether a machine-written unit needs wider review than a human-written one cannot be settled by reading. The only support is D16's inference and pi-Base's written policy (K14). Provenance is recorded either way.
- Readers over-read state words, and explaining a label helps. Four sources bear on labels. Carreira 2025 is a formative usability study in which 3 of 10 password-manager users took a 'verified' icon to cover the whole product (read in part). Pennycook 2020 is read as an abstract only. Altay 2024 and Wingen 2022 are online controlled experiments with lay adults. In Wingen 2022 (read in part), the credibility gap was d = 0.14 to 0.18 with minimal information and 0.25 to 0.70 with an explanation of what 'peer-reviewed' means, measured in separate studies. So each state should list what it did not check. M's rating study (Ayers 2021: 11 Cambridge students and post-docs rating a proof in Lean syntax) is confounded by unfamiliar syntax and ceiling effects. It shows only that one study did not find over-trust; it does not reverse the direction. None of these sources is on mathematics learners or the fixed audience.
- Fidelity review errs, but its rate has been measured only on benchmarks. D5's case, where the audit flagged a true generalisation, is our own check of one statement [I]: it shows that review can err and gives no rate. The measured figures come from about four observational benchmark sources in E19: model judges at 77 to 86% accuracy on 859 items labelled by doctoral candidates; medallist checkers rejecting about 28% of model-passed statements; and BEq at 98 to 100% precision with 31 to 48% recall. They are preprints on competition and textbook statements, with no learners. So 'formal statement matches this sentence' must carry its check's measured error or say that the error is unmeasured.
Inclusion test: how the library is made and trusted
Why now: Proposal P4 is 'against in part' (medium), H10 'against in part' (medium) and H8 'against in part' (medium), with the check standard left open. K's ruling (engineering.md lines 312 to 329) says it is provisional until D, H and #12 report. All three have merged, so this is real revision, not housekeeping. All inputs are merged reports, so the session can run unattended.
Housekeeping to bundle into the same revision (from the merge check): Give summary items 3, 5, 6, 12 and 13 a 'means for Archē' clause. Add H6 and H20 (from K3) to the 'against' line and H19 to item 11. Revisit the Q158 and Q148 rows. Flag Richardson 1968 (from memory), Berzak 2016 and Koyama 2020 (abstract only), and Erol 2025. For Inglis 2013, carry B's reading (in part), not K's snippet. Source or drop the Q126 range '2.5–16%', the word-to-token conversion, and 'pinning and bisecting is established practice'. Note that Anthony 2005 also studied graduate students, and that K2 drew no objection.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field K report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/engineering.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field K report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field K report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
