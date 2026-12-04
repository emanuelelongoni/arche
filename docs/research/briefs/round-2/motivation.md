You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/motivation-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/motivation-r2` (or `git checkout research/motivation-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/motivation.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/motivation-r2` only: `git push -u origin research/motivation-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/motivation.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 7). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #22 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/22/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 7 of the first synthesis)

<followup target="I" ticket="22">
Adults who study alone or part-time mostly stop (LS3, LS11). What kept the minority who persisted, in Open University, open-online-course and personalised-system-of-instruction (PSI) data, and in any study of adults learning proof-based mathematics on their own? Run searches that no report has run: proof study in distance and open education, including part-time pure mathematics at the Open University (M208); self-taught adults in advanced mathematics; and accounts of people who persisted for years without grades. List each search and its result. A result of 'none found, searches listed' is valid and should be reported as such. Keep separate what selection explains (who enrols) from what the platform could sustain.

Findings of other fields it relies on: F: LS3; F: LS11; N: N9; R: F12; R: F13; B: B17; C: C8; A: A4
Hypotheses it bears on: H13, H19, H24, and the claim that nothing studied the fixed audience.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- Persistence data will be observational and about other populations: distance students, online-course learners and PSI cohorts. None of it will show what causes persistence.
- Many of the few who persisted had a person in their study, such as a tutor, a study partner or a correspondent (I14, N9). Whether that person caused persistence is untested beyond weeks.
- B17 already ran a dozen searches for self-directed adults learning proof-based mathematics and found none, including 'Open University pure mathematics distance learning students proof'. The new searches may also find none. The Open University's own retention reports were blocked (owner_to_fetch). If they still find none, the fixed-audience null is exhaustive for these routes and not only for the ones run so far.
- Whether the audience's persistence is given by selection or must be sustained by Archē cannot be settled by reading. It needs a followed cohort.
Inclusion test: how it is practised
Why now: H13 and H24 are 'unsettled', and H13's verdict sends the persistence data to field I. H19 is 'against in part'. Two follow-ups addressed to I, from learning-systems and teacher-and-peers, are otherwise unaccounted. Scouting and teacher-and-peers record distance education and self-taught adults as not searched. Without this follow-up, the statement that 'nothing studied the fixed audience' would overstate the null.
Housekeeping to bundle into the same revision (from the merge check): None is recorded for I. Use Zhang, Allon and Van Mieghem 2017 at its read status. It is cited by I14 and R and counted once.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field I report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/motivation.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field I report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field I report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
