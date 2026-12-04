You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/teacher-and-peers-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/teacher-and-peers-r2` (or `git checkout research/teacher-and-peers-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/teacher-and-peers.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/teacher-and-peers-r2` only: `git push -u origin research/teacher-and-peers-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/teacher-and-peers.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 3). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #33 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/33/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 3 of the first synthesis)

<followup target="R" ticket="33">
Revise the list of jobs a teacher or partner does, as ticket #33 asks, from the reports of A, B, C, G, H, I and J. For each job, say whether the library and checker already do it, which stand-in has evidence (of what kind, with whom and over how long), and which jobs have no tested stand-in. For each job with no stand-in, say whether filling it would need a person, a live model (in conflict with proposal P3) or nothing yet known. Distinguish 'no study found' from 'shown not to work'. Rider: weigh the evidence for solitude as fully as the evidence for company. Include the tested social stand-ins that failed or helped briefly, the split by motivation, and a search of mathematicians' memoirs and accounts of learning alone. Section 9 names that search as the largest gap on the solitude side.

Findings of other fields it relies on: A: section 4.8; A: A8; A: A12; B: B3; B: B5; B: B16; C: C8; C: C19; C: C20; C: C21; G: G16; G: G18; H: AI5; H: AI8; H: AI10; I: I13; I: I14; J: J11; N: N8; N: N9
Hypotheses it bears on: H19, H20, H22, H24, proposals P2 and P3.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- No study was found of a stand-in for the follow-up question that depends on the learner's last answer. The searches in A 4.8, B16, G16 and J11 found nothing, and B16's point is an inference from one study with four graders (Moore 2016). C19 and C21 place the substance of the Moscow sheets in this question (testimony). That a profile drawn from written work alone claims too much is our inference.
- Generic self-explanation training is the strongest stand-in for making the learner say the argument, but it rests on one group's studies. Hodds 2014 (d = 0.95 in the lab, about 0.4 in lectures; undergraduates) is cited by A, B, O, P, R and the case study and is counted once. R carries it as 'one group, replication unknown', and cites B's rider only if that has already reported.
- AI has been shown to take over only the help that can be prepared from stored solutions (H section 3). The one comparison of prepared and live help (Eedi 2025) had a person approving the AI's messages. So pacing, encouragement and a listener who asks back remain unshown.
- C reports jobs with no stand-in found: setting rigour and enforcing debts, regulating load and morale, keeping excitement alive, and acting as an unfamiliar examiner. I14 finds a person present in every tradition read, but whether the person causes persistence is untested beyond weeks.
- Rider, solitude. Some strong mathematicians learned largely alone, at a cost (C8, testimony). The tested stand-ins for company are weak. Matching strangers failed at the meeting step: 27 of 473 pairs met, and the self-selected pairs who met gained about 10% the next week (Zhang, Allon and Van Mieghem 2017, cited by R and I14 and counted once). Accountability partners went with less study (abstract only). Where results were split by motivation, study trios helped the less motivated and cost the more motivated time (Zhou 2023, one randomised study, plus practitioners' testimony; R F12). For a committed audience, this weakens the case for building company in early (low confidence). Nothing studied the fixed audience.
Inclusion test: how it is practised; how understanding is measured
Why now: H24 and proposal P3 are 'unsettled'. H19 is 'against in part', and H20 and H22 are 'against in part' on clauses that turn on what a person does. The three decisions in ticket #33 wait on this list: a listener for H20, written work alone for H22 and proposal P2, and a human role for H24. R's base read only the scouting report and the case study, so this is a real revision.
Housekeeping to bundle into the same revision (from the merge check): Reword 'nothing has been tested over years' (lines 18, 69, 154 and 264) to match line 281. Give keys to the claims at lines 78, 106 and 160. Flag Ma 2018, add a row for Charness 2005 and check Golde 2005's population. Paraphrase the A3-13 quotation, which comes from a paper that asks not to be quoted. Use Alcock 2016 (read in full), and weigh Mullen 1991 among the costs of groups. In the summary, replace 'decision 1' and 'decision 3' with H20 and H24. Mark the P2 row as bearing through B16 by inference only.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Teacher and peers report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/teacher-and-peers.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Teacher and peers report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Teacher and peers report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
