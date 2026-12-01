You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/formal-knowledge-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/formal-knowledge-r2` (or `git checkout research/formal-knowledge-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/formal-knowledge.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/formal-knowledge-r2` only: `git push -u origin research/formal-knowledge-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/formal-knowledge.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 4). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #18 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/18/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 4 of the first synthesis)

<followup target="E" ticket="18">
Treat libraries whose checked text is itself readable prose as a library format, not a learner tool (E's own follow-up 5). The systems are Naproche/ForTheL, Lurch, Verbose Lean, Diproche and Waterproof. What has been formalised in each beyond the introduction to proof? At what authoring cost? What exactly does a pass certify about the prose a reader sees? Rider, from judging-proofs: run a sampling check of how far Mathlib's coverage allows prepared exercises at Archē's level in topology, analysis and algebra. Try to state a small sample of exercises per area at the pinned Mathlib commit, and record which ones fail and why. Learner entry is out of scope here; it belongs to K11 and #12 Route B.

Findings of other fields it relies on: K: K11; K: K1; #12: F10; #12: F11; M: M2; M: M3; M: M10; H: AI23; H: AI24; #13: F9; J: J12; F: LS6
Hypotheses it bears on: H10, H20, proposals P4 and P8.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- If the checked text is the text the reader reads, the fidelity gap of Q99 narrows to the language's semantics but does not vanish. Under a green check, students still missed misreadings (M3), and a rule-checker flags some attempts a human would accept (AI23).
- Beyond the introduction to proof, the evidence will probably be demonstrations and authors' testimony, not measured authoring costs. The learner evidence now in hand is all at the introductory level and observational: Carl 2022 (Diproche, 127 respondents) and Otte 2026 (Waterproof, 34 consenting), plus one teacher-developer's testimony (Massot 2024).
- Mathlib's coverage at Archē's level is unmeasured. A sample is likely to show that many exercises need definitions or lemmas that are missing or stated differently. Those failures would bound H10's 'checked against Lean where possible', Route B of H20 and P8, and their extent is unknown. Nothing here concerns the fixed audience.
Inclusion test: how the library is made and trusted
Why now: H10 and proposal P4 are 'against in part' (medium) on the gap between prose and formal statement. H20 is 'against in part' because free prose cannot be checked today. Proposal P8 is 'sharpened' (medium) and depends on what can be stated in Lean. A prose-readable checked format, and a measured coverage at Archē's level, bear on all four without live AI. E's own follow-up 5 and M's question to E name these systems as unread.
Housekeeping to bundle into the same revision (from the merge check): Complete section 5's findings column: H11 row (E7, E11, E12, E15, E17), P9 (E8, E9) and H10 (E2, E4, E7, E14, E16, E19). Put 'against' for proposal P4 in summary item 1 and hypotheses in item 8. Reconsider Q24 as 'in part' (E6). Name Hipster in E11. Fix the 'used in' cells and the malformed URLs. Add rows for Quaresma and Graziani 2026 and for Fuller et al. 2014. Source or drop 'over 2,600 pull requests'. Label Peeters 2009 as second-hand. Mark section 3's ALEKS figures as taken from field G.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field E report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/formal-knowledge.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field E report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field E report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
