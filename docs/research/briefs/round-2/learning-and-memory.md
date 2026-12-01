You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/learning-and-memory-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/learning-and-memory-r2` (or `git checkout research/learning-and-memory-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/learning-and-memory.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/learning-and-memory-r2` only: `git push -u origin research/learning-and-memory-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/learning-and-memory.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 6). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #14 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/14/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 6 of the first synthesis)

<followup target="A" ticket="14">
Issue the scouting report's question Q (scouting.md section 2, 'Considered and not added: Q'), and answer its parts in this order. (1) How free should the order of study be (H14), and should the lesson be computed or authored (P5)? (2) Does the library need connecting text or long-form routes beside its units? (3) Should the small unit the library stores (H4) also be the unit a learner studies? Part 3 is last because its settle_by goes to a prototype. Revise A's answers in 4.1 and 4.3 using the findings of B, J and O, which A did not have when it wrote them, and those of C and F where they bear. Rider (Q44's research part): when two proofs of one theorem are compared, does comparison at first meeting beat comparison after one proof is known? Rittle-Johnson and colleagues 2009 and 2012 are known only from the authors' later account. Run after the owner has tried to fetch the learner-control and connecting-text studies (owner_to_fetch items 1 and 2). If they cannot be had, run anyway and keep the flags, and say that the answers then rest mostly on abstracts.

Findings of other fields it relies on: B: B1; B: B2; B: B3; J: J1; J: J2; J: J3; J: J5; O: O1; O: O2; O: O7; C: C21; M: M6; M: M7; F: LS4; F: LS9; I: I6; K: K13; R: F11; case study: F11
Hypotheses it bears on: H14, H4, H5 (Q44), proposal P5.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- Free order is harmless on average and not shown to help. I6 (Patall 2008, a meta-analysis, plus the Karich 2014 abstract) finds choice not shown to improve learning (d = 0.10, not significant) and is silent on harm. So a computed default is needed. The evidence leaves open a lock that only withholds a recommendation (A6, LS4, I6). Learners alone use choice and help badly (R F11), and M6 and M7 bear here. The one test of order in a craft found no difference (Daniels 2022, via J), and no ordering of examples is evidenced (O1).
- The stored unit can stay small while the studied unit is a computed sequence (A 4.1). But proofs should be shown as plain linear text, the only layout that no tested rival beat (B1). On commentary, the evidence is narrow. One small randomised study found worse two-week retention after narrated, animated commentary on one proof (49 real-analysis students). A second found lower reading effort, but no loss of comprehension, when such commentary was available but switched off (34 students). Both are one group (Roy 2017, cited by B2 and D15 and counted once). Connecting text kept as written text is untested in proofs.
- The case study found that pieces written apart did not compose into one lesson, and that its rule for computing the lesson could not be completed (case study F11; our own inference from one designed lesson; no learners). That points to authored long-form routes. Examples are the Moscow sheets, whose authored order is itself the hint (C21), and the crafts' drafted cores (J2). None of these has outcome data. A compared pair with a prompt is the best-supported shape for attached examples (O2, small in mathematics).
- Rider: comparison at first meeting beat comparison a day later at a slower pace (partly second-hand). It is untested on proofs. Nothing studied the fixed audience.
Inclusion test: in what units; how it is practised
Why now: H14 is 'sharpened' at low confidence. Proposal P5 is 'against in part' (low) on 'attached to units' and on the computed lesson. H4's display question is open, and Q44 blocks the first lesson of every theorem with several proofs. The scouting report recorded Q for this synthesis to issue once A, B, J and O had reported, and all four have. It ranks below B because, until the fetches land, it would mostly reread the same abstracts.
Housekeeping to bundle into the same revision (from the merge check): Add a summary item for A9, or say why it is left out, and record what the attack tried against it. Give A18 its hypothesis numbers. Take up the second clause of Q108 in its row. Add a row and tag for Beagley and Capaldi (via Lyle). Re-flag Hopkins 2016, Lyle 2020 and Kaminski 2008 as second-hand. Add fetch flags for Nelson and Dunlosky 1991, Soderstrom and Bjork 2015, Custers and ten Cate 2011, and Pawl 2012. Reword the Sala and Gobet 2017 figures (music and working memory). Add the grades 2 to 5 subgroup to A10's population. Do not cite M for H4: M's findings are silent on it.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field A report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/learning-and-memory.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field A report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field A report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
