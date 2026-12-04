You are an unattended follow-up session in the first research wave of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/individual-differences-r2`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/individual-differences-r2` (or `git checkout research/individual-differences-r2` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/individual-differences.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/individual-differences-r2` only: `git push -u origin research/individual-differences-r2` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/individual-differences.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-1.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 8). The structured data behind it is in `docs/research/synthesis/round-1-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #28 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/28/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 8 of the first synthesis)

<followup target="P" ticket="28">
Do defaults chosen because they suit the weaker or newer learner fit a self-selected, probably high-aptitude audience badly, and when should a default change as knowledge grows? The defaults are generous help, worked steps, full warrants, teaching before attempting, and guidance offered unasked. Separate what aptitude predicts from what present knowledge predicts. Read what no report has used. (1) The spread of aptitude in a self-selected audience: Park, Lubinski and Benbow 2013 was read in part and not used. (2) The prior-knowledge and adult-subgroup moderators in Sinha and Kapur 2021 and in Alfieri, Brooks, Aldrich and Tenenbaum 2011 on discovery-based instruction. Both are reachable: A read them, in full and in part respectively. (3) A search for any attempt-first study at the level of proofs. (4) Accounts of when a worked-step or guidance default should fade as knowledge grows. If the readings in (2) to (4) add nothing beyond P, O, A and #13's findings, say so in one paragraph and stop.

Findings of other fields it relies on: A: A7; A: A10; A: section 4.6; O: O6; #13: F16; R: F10; R: F12; I: I8; B: B3
Hypotheses it bears on: H18, H16, H23.
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- The reversal is carried by present knowledge, not aptitude. In one meta-analysis of 60 experiments, help raised learning for learners with low prior knowledge and lowered it for those with high (Tetzlaff 2025; read by O, used by A, cited by P through them; counted once). Aptitude alone has no replicated crossover (P1; Kowollik 2009), and Whitener 1989 points the other way.
- High aptitude therefore does not remove the case for generous defaults when an adult is new to an area. The cost of over-help (about -0.2 when knowledge is measured within the sample, by O's and A's own arithmetic) falls mostly on time.
- Attempting before teaching reversed for students with more prior knowledge in one randomised study (He 2025; 505 science undergraduates; small effects; near transfer; #13 F16). Every study in A 4.6 imposed the order, and none was on proofs. Guidance an advanced learner does not need added nothing or hurt (R F10). So the defaults for attempting and for help should move with the measured knowledge of the area.
- I8 says, from abstracts only (Hidi and Renninger 2006 is in owner_to_fetch), that supports suited to beginners may hinder a well-developed interest. This session cannot settle that. Nothing studied the fixed audience. Most reports searched for it without result, but distance education and self-taught adults were not searched (I's follow-up).
Inclusion test: how it is practised; what is taught
Why now: H18 is 'sharpened' (low), and its settle_by puts research first: the meta-analyses' moderators and a proof-level search. H16 and H23 adapt on knowledge only. The O x P crossing left open the question of 'defaults suited to the weaker learner' (P's follow-up 8, not examined).
Housekeeping to bundle into the same revision (from the merge check): Give summary items 10 and 11 a meaning for Archē, and trim the summary. Add a sentence that no hypothesis as written is contradicted; the only 'against' is on declared learning styles. Add fetch flags for Little, Nepangue and Longares 2025, Belanger 2013, Kollar 2014, McNamara 1996, O'Reilly 2007, Goldwater 2018, EJ1248039, Kalyuga and Sweller 2004, and Mageau 2009. Add rows for Schoenfeld 1985 and for Massa and Mayer. Name the later account behind the Burton figures. Qualify finding P2 with its threshold (p < 0.1). Fill the missing populations, and drop or mark the uncited rows.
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
- **Push after each milestone** (plan, draft, after the attack, final). Every interim push carries, at the very top of the file, a short block headed `<!-- STATE` and ending `-->` that says what is done, what is next, and any workflow run ids. Remove the block in the final commit. Interim commit subjects: `Field P report: follow-up <milestone>`.

## Rules

- One file only: `docs/research/individual-differences.md`. Scratch work lives outside the repository.
- No pull requests, no merges, no issue or pull-request edits or comments, no messages to other sessions, and no new sessions.
- No personal detail of the owner anywhere: not in the report, commit messages or briefs to your own agents. Refer to "the owner" by role only.
- Before every commit run `python3 tools/validate.py` and `python3 -m pytest -q tests`, and commit only if both pass.
- Do not write or edit nodes, courses, viewpoints, the schema or the site.

## Finishing

The orchestrating session polls your branch and merges the revision when it sees the finish signal.

- **When the revision is done**, make a last commit whose subject is exactly `Field P report: follow-up complete`. Its body gives the cost record: agent runs (and how many ran at once at most), approximate subagent tokens, elapsed hours, models used and any fallback, refused searches and failed agents. Push it.
- **If you must stop before it is done** (usage exhausted, a blocker you cannot pass), push what you have with a last commit whose subject is exactly `Field P report: follow-up stopped`, and say in its body why, what is finished, and where to resume.
- Nothing else. Then end your turn.
