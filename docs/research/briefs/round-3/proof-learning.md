You are an unattended follow-up session in the first research wave (round three, the second follow-up round; the wave allows at most three) of the Archē repository. Nobody will answer questions while you run: decide, record your decisions in the report, and carry on. Your one job is to answer the follow-up question below by revising one existing report.

## Where you work

- Repository: `emanuelelongoni/arche`, checked out at `research/wave-1` (the research branch). Work on your own branch, `research/proof-learning-r3`, cut from `research/wave-1`. Create it if you are not already on it: `git checkout -b research/proof-learning-r3` (or `git checkout research/proof-learning-r3` if it exists on the remote, in which case read its file first and continue from the state block in it).
- Your one file: `docs/research/proof-learning.md`, the report you revise. Change nothing else in the repository: no other report, not the index, not the synthesis, not the vision statement, not settings, not tooling.
- Push to `research/proof-learning-r3` only: `git push -u origin research/proof-learning-r3` (retry network errors up to four times with backoff). Never push to `research/wave-1`, `main` or any other branch.

## Read first

1. `CLAUDE.md` (the research-phase notice at the top applies to you).
2. `docs/vision/vision-statement.md`, all of it, above all the inclusion test and "What every report must meet". Where anything here disagrees with that file, the file wins.
3. `docs/research/proof-learning.md`, the report you revise, all of it.
4. `docs/research/synthesis/round-2.md`: its summary, the verdicts on the hypotheses your question names, and the follow-up issued to you (section "Follow-up questions issued", rank 2). The structured data behind it is in `docs/research/synthesis/round-2-data/` (`verdicts.json`, `resolved.json`).
5. The findings of other fields your question relies on (listed below), in their reports in `docs/research/`. Read each finding and the sources it cites, not just its summary line.
6. The closing comment on ticket #15 (the merge check's notes on your report): `gh api repos/emanuelelongoni/arche/issues/15/comments --jq '.[-2].body'`. The last comment on the ticket is this follow-up itself.

## The follow-up question (rank 2 of the second synthesis)

<followup target="B" ticket="15">
Field B (proof-learning): has any study of a transition-to-proof or bridge course either measured conditional or quantifier reasoning before and after, or compared a logic unit or an entrance check with none, using later proof work as the outcome? Start from the leads already in other fields: Schalk, Saalbach and Stern 2016 (O1, O2); Stenning, Cox and Oberlander on Hyperproof, and Dawkins et al. 2024 (O10); and B9's own Alcock 2014. Read Attridge and Inglis 2013 (PLOS ONE, open access) in full, and follow its citations to Inglis and Simpson's studies of undergraduates' conditional reasoning. Read Cheng et al. 1986 and Dahlberg and Housman 1997 only if an open copy is found; read Dahlberg and Housman only for the leg on a definition taken as the authority. Record every refusal. Then correct B9's attribution of Attridge and Inglis 2013 against P11's reading.

Findings of other fields it relies on: P: P11 (Attridge and Inglis 2013, read in part; Inglis and Simpson, second hand); O: O1 and O2 (Schalk, Saalbach and Stern 2016, read in part); O: O9 (Dorier 2002: logic-first background courses 'did not seem to improve the situation', unquantified); O: O10 (Hyperproof, abstracts only; Dawkins et al. 2024, read in part); A: A4 (retention after disuse; Bahrick and Hall second hand); E: E26 (first-course sample)
Hypotheses it bears on: H12, H4, H22
Working hypotheses (what the synthesis expects you to find, so that a surprise is visible; test them, do not assume them):
- Persistence: only Tall and Vinner 1981 shows these errors persisting into the final year (22 final-year students; observation). Edwards and Ward 2004 (8 interviewed in group theory plus one analysis case) and Alcock 2014 (112 first-year students; correlational: rejecting invalid inferences predicted proof comprehension) show the errors, or their link to proof, at the transition. Rabin and Quarfoot 2022 (72 students in one course taught by one of the authors) found the common error types handled by the end of term, which points against persistence within a course. All four are undergraduate studies with small samples and no measured prevalence.
- The B9-against-P11 'conflict' is a citation error, not two bodies of evidence. B9 names Attridge and Inglis 2013 from memory as evidence that logic may develop through proof study. P11 read it in part. In 124 pupils aged 15 and over, advanced school mathematics went with a shift towards a non-normative 'defective conditional' reading. Inglis and Simpson, known second hand, found no change over a year of university mathematics. Both measure abstract conditional inference, not proof study. A full read will correct B9, but it cannot say whether a logic layer helps proof work.
- No study is expected to test a logic layer taught as units, or an entrance check, against none, with later proof work as the outcome. The nearest sources are indirect. Dorier 2002's remark is unquantified and reaches B only via O. Schalk 2016 (mostly non-mathematics undergraduates, one-week delay) found learners taught the logic formalism did better on formalism-like tasks, and those taught by cases on case-like tasks. The Hyperproof studies are known from abstracts.
- Nothing studied the fixed audience. Whether adults returning after years keep this logic is unmeasured; the retention evidence concerns school mathematics and is second hand.
Inclusion test: What is taught, in what units, and how understanding is measured. Should Archē state and teach a layer of logic units beneath its starting point, check it with an entrance examination, or leave it to develop through proof study? This is H12, and it bears on H4's kinds of unit and on H22's entrance examination.
Why now: H12's settle_by puts this research step first. It was not issued in round one and not done in round two, and round three is wave 1's last chance to do it. The core source is open (PLOS ONE). H12's verdict word will probably stay 'sharpened' (low). What can move is its wording: whether it names a logic layer taught as units, an entrance check, or development through proof study. B9's misattribution of Attridge and Inglis is corrected along the way. A null lets the final synthesis record the step as searched and empty, not as never done, and leaves H12 to a prototype and an owner ruling.
Housekeeping to bundle into the same revision (from the merge check): Corrections owed in B's own report:
- Restore B5's split grade in the summary: medium that reading and writing proofs are closely related, low to medium that they are separable.
- Restore B16's caveat that pairwise comparison has not been shown to pick explanations that teach.
- Restore the low grade for the opening idea sentence.
- Regrade Maarif2020 as O.
- Add tags to B17's evidence line for Poulsen2023, Poulsen2023b and MuzsnayEtAl2024ejpe, and kind and population tags for KennedyLodge2016 and HapipiStylianides2026.
- Reword B8's 'one of 29 changed verdict' as the authors' gloss, since nobody was asked to re-rate (#12 A3-14; K R2.2).
- Label the design rules in summary items 1 to 14 as inference.
- Flag MuzsnayEtAl2024ejpe's assignment wording, on which B17's headline depends; it is on the owner's fetch list.
- Note that Lodder 2019 (J13) extends B17's three-week bound narrowly, for formal proofs.
- Record B19's reading of Poincaré as a point for field C to recheck.
- Correct B9: Attridge and Inglis 2013 shows a shift in school pupils towards a non-normative reading, not logic developing through proof study (P11).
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
