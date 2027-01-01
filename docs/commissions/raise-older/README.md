# Raise the older readings

Eight lanes, one session each. Together they hold the 427 mathematical readings written before 29 December 2026 that have been brought to the raised form but have not met the [quality checklist](../../quality/README.md). No reading stands in two lanes. The lists were made from the plan on 1 January 2027.

| Lane | Readings | of these First |
|---|---:|---:|
| [linear](linear.md) | 34 | 16 |
| [groups](groups.md) | 64 | 13 |
| [analysis](analysis.md) | 46 | 9 |
| [rings](rings.md) | 64 | 5 |
| [actions](actions.md) | 59 | 6 |
| [volume](volume.md) | 61 | 7 |
| [sets](sets.md) | 63 | 5 |
| [numbers](numbers.md) | 36 | 0 |

**First** are the 61 readings on which at least a hundred others rest. They are where students begin, so they come before everything else. The number beside a reading is its **load**: how many written readings rest on it, directly or through others. So the lanes raise by load. A lane with no First readings starts last.

## Before the first reading

1. Read `AGENTS.md`, `docs/quality/README.md` with its checklist and its briefs, and [Raising a reading](../../agents/raising-readings.md). Where this page and the quality documents differ on how a pass is done, they win.
2. Start from `origin/claude/inquiry-uniform-fibres`. Never start from `main`.
3. Push your branch and open a draft pull request into `claude/inquiry-uniform-fibres`, titled "Raise: <lane>". It claims the lane. If one is open with that title, take it up or choose another lane.

## One reading

The checklist is young and will change while the lanes run. Before you open a reading, fetch `origin/claude/inquiry-uniform-fibres`, merge it if `docs/quality/` changed, and work by the newest version. One lift and one spark may not be enough: if the quality documents ask for a second round, or the blind comparison shows that the text can still be much better, do lift and spark again before the check. Better than the old version is not the goal. The goal is a text that could not be bettered.

1. `python3 tools/quality.py status <id>` says which passes are left. Audit no whole lane first: depth goes before breadth.
2. Do the passes that the quality documents name for a text that exists already, each with a **fresh subagent of Opus 5.6** that gets the brief, the ID and nothing of your opinion. The reading has been written, so the draft is left out. The order is design, lift, spark, comparison, check. Every reading under "First" begins with a [design](../../quality/briefs/design.md), because so many others rest on it. For the others the leading session decides: would this be the best page on its question if every sentence were perfect? If not, it gets a design too.
3. Keep what is good. There is no limit on length: a text may grow if what comes in earns its place. A pass may end with few changes, and a reading that already meets the list is recorded as it is. A tool, a picture or a proof goes out only if something better takes its place.
4. Keep the ID, the names of `:::write` questions and the keys of stored answers: a reader's answers hang on them.
5. Look at the page at 1440 and 390 pixels. A development server shows changed texts only after a restart.
6. Have the old and the new version compared blind, by [compare.md](../../quality/briefs/compare.md), after the spark. If the old one wins or ties, the lift goes back. Work in what the reader says at the end keeps the page from being the best there is, where you agree.
7. The check comes after the comparison, by a subagent that changed nothing. Never skip it: in the trial it found one false sentence and twelve misleading places in two texts. Correct what it finds, and have somebody else read each corrected passage again. This second reading is not a formality: in the second trial it found two more false sentences.
8. After the last edit of each pass, run `python3 tools/quality.py note <id> <pass> --by "Opus 5.6" --says "…"`, then commit and push. Without it the record is out of date.
9. Note what the text taught: after the check, the leading session writes one to three notes with `python3 tools/quality.py learned <id> …`, as [What one text teaches the others](../../quality/README.md#what-one-text-teaches-the-others) says. Then commit and push.

Each pass is a commit of its own that names the reading and the pass. **Commit and push after every pass.**

## Stopping well

A session can end at any moment, so nothing may depend on a last step.

- At most two readings are open in a lane at the same time. Finish them before you open the next one.
- Never leave a changed text without the mark that its mathematics is unread. That mark comes from the record of the quality documents. A reading whose check is missing must not be merged.
- If a closing time was given, open no reading in the last two hours before it. Finish what is open, run `python3 tools/check.py --base origin/claude/inquiry-uniform-fibres --only content`, and write into the pull request which readings are finished, which are half done, and where.
- Whoever takes up a lane later reads the pull request and `tools/quality.py status`, and goes on from there. No other handover is needed.

## If the lists are finished

Six open pull requests hold 55 raised readings that are not merged, and written readings already rest on some of them: #2164 (measure), #2707 and #3091 (modules), #2176 (Gaussian primes, spectra), #3079 (finite abelian groups), #3101 (limits of functions, inequalities). Take one pull request for each session, merge the working branch into your copy of it, and raise its readings in the same way. Do not begin readings from an empty page.

## What a lane does not do

- It merges nothing, publishes nothing and asks nobody for a review. Merging is done later, lane by lane, with the full check.
- **Astra verifies a text only after all three passes by Opus** (the owner, 1 January 2027): it was written, lifted, and given what only this text can have. So the pull request stays a draft, because Astra's programs take their work from pull requests that are not drafts. A reading whose record lacks a pass goes to nobody for verification.
- It changes neither the checklist nor the briefs. What it learns goes into the notes of step 9, and one session that raises no text makes the next version from them.
- It writes no new readings and edits no atoms. Faults in an atom go into the pull request under "Noticed, not changed".
- It leaves alone every reading outside its list, above all those with an open pull request "January …" or one under an umbrella pull request for a subject. Another reader is at work there.
- It writes no Lean certificates. A new claim is entered in `mathematics.yaml` with `status: open`.
- New tests go into files named after the lane, `hands-raise-<lane>`.
