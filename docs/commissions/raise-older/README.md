# Raise the older readings

Twenty-one lanes, one session each. Together they hold the 427 mathematical readings written before 29 December 2026 that have been brought to the raised form but have not met the [quality checklist](../../quality/README.md). No reading and no inquiry stands in two lanes, and no lane starts before its test.

| Test | Lane | Readings | First | Second | Starts with |
|---:|---|---:|---:|---:|---|
| 1 | [groups-3](groups-3.md) | 21 | 5 | 8 | `dev.grp.cosets.lagrange.equal-cosets` |
| 1 | [linear-1](linear-1.md) | 15 | 10 | 3 | `dev.lin.spaces.span.what-is-reached` |
| 1 | [numbers](numbers.md) | 19 | 0 | 7 | `dev.nt.division.linear-equation.reached-from-two` |
| 2 | [linear-2](linear-2.md) | 20 | 9 | 1 | `dev.lin.det.sign.two-squares` |
| 2 | [analysis-1](analysis-1.md) | 23 | 9 | 8 | `dev.ana.deriv.mean-value.two-cameras` |
| 2 | [rings-1](rings-1.md) | 20 | 5 | 8 | `dev.ring.quotient.kill.what-else-is-zero` |
| 2 | [fields](fields.md) | 16 | 0 | 13 | `dev.fld.extensions.finite-domain.room-to-divide` |
| 2 | [sets](sets.md) | 21 | 5 | 9 | `dev.set.numbers.recursion.postman` |
| 2 | [categories](categories.md) | 22 | 0 | 8 | `dev.cat.products.arrows.one-after-another` |
| 2 | [topology](topology.md) | 27 | 3 | 13 | `dev.top.nearness.touching.from-outside` |
| 2 | [pictures](pictures.md) | 26 | 0 | 14 | `dev.geo.between.hull.the-dog-is-home` |
| 3 | [groups-1](groups-1.md) | 22 | 6 | 7 | `dev.grp.foundations.units-of-a-monoid.undo` |
| 3 | [groups-2](groups-2.md) | 18 | 6 | 5 | `dev.grp.homs.kernel.which-subgroups` |
| 3 | [groups-4](groups-4.md) | 16 | 0 | 7 | `dev.grp.products.complement.transversal-subgroup` |
| 3 | [groups-5](groups-5.md) | 14 | 1 | 7 | `dev.grp.actions.coset-action.every-transitive-action` |
| 3 | [groups-6](groups-6.md) | 20 | 0 | 4 | `dev.grp.sylow.existence.full-power-subgroup` |
| 3 | [linear-3](linear-3.md) | 19 | 1 | 8 | `dev.lin.invariant.lines.ten-times` |
| 3 | [linear-4](linear-4.md) | 21 | 1 | 11 | `dev.grp.actions.torsor.points-without-origin` |
| 3 | [analysis-2](analysis-2.md) | 23 | 0 | 12 | `dev.ana.exchange.limits.syrup-and-water` |
| 3 | [rings-2](rings-2.md) | 26 | 0 | 6 | `dev.ring.factors.associates.forgetting-units` |
| 3 | [rings-3](rings-3.md) | 18 | 0 | 12 | `dev.ring.points.first.what-is-a-value` |

The number beside a reading is its **load**: how many written readings rest on it, directly or through others. So the lanes raise by load. **First** are the 61 readings with a load of at least 100, where students begin. **Second** are the 171 with a load of at least 10. Twenty of them carry fewer than ten today and at least 36 when the whole plan is written, so they are counted as 10. **Third** are 75 that carry less but belong to the core of a first degree, often as its goals, which load cannot see; they are counted as 9. **Fourth** are the others with a load below 10. **Last** are the 49 outside the core on which no other reading rests, now or later. This says nothing about their worth. Which readings are core is a proposal.

## Tests before the large run

The method has been tried on very few texts. So it is tested on texts that it has not seen, three times, and each test is larger than the one before. A lane that has started keeps its session and its branch through all tests.

| Test | Lanes that start | Texts at once | The owner reads |
|---:|---:|---:|---|
| 1 | 3 | 3 | all three |
| 2 | 8 | 8 | three of them |
| 3 | 10 | 21 | three of them |

- After test 1, its three lanes work in [what a second check still found](test-1-findings.md), before they make another reading.
- In tests 1 and 2 each lane that starts makes the one reading named in the table and then waits. In test 3 the ten new lanes do the same, and the other eleven make the next reading of their lists.
- **The next test starts only with the owner's word.** What a test asks, when it is passed, how the three pages for the owner are chosen and how a finished group of readings is judged during the large run stands in [Two loops](../../quality/loops.md).
- Nothing in the checklist or the briefs changes during a test. Between two tests, one session that raises no text makes the next version from the notes, and every lane merges it before its next reading. After test 3 the method stays as it is.
- Before the large run there is one sheet of letters for each subject, `docs/quality/letters/<subject>.md`. A lane follows the one of its subject.
- After test 3 the price of a page is known, and the owner names **one lowest load for all lanes**. A lane opens no reading below it. So the run spends its strength on the pages on which most others rest, in every subject at once. Until the number is there, no lane opens another reading.

If the owner refuses a page during the large run, no lane opens a new reading until the reason is found. A lane stops by itself, and says so in its pull request, if two of its readings in a row had to be set aside.

## Before the first reading

1. Read `AGENTS.md`, `docs/quality/README.md` with its checklist and its briefs, and [Raising a reading](../../agents/raising-readings.md). Where this page and the quality documents differ on how a pass is done, they win.
2. Start from `origin/claude/inquiry-uniform-fibres`. Never start from `main`.
3. Push your branch and open a draft pull request into `claude/inquiry-uniform-fibres`, titled "Raise: <lane>". It claims the lane. If one is open with that title, somebody has the lane already: take it up only if that session has ended.

## One reading

The checklist is young and will change while the lanes run. Before you open a reading, fetch `origin/claude/inquiry-uniform-fibres`, merge it if `docs/quality/` changed, and work by the newest version. How many rounds a text gets is said in step 6. Better than the old version is not the goal. The goal is a text that could not be bettered.

1. `python3 tools/quality.py status <id>` says which passes are left. Audit no whole lane first: depth goes before breadth.
2. Do the passes that the quality documents name for a text that exists already, each with a **fresh subagent of Opus 5.6** that gets the brief, the ID and nothing of your opinion. Only the lift also gets what the first reader said against the page, as a list of places to look at. The reading has been written, so the draft is left out. The order is design, lift, spark, check. Every reading under "First" begins with a [design](../../quality/briefs/design.md), because so many others rest on it. For the others a fresh reader decides, not the leading session: would this be the best page on its question if every sentence were perfect? If not, it gets a design too. Each pass also gets the place of the reading, `python3 tools/quality.py place <id>`: what every reader has read before, and what later readings take from it. The page may use the first and must deliver the second.

   All three pages of test 1 are carried by two players or two friends. So at most one of the three designs for a page may use that.
3. Keep what is good. There is no limit on length: a text may grow if what comes in earns its place. A pass may end with few changes, and a reading that already meets the list is recorded as it is. A tool, a picture or a proof goes out only if something better takes its place.
4. Write no hints, and take the old ones out (the owner, 2 January 2027). [Questions](../../quality/questions.md) says how, and `python3 tools/lint_readings.py <id>` names those that are left. Keep the ID, the names of `:::write` questions and the keys of stored answers: a reader's answers hang on them.
5. Look at the page at 1440 and 390 pixels. A development server shows changed texts only after a restart.
6. The check, by a fresh subagent that changed nothing ([check.md](../../quality/briefs/check.md)). It gets the exercises without their answers (`python3 tools/quality.py questions <id>`) and solves them first, then reads, and at the end says whether the page stands. Nobody compares the old and the new version any more. If it says `again`, there is one more round of lift and spark, and a design if the conception is at fault. If it says `again` a second time, set the text aside: the old version goes back, the attempt stays in the history of the branch, and a note says why.
7. Never skip the check: in the trial it found one false sentence and twelve misleading places in two texts. When the page stands, mend what was found, first of all what blocks, and only then enter the check. The leading session mends, or somebody it asks, and a reader who wrote none of the corrections reads each of them again. This second reading is not a formality: in the second trial it found two more false sentences. If a correction changed the argument, the opening or the end, check again.
8. After the last edit of each pass, run `python3 tools/quality.py note <id> <pass> --by "Opus 5.6" --says "…"` (the check also needs `--stands yes` or `--stands again`), then commit and push. Without it the record is out of date.
9. Note what the text taught: after the check, the leading session writes one to three notes with `python3 tools/quality.py learned <id> …`, as [What one text teaches the others](../../quality/README.md#what-one-text-teaches-the-others) says. Then commit and push.

10. Each text looks for one hard problem, as section 3 of [questions.md](../../quality/questions.md) says: picked from the library first, or else made, with its whole solution. This belongs to the lift and the spark. It goes into `library/problems/candidates/<id>.yaml`. None is a good answer if somebody has looked, and the report says where.

Each pass is a commit of its own that names the reading and the pass. **Commit and push after every pass.**

## Twenty-one lanes side by side

A lane changes only what belongs to its own readings: the text and its folder in `library/developments/`, its drills in `library/drills/<id>.yaml`, its record in `library/quality/`, and the tool folders named at the top of its list. A tool that only its own readings use is its own too, in whichever folder it stands. The rest is shared:

- **A tool folder of another lane** may be used and not changed. If you need it otherwise, build your own in your folder. This concerns above all `grp-foundations`, `grp-cosets`, `grp-permutations`, `geo-affine`, `lin-det`, `ring-quotient` and `nt-division`.
- **Shared folders and files** (`lin-shared`, `grp-shared`, `ring-shared`, `fld-shared`, `alg-shared`, `ana-plane`, `kit.tsx`, `numbers.ts`, `hands.css`): only add, never change what is there, and keep the addition in a commit of its own.
- **Programs that draw figures** (`tools/reading_figures_*.py`) serve several readings. Write a new one, `tools/reading_figures_raise_<lane>.py`, and leave the old ones alone.
- **Figures can be shown elsewhere.** Before you delete or rename one, search for its name and for the ID of the reading in `library/pages/`.
- **Drills that [the placement](../../../library/placement/README.md) names** keep their ID and their meaning.
- **Words and signs** stay as the reading and its neighbours have them. If a better one is needed, note it in the pull request: a lane does not see what the others choose.

## Stopping well

A session can end at any moment, so nothing may depend on a last step.

- At most two readings are open in a lane at the same time. Finish them before you open the next one.
- Never leave a changed text without the mark that its mathematics is unread. That mark comes from the record of the quality documents. A reading whose check is missing must not be merged.
- If a closing time was given, open no reading in the last two hours before it. Finish what is open, run `python3 tools/check.py --base origin/claude/inquiry-uniform-fibres --only content`, and write into the pull request which readings are finished, which are half done, and where.
- Whoever takes up a lane later reads the pull request and `tools/quality.py status`, and goes on from there. No other handover is needed.

## If the lists are finished

Six open pull requests hold 55 raised readings that are not merged, and written readings already rest on some of them: #2164 (measure), #2707 and #3091 (modules), #2176 (Gaussian primes, spectra), #3079 (finite abelian groups), #3101 (limits of functions, inequalities). Take one pull request for each session, merge the working branch into your copy of it, and raise its readings in the same way. Do not begin readings from an empty page.

## What a lane does not do

- It merges nothing, publishes nothing and asks nobody for a review. Merging is done later, several lanes at a time, with one full check for each group.
- **Astra verifies a text only after all three passes by Opus** (the owner, 1 January 2027): it was written, lifted, and given what only this text can have. So the pull request stays a draft, because Astra's programs take their work from pull requests that are not drafts. A reading whose record lacks a pass goes to nobody for verification.
- It changes neither the checklist nor the briefs. What it learns goes into the notes of step 9, and one session that raises no text makes the next version from them.
- It writes no new readings and edits no atoms. Faults in an atom go into the pull request under "Noticed, not changed".
- It leaves alone every reading outside its list, above all those with an open pull request "January …" or one under an umbrella pull request for a subject. Another reader is at work there.
- It writes no Lean certificates. A new claim is entered in `mathematics.yaml` with `status: open`.
- New tests go into files named after the lane, `hands-raise-<lane>`. If a raised page changes a tool whose test stands in a file with others, take that one test out of the shared file, in a commit of its own, and write it anew in the lane's file. Touch no other test there.
