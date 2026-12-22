# The course of our work

**Status: 22 December 2026. A proposal by Opus 5.6. The owner has ruled that work iterates on small units and grows three to five times after each success, in well-connected directions; that we write the mathematics ourselves and GPT-6.3 Astra verifies it. The rest is for the owner to judge.** What to build, and in what order, is in [the atlas](mathematics/README.md). This file is about how.

## The arithmetic

The atlas has some four hundred inquiries. At about eight readings each that is some 3,300 readings, and it looks out of reach. It is not, if growth is by a factor and each step is good:

| Iteration | Readings | Inquiries touched | What is new about the work |
|---|---:|---:|---|
| 0, done | 2 | 1 | The form itself: a page to think on |
| 1 | 7 | 3 | Several authors' readings that belong together; a bridge out of the subject |
| 2 | 25 | 6 | A whole arc through four fields; the bridge as a thing one sees |
| 3 | 90 | 14 | New branches, with atoms written for them; the owner samples and no longer reads everything |
| 4 | 300 | 40 | The first bubbles (level 3) |
| 5 | 1,000 | 130 | The first whole trees |
| 6 | 3,300 | 400 | The atlas as it is drawn today |

Six successes. The numbers are readings finished in that iteration's form, old ones converted included. They are there to show that quality at each step matters more than speed, since a fault that survives an iteration is multiplied by the next.

## The unit: an arc, not a field

An iteration takes a piece of an **arc**: one idea followed through several fields. Two reasons. It tests from the start the thing Archē is for, the connections. And it grows in directions that are already joined, so that each new reading has neighbours the day it appears.

## One turn of the wheel

1. **Choose.** Take the inquiries with the strongest bridges to what is finished. The owner says yes to the list of titles, which is one page.
2. **Map.** Opus 5.6 writes the map of each inquiry: its readings as questions, the statements each needs, what exists and what is missing.
3. **Check the map.** Astra checks every statement in it before anything is written. This is the cheapest place to catch a false theorem, a missing hypothesis or a circle.
4. **Write the missing atoms**, and only those. Opus writes. Astra gives the Lean certificate on the same route, and Sage or GAP evidence where it helps.
5. **Write the readings.** Opus writes, with figures, margin notes and live objects.
6. **Two readings by others.** Astra reviews the mathematics. A reader who has not seen the source goes through the page as screenshots, once, and reports what was lost on the way.
7. **The owner studies.** Not a skim: with a pencil, over a few days.
8. **Look back.** What did we do twice? What did the reviewer find that a check could have found? The answers change the brief, the linter or the form before the next turn begins.

At most four agents run at a time on the owner's machine. Growth comes from fewer returns, not from more hands.

## When an iteration has succeeded

All five, or the next one stays the same size and repairs what failed:

- **The owner wants more of it**, having studied it and not only looked at it.
- **The mathematics held.** Astra's review of the finished readings finds no false statement. A false statement found late means the check of the map failed, and that is repaired first.
- **Most work was right the first time.** At least three readings in four need one round of changes and no more.
- **The bridges were used.** The owner crossed from one field to another because a page made them want to.
- **Nothing was left behind**: no pull request open from the turn, no atom without its evidence, no title missing on a page one can reach.

From iteration 3 the owner cannot read everything. Then: every map, one reading in five chosen by the owner, and one chosen by lot from each author.

## Iteration 1, in detail

Seven readings on **the same number over every point**, in three fields. Two are finished in the new form.

| Reading | Field | Work |
|---|---|---|
| Why do all the cosets of a subgroup have the same size? | group theory | Done in the new form; Astra's review is owed |
| How many ways can an element of $HK$ be written? | group theory | Done in the new form; Astra's review is owed |
| Why are the fibres of an orbit map cosets? | group theory | Convert |
| How do you count orbits when the stabilisers differ? | group theory | Convert |
| Which pairs of remainders occur? | ring theory | Convert, from #733 |
| What inside a ring shows that it is a product? | ring theory | Convert, from #735 |
| How many solutions does a system of linear equations have? | linear algebra | New: the first bridge written as a bridge, and the smallest test of "we write, Astra verifies" |

Beside it, slices 1 to 3 of the interface tracker (#738), since the owner's study in step 7 should happen on an iPad with work that is kept.

Iteration 2 would then finish that arc and open two more: about twenty-five readings. Its list is not drawn up here, because iteration 1 will change what we want.

## What this changes in the work already ticketed

- **The tickets that went through a book** (#408 to #475) are finished: each has its merged pull request on the integration branch, and they stay open only because that branch has not reached `main`. What they produced stays. No new ones of the kind are opened. Gaps they name are found again, if they matter, by the maps.
- **The chapters in the web app** follow a book's order. They were useful for gathering atoms, and I propose to retire them when the first ring theory readings stand.
- **#728** (what a finite ring falls into) waits for iteration 2.
- **The readings in the old form** stay on the tree, unconverted, until an iteration reaches them.

## Decisions only the owner can take

1. **May a reading rest on a theorem that is quoted, not proved here?** Every field needs it sooner or later: the classification of finite simple groups, the triangulation of surfaces, class field theory. The proof rules (R12) speak of proof atoms and do not say. I propose yes, if the page says so where the theorem is used, and if the reading is about using it.
2. **Where a shared inquiry lives.** Several fields claim the same one. The atlas proposes a home for each.
3. **Whether the arc is the right unit**, or whether one subject should be carried far first.

## What could go wrong

- **Growing on politeness.** "It looks good" is not success; having studied it is. If there is no time to study, there is no growth, and that is fine.
- **The reviewer becomes the bottleneck.** Checking the map first should shorten the reviews at the end. If it does not, a second reviewer is needed before growth.
- **Two models with the same blind spot.** Lean covers the proofs. Definitions, examples and sentences between them are covered by nothing formal, so the owner's own doubts are evidence, and each should be written down.
- **The atoms fall behind.** Few have a title and a summary, and a page about a statement is poor without them. Each iteration finishes the atoms it touches and no others.
