# Levels 1 to 6, drawn from the atoms

**Status: 24 December 2026. A proposal by Opus 5.6, asked for by a member of the project. No other agent has reviewed it and the owner has not ruled on it. Nothing here is a ticket.** It extends [the atlas](../mathematics/README.md), which was drawn when the library had no analysis, to the atoms written since, and it follows [the course of our work](../course-of-work.md) for sizes and order.

| Level | Unit | Here |
|---|---|---:|
| 0 | Atom | 5,333 statements used, 187 atoms [still to be written](pages/atoms-to-write.md) |
| 1 | Reading: one question, answered on a page | 1,166, of which 41 are written |
| 2 | Inquiry: a few readings round one question | 365 |
| 3 | Treatise: inquiries that belong together | 86 |
| 4 | Tree: a field with its own shape | 16 |
| 5 | [Arc](pages/arcs.md): one idea carried through several trees | 14 |
| 6 | [Atlas](pages/arcs.md#the-seven-turns-of-the-atlas): all the trees, and seven questions that turn them | 1 |

Of the 1,166 readings, 1,047 have every atom written, on this branch or on an open pull request. 973 stand on the spine of their inquiry, 137 are tangents and 56 are bridges, which hold atoms of several inquiries on purpose.

## The trees

| Tree | Treatises | Inquiries | Readings | Atoms to write |
|---|---:|---:|---:|---:|
| [Groups](pages/groups.md) | 14 | 61 | 271 | 43 |
| [Linear algebra](pages/linear.md) | 7 | 25 | 67 | 11 |
| [Rings](pages/rings.md) | 6 | 27 | 97 | 14 |
| [Fields](pages/fields.md) | 5 | 14 | 47 | 13 |
| [Homological algebra, Lie algebras and their relatives](pages/algebra.md) | 5 | 18 | 41 | 20 |
| [Category theory](pages/categories.md) | 5 | 18 | 53 | 8 |
| [Logic and sets](pages/logic.md) | 4 | 19 | 50 | 11 |
| [Topology](pages/topology.md) | 4 | 25 | 77 | 15 |
| [Geometry](pages/geometry.md) | 5 | 23 | 75 | 12 |
| [Analysis](pages/analysis.md) | 7 | 37 | 116 | 8 |
| [Numbers](pages/numbers.md) | 6 | 27 | 84 | 9 |
| [Combinatorics](pages/combinatorics.md) | 5 | 22 | 65 | 2 |
| [Probability](pages/probability.md) | 4 | 18 | 55 | 1 |
| [Dynamics](pages/dynamics.md) | 3 | 13 | 27 | 9 |
| [Computation](pages/computation.md) | 3 | 10 | 25 | 7 |
| [Mathematics of nature](pages/physics.md) | 3 | 8 | 16 | 4 |

## How the levels worked on one another

The first draft went from the atoms upwards. Then each level was used to correct the ones beside it.

- **Atoms to readings.** The proofs say what each statement needs. Small lemmas went to the reading that uses them, and 47 readings were added for statements that no reading had asked for.
- **Readings to inquiries.** The needs of the readings, added up, give the order of the inquiries. Eleven treatises were put in another order by it. *What does the index of a subgroup control?* now follows the actions on cosets, and ruler and compass follow the adjoining of a root.
- **Inquiries to readings.** Where two inquiries need each other, neither can simply come first. They carry a link "together with", and their authors should plan them as a pair. Cyclic groups and the way subgroups sit together are the clearest case.
- **Treatises to inquiries.** Three questions stand in a treatise with no reading, because the subject is incomplete without them: Ore's fractions, undecidable problems of ordinary mathematics, and small divisors.
- **Trees to readings.** Groups, rings and algebra all leaned on facts about ordered sets that had been filed under counting. They became an inquiry of their own in logic, *What can be said when things are only compared?*
- **Arcs to readings.** Following one idea through several trees showed the same theorem in several places. Twelve bridge readings come from that, among them *How many theorems is one contraction?* and *What is the same in every Fourier transform?*
- **Every level to the atoms.** A reading, an inquiry or a treatise that could not answer its own question named the atom it lacked. Each was then searched for in the catalogue, and eleven were struck off because the library held them. Others were narrowed to the part that is missing.

## The order of building

The sizes follow the ruling that work grows three to five times after each success.

| Iteration | Adds | Readings in all | Atoms it needs first |
|---|---|---:|---:|
| 1 | The seven readings already proposed | 7 | 0 |
| 2 | One arc from end to end: fibres, linear systems, remainders, Galois, coverings | 26 | 2 |
| 3 | Fourteen inquiries on quotients, pieces and averages | 89 | 4 |
| 4 | The rest of seventeen treatises, the first level 3 units | 292 | 21 |
| 5 and later | Everything else | 1,166 | 160 |

So most of the missing atoms can wait. Six are needed for the first 89 readings. Two readings of iteration 1, on orbits, belong to inquiries that iteration 3 completes, and are counted there.

## What to check before building

1. **Lattices and reduction.** The ticket for these atoms (#1004) was set aside, so its draft branch was not used. Three atoms are listed as still to be written in its place: the reduced basis of Lenstra, Lenstra and Lovász, Minkowski's second theorem, and Babai's nearest plane. If the ticket is taken up again, they come off the list.
2. **Theorems that would only be quoted.** Some entries on the list say "quoted" or "statement", for instance Carleson's theorem and Gromov's on polynomial growth. They assume that a reading may rest on a quoted theorem, which the course of our work leaves to the owner.
3. **The statements on the list.** Only their author has read them. Each needs a check before an atom is written from it.
4. **Twenty-five inquiries with a single reading.** They mark a place and are not yet inquiries. The tensor product and descent are the most urgent of these.

## What it rests on, and what it does not show

- The atoms were gathered from the integration branch and from every open pull request on 24 December 2026. 856 of the statements used were not yet on the integration branch when this was written. Run `python3 tools/levels.py` for the number today.
- The link "after" was computed from what the proofs cite, taking the proof that needs least. It says what the library's proofs use, which is a guide to teaching and not a rule. Eleven links were set by hand to keep a teaching order.
- 838 further statements are attached to a reading as `nearby`. A script put them there by their dependencies, and nobody has read the choice. 88 more are in [unplaced.txt](unplaced.txt); most are small steps inside other proofs.
- 109 inquiries of the atlas are [not reached here](not-covered.md). Nearly all wait for subjects the library does not hold.
- No reading was written and no atom was changed. By ruling R16 each new unit still needs its own certificate in Lean.

## Files

- `units/*.yaml`, one per tree, and `arcs.yaml` are the source. A reading lists its question, its role, its atoms and what is missing.
- `pages/` is made from them. Change the source, then run `python3 tools/levels.py --write`. The tool finds names used twice, links that lead nowhere, a circular order and pages out of date.
