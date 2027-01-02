# Levels 1 to 6, drawn from the atoms

**Status: 24 December 2026. The one frame for everything above the atoms. The owner ruled on 24 December that all our readings, inquiries and maps come under it, and that its order and its entries be repaired first. Opus 5.6 drew it and Opus 5.6, in another session, repaired it. GPT-6.3 Astra reviewed the fifteen designs on 24 December, and Opus 5.6 corrected them after its 44 findings. Later that day it reviewed those corrections and the four designs of *First words*, and Opus 5.6 corrected them after its 33 findings. The last corrections, and everything outside the nineteen designs, have not been reviewed by another agent. Nothing here is a ticket.** It extends [the atlas](../mathematics/README.md), which was drawn when the library had no analysis, to the atoms written since, and it follows [the course of our work](../course-of-work.md) for sizes and order.

| Level | Unit | Here |
|---|---|---:|
| 0 | Atom | 5,354 statements used, 188 atoms [still to be written](pages/atoms-to-write.md) |
| 1 | Reading: one question, answered on a page | 1,214, of which 40 are written |
| 2 | Inquiry: a few readings round one question | 365 |
| 3 | Treatise: inquiries that belong together | 86 |
| 4 | Tree: a field with its own shape | 16 |
| 5 | [Arc](pages/arcs.md): one idea carried through several trees | 14 |
| 6 | [Atlas](pages/arcs.md#the-seven-turns-of-the-atlas): all the trees, and seven questions that turn them | 1 |

Of the 1,214 readings, 1,088 have every atom written, on this branch or on an open pull request. 1,014 stand on the spine of their inquiry, 144 are tangents and 56 are bridges, which hold atoms of several inquiries on purpose.

## Outline and design

An inquiry stands here in one of two states.

- **An outline** is a question with readings under it, and a reading is a question with a list of statements. It lives in `units/`. It says that a place is wanted. It is not enough to write from.
- **A design** says what the inquiry teaches and what each page does. It lives in a file of its own, `designs/<inquiry>.yaml`, and `units/` keeps only its place. Nothing is written before its inquiry is designed and the design has been reviewed. [Why is something counted the same number of times over every point?](designs/fibres.yaml) is the model. The fifteen inquiries that already hold readings are designed, all by Opus 5.6. GPT-6.3 Astra has reviewed them, and they were corrected after it. The four inquiries of [First words](pages/groups.md#first-words) are designed too, because the first page on cosets builds on them. They have been reviewed and corrected in the same way.

A designed inquiry has a `title` of a few words, an `answer`, and says what `belongs` to it. Each of its readings has:

| Field | What it says |
|---|---|
| `question`, `answer` | The question as a reader would ask it, and the answer in a sentence or two. If the answer cannot be written, the reading is not designed yet |
| `opening` | The example or picture that makes the question necessary |
| `able` | What the reader can do afterwards, so that an exercise can test it |
| `needs` | Readings that must come first, each with the reason. `{}` if there are none: a designed reading without the field fails `tools/requires.py` |
| `helps` | Readings that make this one easier or richer, each with the reason. One can do without them |
| `atoms` | The statements it shows, at most nine |
| `shows` | The other atoms it shows: `terms`, `proofs` (chosen for teaching), `examples`, `refutes`, `compares` |
| `leaves` | Statements that belong here and that the page passes over, each with the reason |
| `leads` | Where it leads, and what the reader sees differently from there |

`exists` names the finished reading, `joins` the inquiries that a bridge connects, `missing` the atoms still to be written, and `note` what the writer of the page must watch: a step the chosen proof takes for granted, a part to leave out, a witness simpler than the one in the atom.

## The order

The order stands on the readings. An inquiry as a whole waits for nothing, so one late theorem no longer holds up a beginner's page.

- In a designed inquiry the order is written by hand, with a reason for every link.
- For the rest, `order.yaml` holds an order traced from the proofs. A link is kept when at least a quarter of the statements proved in a reading use something from the other. The reason names one of them. 47 links are left out because they would close a circle. `python3 tools/levels.py --why <inquiry>/<reading>` shows every link that the proofs give, the weak ones too.
- The traced order knows only which statement uses which. It does not know definitions, and it does not know what is easy. Read it as a first draft for the person who designs the inquiry.

A statement may stand in several readings. Its home is the first reading on a spine that lists it, then the first tangent, then the first bridge. The others borrow it.

## The trees

| Tree | Treatises | Inquiries | Readings | Atoms to write |
|---|---:|---:|---:|---:|
| [Groups](pages/groups.md) | 14 | 61 | 290 | 42 |
| [Linear algebra](pages/linear.md) | 7 | 25 | 67 | 13 |
| [Rings](pages/rings.md) | 6 | 27 | 98 | 14 |
| [Fields](pages/fields.md) | 5 | 14 | 48 | 13 |
| [Algebras](pages/algebra.md) | 5 | 18 | 44 | 20 |
| [Category theory](pages/categories.md) | 5 | 18 | 55 | 8 |
| [Logic and sets](pages/logic.md) | 4 | 19 | 54 | 11 |
| [Topology](pages/topology.md) | 4 | 25 | 82 | 15 |
| [Geometry](pages/geometry.md) | 5 | 23 | 77 | 12 |
| [Analysis](pages/analysis.md) | 7 | 37 | 121 | 8 |
| [Numbers](pages/numbers.md) | 6 | 27 | 87 | 9 |
| [Combinatorics](pages/combinatorics.md) | 5 | 22 | 65 | 2 |
| [Probability](pages/probability.md) | 4 | 18 | 56 | 1 |
| [Dynamics](pages/dynamics.md) | 3 | 13 | 28 | 9 |
| [Computation](pages/computation.md) | 3 | 10 | 26 | 7 |
| [Mathematics of nature](pages/physics.md) | 11 | 73 | 229 | 226 |

## How the levels worked on one another

The first draft went from the atoms upwards. Then each level was used to correct the ones beside it.

- **Atoms to readings.** The proofs say what each statement needs. Small lemmas went to the reading that uses them, and 47 readings were added for statements that no reading had asked for.
- **Readings to inquiries.** The needs of the readings, added up, gave the first order of the inquiries. Eleven treatises were put in another order by it. *What does the index of a subgroup control?* now follows the actions on cosets, and ruler and compass follow the adjoining of a root.
- **Inquiries to readings.** Where two inquiries need each other, neither can simply come first. That is why the order now stands on the readings. Cyclic groups and the way subgroups sit together are the clearest case, and their authors should plan them as a pair.
- **Treatises to inquiries.** Three questions stand in a treatise with no reading, because the subject is incomplete without them: Ore's fractions, undecidable problems of ordinary mathematics, and small divisors.
- **Trees to readings.** Groups, rings and algebra all leaned on facts about ordered sets that had been filed under counting. They became an inquiry of their own in logic, *What can be said when things are only compared?*
- **Arcs to readings.** Following one idea through several trees showed the same theorem in several places. Twelve bridge readings come from that, among them *How many theorems is one contraction?* and *What is the same in every Fourier transform?*
- **Every level to the atoms.** A reading, an inquiry or a treatise that could not answer its own question named the atom it lacked. Each was then searched for in the catalogue, and eleven were struck off because the library held them. Others were narrowed to the part that is missing.

## The order of building

The owner chose on 24 December to complete the inquiries that already hold readings before new fields are opened. Whole inquiries show whether the form works, and its mistakes are cheap to correct while there are 90 readings. After that the sizes follow the ruling that work grows three to five times after each success.

| Iteration | Adds | Readings in all | Atoms it needs first |
|---|---|---:|---:|
| 1 | The seven readings already proposed | 7 | 0 |
| 2 | The fifteen inquiries that already hold readings, complete. 40 of the 90 readings are written, 22 of them in the old form | 90 | 3 |
| 3 | The first arc from end to end, with inquiries on pieces and averages | 135 | 6 |
| 4 | The rest of seventeen treatises, the first level 3 units | 319 | 20 |
| 5 and later | Everything else | 1,214 | 159 |

The seven readings of iteration 1 belong to inquiries that iteration 2 completes, and are counted there. Iterations 3 and later are outlines, and will be drawn again when iteration 2 has been studied.

## What to check before building

1. **Lattices and reduction.** The ticket for these atoms (#1004) was set aside, so its draft branch was not used. Three atoms are listed as still to be written in its place: the reduced basis of Lenstra, Lenstra and Lovász, Minkowski's second theorem, and Babai's nearest plane. If the ticket is taken up again, they come off the list.
2. **Theorems that would only be quoted.** Some entries on the list say "quoted" or "statement", for instance Carleson's theorem and Gromov's on polynomial growth. They assume that a reading may rest on a quoted theorem, which the course of our work leaves to the owner.
3. **The statements on the list.** Only their author has read them. Each needs a check before an atom is written from it.
4. **Twenty-five inquiries with a single reading.** They mark a place and are not yet inquiries. The tensor product and descent are the most urgent of these.

## What it rests on, and what it does not show

- The atoms were gathered from the integration branch and from every open pull request on 24 December 2026. 856 of the statements used were not yet on the integration branch when this was written. Run `python3 tools/levels.py` for the number today.
- 838 further statements are attached to a reading as `nearby`. A script put them there by their dependencies, and nobody has read the choice. 88 more are in [unplaced.txt](unplaced.txt); most are small steps inside other proofs.
- 109 inquiries of the atlas are [not reached here](not-covered.md). Nearly all wait for subjects the library does not hold.
- No reading was written and no atom was changed. By ruling R16 each new unit still needs its own certificate in Lean.

## Files

- `units/*.yaml`, one per tree, `designs/*.yaml`, one per designed inquiry, and `arcs.yaml` are the source.
- `order.yaml` is made from the proofs. Run `python3 tools/levels.py --order --write` after a reading has gained, lost or changed its atoms or its name.
- The web app reads the same files and no other plan. A designed inquiry stands in its garden, the rest under "The whole plan".
- `pages/` is made from them. Change the source, then run `python3 tools/levels.py --write`. The tool finds names used twice, links that lead nowhere, a circular order, a design that lacks part of the form or names an atom the library does not hold, and pages out of date.
