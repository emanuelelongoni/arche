# A whole Bachelor's and Master's in physics

**Status: 26 December 2026. Written by Opus 5.6 on the owner's request for a map of physics like the one of [mathematics](../../coverage/README.md). The choice of topics, the matching and the order are Opus 5.6's, which also checked them against the syllabuses once more. No other agent has reviewed them, no physicist has read them, and the owner has not ruled on them.**

## The answer

A degree in physics asks 109 things, 80 of them in the Bachelor's. Before this map 38 of them had some place in the plan, often only through their mathematics. Now 103 have one. Six have none, and the reasons are below. The place is an outline: **73 inquiries with 229 readings, of which five are written.** Ten of the inquiries were there before, 63 are new.

Three findings decide what to do next.

1. **Most of the first year waits for nothing.** Twelve inquiries, ten of them of the first year, can be written now, because the mathematics they use is written or designed. No third-year inquiry can.
2. **The order of the ideas is not the order of a timetable.** Quantum mechanics can begin from light and from the vibrating string, without more mechanics first. So light comes early here.
3. **Physics needs two things the library does not have:** a record for a law of nature, with the range in which it was tested, and a record for a measured number, with its error and its source. A theorem has neither.

[table.md](table.md) has a line for every topic, and one for every inquiry: what it assumes about nature, what one can do or look up, and what it waits for. It is made from the plan and can be made again:

```sh
python3 docs/proposals/physics/map/build.py --write
```

The questions of all readings, with the atoms they use and the statements still to be written, are in [the plan](../../levels/pages/physics.md).

## What was compared

| Department | Source | What was read |
|---|---|---|
| Cambridge (C) | [Undergraduate courses 2025–26](https://www.phy.cam.ac.uk/study/undergraduate/undergraduate-courses/), Parts IA to III | the description of every course; the detailed synopses were not open |
| MIT (M) | [Subject listing 8](https://catalog.mit.edu/subjects/8/), undergraduate and graduate | the descriptions of all subjects |
| Caltech (T) | [Catalogue 2026–27](https://www.catalog.caltech.edu/current/2026-27/department/Ph/) | the descriptions of the numbered courses |
| Oxford (O) | [Syllabus of the first three years](https://www.lmh.ox.ac.uk/sites/default/files/documents/2018-10/Physics%20Courses%20Syllabus.pdf), as a college posted it in 2018 | all of it. It is the most detailed of the four and the oldest. The fourth-year options are known by title only |

The Institute of Physics in London used to publish a core that every accredited degree must teach. Its [framework of 2022](https://www.iop.org/sites/default/files/2022-09/IOP-Degree-Accreditation-Framework-July-2022.pdf) says that this core is no longer in use, so there is no official list to compare with. Not compared: Zurich, Paris, Princeton, Pisa.

A topic is about what half a lecture course treats. It counts as Bachelor's if one of the four teaches it in its first three years, or, at MIT, to undergraduates. *Atoms* in the table counts mathematics that a topic can use. It never means that the physics is there.

## The course as eleven questions

| Treatise | It asks | Inquiries | Years |
|---|---|---:|---|
| Measuring motion | What is settled before a force is named, and what does a force decide? | 3 | 1 |
| Motion | What do moving things keep? | 4 | 1 to 3 |
| Waves and light | How does a push travel, and why does light behave like one? | 3 | 1, 2 |
| Charges and fields | What fills the space between two charges? | 6 | 1 to 3 |
| Space and time | What follows if light has one speed for everyone, and all bodies fall alike? | 7 | 1 to 4 |
| Small things | What can be known of things that one cannot follow? | 13 | 2 to 4 |
| Large numbers of things | What can be said when nobody can follow each part? | 7 | 1 to 4 |
| Water, rubber, copper, glass | Why do things made of the same few parts behave so differently? | 12 | 2 to 4 |
| Nuclei and particles | What is left when everything has been taken apart? | 6 | 3, 4 |
| Sky and Earth | What can be known of things nobody can put on a table? | 8 | 1 to 4 |
| How one knows | What stands between a measurement and a sentence? | 4 | 1, 2 |

The last one is not an appendix. It is the part of laboratory work that a page can teach: errors, noise, simulations, units.

The years mean: 14 inquiries for the first, 16 for the second, 29 for the third, 14 for the Master's.

## What each level is in physics

The owner ruled that each level has a form of its own. In physics the forms can lean on something mathematics does not have: the world answers.

| Level | In mathematics | In physics | First one to make |
|---|---|---|---|
| 0, page | A definition or a theorem | **A law**: what it says, how well and where it was tested, where it fails, what takes its place there. **A number**: its value, its error, who measured it, what would change if it were different | The law of the swing; the speed of light, which is no longer measured |
| 1, reading | One question, one argument | The same, with a prediction the reader makes first, a bench or a virtual lab, and the accounts at the end: assumed, follows, measured, on trust | written: `keys-on-a-string` |
| 2, inquiry | One thing carried through | **One phenomenon, seen at the start and explained at the end.** The reader records it, writes down a guess, and comes back to the same record with each reading. The guess stays visible | `interference`: the stripes of a compact disc |
| 3, treatise | One argument | **One picture of the world, until it breaks.** Each picture of light stays true as a limit of the next one | *Light*: rays, then waves, then fields, then grains |
| 4, subject | Its history, then its neighbours | **The map of the theories and their borders**: which numbers must be small for a theory to hold, and what lies across each border | *Mathematics of nature*, with the speed of light, Planck's constant and gravity as its three directions |
| 5, arc | One question through several subjects | **One equation through the whole of nature** | *The swing*: a key on a thread, a circuit, light in a box, an atom, a crystal, a field |
| 6, atlas | One question put to every subject | **How big, how heavy, how hot**: every inquiry at its place on a scale of powers of ten, with the force that wins there | after the second year |

The form of level 2 is being worked out in another thread for all subjects, and that of readings in a second one. What stands here is what physics needs of them: a place where the reader's own record is kept, and where the prediction comes before the answer.

## Three ways to go

| | What it does | For | Against |
|---|---|---|---|
| **By year** | All of the first year, then the second | Nothing ever waits; feels like a university | The higher levels come last, and a year of mechanics comes before anything surprising |
| **By strand** | One idea from the first year to the Master's, then the next | A treatise, an arc and an atlas page exist early | The third-year parts wait for mathematics that is not written |
| **One strand, then by year** | Finish mechanics, build the strand of light on all levels as a trial, then fill the years | The form of every level is tested before 200 readings depend on it | Charges and heat come later than at a university |

**We advise the third,** and will begin with it unless the owner says otherwise. It can be changed at any time.

## The course of action

| Step | What | Readings | What must be there first |
|---|---|---:|---|
| 1 | Finish mechanics: the readings left in `law-of-force`, `first-equations`, `flux`; then `how-sure`, because every experiment needs it | 9 and 4 | nothing |
| 2 | The two new records, law and number, with three examples each | – | a ruling on the schema |
| 3 | The strand of light: `rays`, `travelling`, `interference`, `old-fails`. With them the first virtual lab (`disc`), the first inquiry in the new form, the treatise *Light* and the arc *The swing* | 13 | `interference` waits for Fourier series |
| 4 | The rest of the first year: `turning`, `conserved`, `still-charges`, `currents`, `circuits`, `engines`, `relativity`, `how-far`, `who-decides-second` | 28 | nothing for six of them |
| 5 | The rest of the second year | 44 | the mathematics marked in the table: spectral theory, large deviations, chains |
| 6 | The third year | 91 | Fourier transform, compact groups, Brownian motion, manifolds |
| 7 | The Master's year | 41 | bundles, integrals with a large parameter, spins |

Each step ends with something the owner can judge, and the next one begins with what was learnt. Sizes grow after a success, not before.

For the threads on mathematics, the table lists which outline holds up most of physics. Two of them count double, because they stop whole strands: `fourier-series` with `fourier-transform`, and `spectral-ana`.

## The laboratory

The owner, on 26 December: *"we can create virtual labs. Sure, not the same thing as a real lab, but also not the same thing as a textbook."* The first version of this map treated the laboratory as something a page cannot give. That was too little. An inquiry can have three things, and the page names them apart:

| | The world answers | The reader's hands | The reader's decisions |
|---|---|---|---|
| **At home**: keys on a thread, a disc, a glass of milk | yes | yes | yes, but only small things |
| **Real data**: detectors, telescopes, old tables | yes | no | how to read them |
| **Virtual lab** | no | no | everything: what to measure, how often, what to distrust |

There is a fourth, for which chemistry found the name: a **calculation**. Where the subject is itself a computation, as in `believing-computers` or `about-to-change`, the screen is the real laboratory and not an imitation.

The virtual lab is what a textbook never offers and a real laboratory seldom has time for: planning badly, finding out, and doing it again.

**What makes it a laboratory and not an animation.** It keeps the five moves of the [design for labs](https://claude.ai/artifact/3oaAem5CYStzuiRKGiS6Tg): commit, work, record, go beyond, meet the world. To these physics adds:

1. **The instrument has faults that nobody mentions**: scatter, a zero that is off, a drift, a limit of what it can tell apart. They are drawn afresh for each reader. Finding them is the lab.
2. **The reader decides** what to measure and how often, within a budget. A bad plan gives a bad answer and no warning.
3. **The notebook forgets nothing.** A reading can be struck out with a reason. The result is written down with its error before anything is revealed.
4. **Then the case is opened**: the faults, the law that was put in, and what was left out.
5. **It ends with real data.** A virtual lab never tests nature, because it obeys the law it was given. It tests the plan. It can surprise its reader but never its maker, so whatever should surprise both has to come from real data. The page says so every time.

**Tried once, on paper.** [trials/disc_lab.py](trials/disc_lab.py) lets 4,000 calculated readers measure the tracks of a compact disc with an instrument that is slightly tilted and whose ruler begins in the wrong place. How often does the true value lie within twice the error they state?

| Plan | Contains the true value |
|---|---:|
| Ten readings of one spot, at one distance | 25 in 100 |
| One spot, ten distances | 71 in 100 |
| The spots on both sides, ten distances | 90 in 100 |

Without hidden faults it would be 92. So ten careful readings give a small error and a wrong answer, and a better plan, not a better instrument, repairs it. A lab is built only after such a trial.

[labs.txt](labs.txt) proposes 21 labs, from the first year to the Master's, and [the table](table.md#the-virtual-labs) has them with their hidden faults. They grow with the reader: in the first year the page says that there is a fault, in the second it does not, in the third the reader chooses the instrument.

**The project of the last year** needs no simulation. Detectors and telescopes publish their data, and a question put to these can have an answer that nobody knows yet. That is a real project, though without a supervisor.

The Institute of Physics [accepts](https://www.iop.org/sites/default/files/2022-09/IOP-Degree-Accreditation-Framework-July-2022.pdf) "remote or virtual experiments" in support of practical skills, and would not normally expect them to be all of a student's laboratory work. We take the same view.

## How it will be checked

- **A consequence** is mathematics: a Lean certificate, or an entry on the list of what still needs one.
- **A number** comes from a program in the repository that keeps the units, and is compared with a published value.
- **A sentence about nature** has a source that was opened, or is marked as on trust.
- **An experiment** is calculated before it is recommended, as now. That is not enough: somebody has to do it once, with a photograph and the numbers, before a page may say what comes out. No agent can. Where nobody has done it, real data take its place. So far none of the experiments has been done by anyone, and the pages say so.
- **A virtual lab** is tried by a script first, as above: a careful plan must contain the true value about as often as it claims, and the careless one must fail. Its calculation is compared with an exact solution.
- **An open question** is named as open: what a measurement is, what dark matter is, whether the equations of a sticky fluid always have smooth solutions. Archē gives the positions and does not rule.

## What is left out

- **For now:** turning black holes and the theorems on singularities, small electronic systems, disorder and glasses, accelerators and detectors, medical physics, inflation, nuclear reactors.
- **Strings and supersymmetry:** no measurement supports them so far. An inquiry could ask why they are studied nevertheless.
- **What a page cannot give:** a hand that learns to align a beam, the smell of a burnt resistor, a supervisor who asks why. Virtual labs give the planning and the doubt, not the hands. A reader of all this would know the ideas of the degree and would not have the degree.

## Where it meets the other maps

- **Chemistry** uses the same kind of virtual lab, agreed on 26 December. It has many-electron atoms and the periodic table, bonds, molecular spectra, mixtures, rates, colloids. Physics has the principles both use: states, hydrogen, exchange, approximation, the laws of heat, bands. This was agreed with that thread.
- **Philosophy** shares three questions: what a measurement is (`everyday-world`), where the direction of time comes from (`gas-forget`, `heat`), whether geometry is a fact or an agreement (`falling-geometry`).
- **Mathematics:** `action` waits for `best-function`, which is still an outline. This course will write it if it is free then.

## What the review changed

The map was read against the four syllabuses a second time, topic by topic, and every statement marked as missing was searched for in the library.

- Seven topics had been forgotten and were added: statics, interacting gases, disorder, electrons in a strong field, the physics of energy, the history of physics and its philosophy. So were three readings: a magnet and the colours of a flame, the condensing of a gas, light that comes in grains.
- Some course numbers stood at the wrong topic. MIT's 8.08 is now a course on chance and motion, no longer on quantum gases, and Caltech's Ph 135 is about bands and topology, not superconductors.
- Seven statements called missing are in the library under other names, among them the sum over pairings (`prob.gaussian.wick`), the addition of angular momenta (`ring.lie.clebsch-gordan`) and the theorem on sampling a signal (`ana.transform.sampling`). The search went by words, so there may be more. Search again before writing.
- About twenty-five sentences claimed too much and were corrected in the outline. Example: two levels *can* be turned over completely by light for a moment; what light alone cannot do is to hold more than half of the atoms above.
