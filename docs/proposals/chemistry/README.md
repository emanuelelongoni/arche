# A whole degree in chemistry, and how Archē could hold it

**Status: 26 December 2026. Written by Opus 5.6 on the owner's request of 26 December for a map of an honours Bachelor's and a Master's degree in chemistry, and for a course of action across the levels. The choice of inquiries, their order and the method are Opus 5.6's. It checked the map against the syllabuses itself; nobody else has reviewed it, and the owner has not ruled on it. No atom and no reading of chemistry exists yet.**

## The answer

The degree comes to **12 treatises, 100 inquiries and about 417 readings**: 72 inquiries for a Bachelor's degree and 28 for a Master's. [map.md](map.md) has them all, with what each needs, what the reader does in it, and which course teaches it. In number of readings that is a little under a quarter of the whole present plan, which names 1,828.

Three things follow from the map.

1. **Archē can hold the lectures of a chemistry degree. It cannot hold the laboratory**, which is a large part of any such degree. The pages must say so.
2. **The levels can stay as they are.** What must change is what counts as support for a sentence, because most of chemistry is not proved and never will be.
3. **The first inquiry should be `count-isomers`**: how the shape of a molecule was known before anybody could see one. It rests on orbit counting, which Archē already teaches, and it shows in five pages what counting can decide and what it cannot.

## What was compared

| Source | What was read | Used as |
|---|---|---|
| Cambridge, [course guides 2026–27](https://teaching.ch.cam.ac.uk/course-guides) for Parts IA, IB, II and III | The synopsis of every lecture course | The backbone: 65 courses, codes C |
| MIT, [subject listing 5](https://catalog.mit.edu/subjects/5/) | The descriptions of the undergraduate and graduate subjects; seminars, thesis work and policy subjects left out | Second opinion, codes M |
| Imperial, [MSci Chemistry](https://www.imperial.ac.uk/study/courses/undergraduate/chemistry-msci/) | The one-sentence description of each module | Analysis, nanomaterials, membranes, sustainability, codes I |
| QAA, [Subject Benchmark Statement for Chemistry, 2022](https://www.qaa.ac.uk/quality-code/subject-benchmark-statements/chemistry) | Section 3: what every British graduate must be able to do | Check that nothing expected is missing, codes Q |
| ETH Zurich, [course catalogue](https://www.vvz.ethz.ch/) | Some titles, and the content of Analytical Chemistry I | A look only, not counted |

**Oxford is missing.** Its department says that the course is under review and publishes no syllabus that we could open. Older handbooks circulate elsewhere and were not used.

Every course in the list is carried by at least one inquiry, or stands in [left-out.txt](left-out.txt) with the reason. `build.py` checks this. It cannot check that an inquiry does justice to its course: a course of twelve lectures and an inquiry of four readings are not the same size.

## Why chemistry cannot be written like mathematics

A chemist who says "the mechanism is this" means: this is the only account left standing. That is knowledge, but it is not a theorem. So each sentence about nature carries the kind of support it has. Seven kinds come from [the physics course](../physics/README.md) (*follows, measured, calculated, estimated, reported, on trust, assumed*), so that both sciences read alike. Chemistry needs three more.

| Word on the page | What stands behind it | Who can check it |
|---|---|---|
| *Balanced* | Atoms, charge and electrons are all accounted for, and every arrow starts where there is a pair to move | A program. It says that a mechanism is possible on paper, never that it happens |
| *Only one* | A program listed every molecule that the formula allows, and the clues leave one | A program. The key of such a question is certain, within the kinds of molecule listed |
| *Inferred* | The best account of the evidence. The page names the rivals, the experiment that removed each, and those that nobody has removed | A reader who knows the field |

Two of them were tried in [trials/keys_and_arrows.py](trials/keys_and_arrows.py) and work on small cases. For C₄H₈O the program finds 26 ways to join the atoms; two clues leave one. It also refuses a substitution in which an arrow was forgotten, because carbon would then have ten electrons round it.

Lean still has a place, in the parts that are mathematics: symmetry, equilibrium, rates, networks of reactions, statistical mechanics. Others have begun. [Bobbin and others](https://doi.org/10.1039/D3DD00077J) (2024) wrote the adsorption laws of Langmuir and of Brunauer, Emmett and Teller in Lean, and report that doing so brought out conditions the original papers had not stated. [A paper of December 2026](https://arxiv.org/abs/2612.13307) reports a Lean proof of the deficiency zero theorem, which `networks` needs. We read the abstracts and some passages of both and have not built either.

## The twelve treatises

They follow questions. The usual division into inorganic, organic and physical chemistry is left aside, because the first year at Cambridge already cuts across it.

| Treatise | Its argument in one sentence |
|---|---|
| Shapes nobody could see | Weighing and counting fix far more of a molecule than one would think, and then stop at a definite point |
| Where the electrons are | One equation holds all of this, and everything lies in how one avoids solving it |
| What light tells | An instrument gives lines, and a structure is what remains when every rival has been excluded |
| Which way, and how far | Where a change ends does not depend on its path |
| How fast, and by which way | How fast it goes does, and yet speed alone never proves a path |
| How molecules change | A few moves of electrons explain thousands of reactions, as long as one can say how one knows |
| How a molecule is planned | Making is a search done backwards |
| The whole table | What carbon does is the exception |
| Matter by the handful | Very many molecules do what no single one can |
| The chemistry of living things | Life uses the same laws, with many weak bonds in place of a few strong ones |
| The chemistry of a planet | Here nothing can be repeated, so every argument is an account of what went in and out |
| Chemistry in a machine | A simulation has its own errors, and they can be found |

## What a page cannot give

- **Hands.** Every university compared gives the laboratory a place of its own, and the benchmark statement asks for safe work, purification and measurement. A bench on the screen can teach how to plan an experiment and read its result. It does not teach the experiment. Archē should never say that it replaces a degree.
- **Smell, colour, surprise.** Photographs and films made by others help, where their licence allows it.
- **Judgement about danger.** The rules below are strict for that reason.

### Rules for safety

1. An experiment for home uses food and household objects, no flame, no mixing of cleaning products, and no electrolysis of salt water, which can give off chlorine.
2. It is calculated before it is recommended, and the page says whether anyone has done it.
3. Synthesis is taught as logic. A page gives no quantities, temperatures or procedures, except those of a harmless home experiment.
4. No page plans a route to an explosive, a chemical weapon, a poison or a controlled drug, not even as an exercise. `dose`, `ozone` and `medicines` explain how things act, not how to obtain them.

## The course of action, level by level

| Level | In chemistry | What to do |
|---|---|---|
| 0, atom | Definitions, laws with their conditions, and theorems, as now, under the prefix `chem`. Four further records: a **measured value** (number, error, conditions, source), a **reaction** (what goes in and comes out, the arrows, the evidence), a **method** (what an instrument sees and what escapes it) and a **model** (what it assumes, where it fails) | Write the first records as plain files beside the first inquiry. Fix a form for them only after two inquiries have used it |
| 1, reading | One question, with a bench where there is something to turn, count or fit | Five readings of `count-isomers` first |
| 2, inquiry | One question carried through | Wait for the new form of inquiries that the thread "Rework inquiries to be world-class" is testing, and use it from the start |
| 3, treatise | One argument, as in the table above | *Shapes nobody could see* first, when its five inquiries are written |
| 4, subject | Its history, told on one object | Benzene is a candidate: formula, ring, equal bonds, orbitals, picture. Each date is to be read in its source |
| 5, arc | One question through several subjects | Three that chemistry opens, below |
| 6, atlas | One question put to every subject | "How do you know?" Chemistry's answer, by removing rivals, stands between proof and testimony |

The three arcs:

- **Counting what one cannot see**: orbits of a group, isomers, the seventeen patterns of the plane, crystals.
- **One list of numbers**: the eigenvalues of a drum, a graph, a molecule, a metal.
- **The average of a crowd**: the law of large numbers, the Boltzmann distribution, an equilibrium predicted from a spectrum.

### A different scheme?

Two were considered. *A course in the order of a university* would be quick to compare with a degree, but it would repeat the divisions that the readings want to cross; the table "Course by course" in [map.md](map.md) gives that view without building it. *A library of reactions and substances* would grow without end, and PubChem and the textbooks do it better. So the levels stay.

### The order of work

| Step | What | Readings | Waits for |
|---|---|---:|---|
| 1 | `count-isomers`, complete, with its bench | 5 | the owner's yes |
| 2 | The other inquiries that need no physics: `proportions`, `drawings`, `handed`, `turning`, `weighing`, `rate-laws`, `steps`, `all-molecules` | 32 | the owner's judgement of step 1 |
| 3 | The core of a first year: `escaping`, `how-far`, `sour`, `cells`, `periodic`, `clamped`, `bond`, `hueckel`, `arrows`, `carbonyl`, `leaving`, `rich-carbon` | 47 | `engines`, `shapes-of-atoms`, `spin`, `same-things`, `nearly`, `wave-in-box` in physics |
| 4 | The rest of the Bachelor's degree, treatise by treatise | 225 | light and crowds in physics |
| 5 | The rest of the Master's degree (`all-molecules` is in step 2) | 108 | step 4 |

Steps 1 and 2 can be done while physics writes what step 3 needs. The steps grow about as fast as [the course of our work](../course-of-work.md) allows, except for step 3, which is kept small on purpose. In step 3, `sour`, `arrows`, `carbonyl` and `leaving` ask for no physics themselves and wait only for other chemistry.

## The first inquiry: `count-isomers`

*How was the shape of a molecule known before anybody could see one?*

By counting. If six places round a centre were the corners of a hexagon, a molecule with two of them changed would exist in three forms; at the corners of an octahedron, in two. So the number of substances in the bottles says something about a shape that nobody has seen. This is orbit counting, which Archē teaches in [`orbit-counting`](../levels/designs/orbit-counting.yaml).

| Reading | Its question | What it finds |
|---|---|---|
| 1 | How many ways are there to change two places of six? | Three for benzene. A third equal change then gives one, two or three products, which tells the three apart. This is the method of Körner |
| 2 | Which shapes pass the same test? | A triangular prism passes it as well as the hexagon, and it passes every test of this kind |
| 3 | Why must carbon reach out of the plane? | Two equal pairs round a square give two substances, round a tetrahedron one. Four different neighbours give a left and a right |
| 4 | What did Werner conclude for six neighbours of a metal? | Two forms and not three. But a missing third may only be a third that nobody has made |
| 5 | What settled it? | Three equal clamps give a left and a right form on the octahedron. On the hexagon and the prism they do not, if a clamp cannot reach across the longest distance |

The second reading is the reason to begin here. **The symmetries of the hexagon and of the prism, with mirror images counted once, are the same group acting in the same way on six places.** So no count of substances can ever tell them apart, however many are made. We checked this with [a program](trials/six_places.py) that renames the six places. Only telling left from right separates them: a prism with two equal changes would have four forms, two of them mirror images. The reader meets a limit of a method, exactly stated, and the experiment that goes past it.

Before writing, these must be read in the original or marked as *reported*: Körner in the *Gazzetta Chimica Italiana* 4 (1874), 305–446; Werner in the *Zeitschrift für anorganische Chemie* 3 (1893), 267–330; Werner and King in the *Berichte* 44 (1911), 1887–1898; Werner in the *Berichte* 47 (1914), 3087–3094. So far we have only seen them cited, the first in the Deutsche Biographie and the last two in [an essay of 2011](https://doi.org/10.1002/anie.201104477). Who proposed the prism, and who first answered it, is also still to be read. Körner's paper is in Italian and could suit a library visit, if no open copy is found.

## Common ground with physics

Agreed with the thread that writes physics on 26 December 2026. Neither writes what the other owns.

| Physics writes | Chemistry writes |
|---|---|
| Quantum mechanics in general, hydrogen, spin, identical particles, perturbation | Atoms with many electrons, the periodic table, bonds, orbitals, methods for molecules |
| Light and a two-level atom, lasers, scattering | Spectra of molecules, magnetic resonance, structures from diffraction |
| The laws of thermodynamics, Boltzmann, Bose and Fermi; two phases of one substance | Chemical potential, mixtures, equilibrium, cells; partition functions of molecules |
| Diffusion of a kicked grain, the pull of a random chain | Rates, transition states, colloids, polymers |
| The dual grid, bands, phonons | From bonds to bands, ions in solids, surfaces |
| Nuclei and decay, light and heat of the Earth | The chemistry of the atmosphere |

The names of the physics inquiries in [physics-inquiries.txt](physics-inquiries.txt) come from that thread and are not on this branch yet.

## Sources and rights

- **Course guides** are linked, never copied.
- **[OpenStax Chemistry 2e](https://openstax.org/books/chemistry-2e/pages/preface)** is under CC BY-NC-SA 4.0, and OpenCourseWare likewise. Our library is under Apache 2.0, so nothing from them may come in. Both are good to link for lectures and problems.
- **Structures**: the files of the [Protein Data Bank](https://wwpdb.org/about/usage-policies) are CC0. The Crystallography Open Database is said to be CC0 too; its site could not be opened from here, so read its terms first.
- **Measured values**: [NIST](https://www.nist.gov/open/license) claims copyright in its Standard Reference Data as a compilation. We would quote single values with their source and copy no table. This is our reading, not legal advice.
- **Spectra**: nmrshiftdb2 calls its licence open, without a name on its front page. Look it up before use.

## What the review changed

Reading the finished map against each synopsis added six inquiries: how a new phase begins (`first-seed`), what lies between a crystal and a liquid (`between`), molecular machines (`little-machines`), how living things build molecules (`grown`), poisons and safe limits (`dose`), and magnetic resonance with pulses (`pulses`), which five courses had shared with a single inquiry. It is the writer's own review. It does not count as an independent one.

## What to doubt

- The number of readings is an estimate by feel, three to five for an inquiry. The plan for mathematics grew when its inquiries were designed, and this one will too.
- Synthesis and biology are thin. Cambridge gives them more lectures than this map gives them readings, on purpose: they hold many facts and few arguments that a page can carry alone.
- Some topics inside the courses have no clear home yet: how a spectrometer or a laser is built, nuclear fuel and its waste, the making of ceramics and other solids, electronic devices beyond the band gap, and the engineering side of synthetic biology. A design should say whether it takes them in.
- The order in `needs` was set by hand, and it is what a reader needs at first. A design will correct it.
- Chemistry has no expert among its readers here yet. *Inferred* sentences most need one, and neither Lean nor a second model replaces that.

## For the owner

1. Shall `count-isomers` be designed and written as the first inquiry?
2. Are the three new kinds of support right: *balanced*, *only one*, *inferred*?
3. Do the rules for safety go far enough?

## Files

`inquiries.txt` is the source, `courses.txt` the courses, `left-out.txt` the exceptions. After a change run `python3 docs/proposals/chemistry/build.py --write`. It finds a course that nobody carries, a circle in the order, a Bachelor's inquiry that needs a Master's one, and a name that does not exist. The inquiries are not in `../levels` yet, so they do not show in the garden; they go there once the owner has agreed.
