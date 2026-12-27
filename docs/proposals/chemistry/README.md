# A whole degree in chemistry, and how Archē could hold it

**Status: 26 December 2026. Written by Opus 5.6 on the owner's request of 26 December for a map of an honours Bachelor's and a Master's degree in chemistry, and for a course of action across the levels. The choice of inquiries, their order and the method are Opus 5.6's. It checked the map against the syllabuses itself; nobody else has reviewed it, and the owner has not ruled on it. The virtual labs were added later the same evening, on the owner's word that a world-class platform can build them. That night the owner chose `count-isomers` as the first inquiry, and Opus 5.6 wrote it: 25 atoms, five readings and one lab. Its mathematics (proofs, solutions, drills and the claims in the prose) has had Lean certificates by GPT-6.3 Astra since 27 December, each for the scope it states. The texts and their statements about chemistry have not been independently reviewed.**

## The answer

The degree comes to **12 treatises, 100 inquiries and about 417 readings**: 72 inquiries for a Bachelor's degree and 28 for a Master's. [map.md](map.md) has them all, with what each needs, what the reader does in it, and which course teaches it. In number of readings that is a little under a quarter of the whole present plan, which names 1,828.

Three things follow from the map.

1. **Archē can hold the lectures of a chemistry degree, and more of its laboratory than a textbook can.** 22 labs are planned, inside the inquiries. They reach 12 of the 17 practical skills that the Royal Society of Chemistry calls essential, six of them for the most part. The other five need hands or other people.
2. **The levels can stay as they are.** What must change is what counts as support for a sentence, because most of chemistry is not proved and never will be.
3. **The first inquiry is `count-isomers`**: how the shape of a molecule was known before anybody could see one. It rests on orbit counting, which Archē already teaches, and it shows in five pages what counting can decide and what it cannot.

## What was compared

| Source | What was read | Used as |
|---|---|---|
| Cambridge, [course guides 2026–27](https://teaching.ch.cam.ac.uk/course-guides) for Parts IA, IB, II and III | The synopsis of every lecture course | The backbone: 65 courses, codes C |
| MIT, [subject listing 5](https://catalog.mit.edu/subjects/5/) | The descriptions of the undergraduate and graduate subjects; seminars, thesis work and policy subjects left out | Second opinion, codes M |
| Imperial, [MSci Chemistry](https://www.imperial.ac.uk/study/courses/undergraduate/chemistry-msci/) | The one-sentence description of each module | Analysis, nanomaterials, membranes, sustainability, codes I |
| QAA, [Subject Benchmark Statement for Chemistry, 2022](https://www.qaa.ac.uk/quality-code/subject-benchmark-statements/chemistry) | Section 3: what every British graduate must be able to do | Check that nothing expected is missing, codes Q |
| Royal Society of Chemistry, [Accreditation of degree programmes, 2026](https://www.rsc.org/getContentAsset/6f31fbff-f4a7-4af6-ae6c-194590ae438b/f4c91d86-ac3e-4675-bdf3-f8325ded9710/accreditation-of-degree-programmes.pdf?language=en) | Requirement 6 and appendix 1, on practical skills | What a laboratory must teach, codes S |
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

## The laboratory

A virtual lab is not a real laboratory, and it is not a textbook either. A textbook shows an experiment that worked. In a virtual lab the reader plans one, and it can fail. [map.md](map.md) lists the 22 labs, each inside a reading of its inquiry, so the count of readings does not change. The work of building them comes on top of it.

### Four things, named apart

| Name on the page | What answers the reader | What it can teach |
|---|---|---|
| **At home** | Nature | Little, but at first hand |
| **Real data** | Nature, through an instrument that somebody else used | To read what really came out. Only here can something surprise the people who wrote the page too |
| **Calculation** | The calculation | The craft itself. Whoever computes an orbital or simulates a liquid works at a screen in a real laboratory too, and Cambridge gives such exercises places in its practical course |
| **Virtual lab** | A law that we put in, behind an instrument with faults | To plan, measure, doubt and decide. It never tests nature |

### The form of a virtual lab

Agreed with the thread that writes physics on 26 December 2026, on the ground of the earlier design for labs.

1. The instrument has faults that are not announced: scatter, a zero that is off, drift. They are drawn anew for each reader.
2. The reader chooses what to measure, where and how often, within a budget. A bad plan gives a bad answer and no error message.
3. The notebook keeps every measurement. A line can be struck out with a reason, never deleted. The result and its uncertainty are written down before anything is revealed.
4. Then the case is opened: the faults, the law that was put in, and what was left out.
5. It ends with real data, wherever we have the right to show them.
6. Before a lab is built, a program plays many readers. A careful plan must hold the true value about as often as it claims, and the obvious careless plan must fail.

### The first lab

*The three bottles* belongs to `count-isomers`. Each of three bottles holds one of the three molecules with two places of six changed. The reader changes a third place in each, separates the products and has to say which bottle is which. A product that makes up a small share can be overlooked.

[A program](trials/bottles.py) played it 20,000 times for each of nine settings. A hasty reader takes a single bottle that gave two products for the pair of neighbours. That is wrong in 0 to 41 of 100 cases, depending on how uneven the shares are and how small a share can be seen. A careful reader compares the products of all three bottles and uses only what was found. This reader is never wrong, but in up to 71 of 100 cases must answer "not yet" and separate more finely. So the lab teaches what the inquiry later needs against Werner: **what was found counts, and what is missing may only have been missed.** The shares are invented, and the program supposes that the reader never takes an impurity for a product.

The bench now stands in the first reading ([its model](../../../web/components/study/motion/bottle-case.ts), [its test](../../../web/tests/unit/bottles.test.ts)). It has a budget of 14 portions, three ways to separate, a thermometer whose zero is off, and a test by melting two samples mixed. With one careful separation for each bottle, a reader who takes the numbers as final names at least one bottle wrongly in 38 of 100 cases. One who uses only what was found is never wrong, and in 35 of 100 cases the answer is "not yet".

### What a screen does not reach

- **Hands.** Putting glassware together, handling substances, running a reaction and stopping it, and working beside other people. The Royal Society of Chemistry asks for at least 300 hours in the laboratory for an accredited degree. Archē should not count its labs towards them, and should never say that it replaces a degree.
- **Synthesis**, for a second reason: the rules below allow no procedures. The labs on making use invented substances with letters for names.
- **What studies say.** [A review of 56 comparisons](https://consensus.app/papers/details/w:9207e8cd-43ef-4887-8640-bd91a631b0cd/?utm_source=claude_desktop) (Brinson, 2015) found results equal or better without a real laboratory in 89 % of them, but nearly all tested knowledge, and only 9 % used a practical exam. [A small study of 2026](https://consensus.app/papers/details/w:3e673f4a-95ea-4869-a8d3-06d585808133/?utm_source=claude_desktop) in physiology found that skill of the hand carried over less well than analysis. We read only the abstracts.

### Rules for safety

1. An experiment for home uses food and household objects, no flame, no mixing of cleaning products, and no electrolysis of salt water, which can give off chlorine.
2. It is calculated before it is recommended, and the page says whether anyone has done it.
3. Synthesis is taught as logic. A page gives no quantities, temperatures or procedures, except those of a harmless home experiment.
4. No page plans a route to an explosive, a chemical weapon, a poison or a controlled drug, not even as an exercise. `dose`, `ozone` and `medicines` explain how things act, not how to obtain them.

5. A virtual lab for making or purifying names its substances with letters. It does not accept a target that the reader types in.

## The course of action, level by level

| Level | In chemistry | What to do |
|---|---|---|
| 0, atom | Definitions, laws with their conditions, and theorems, as now, under the prefix `chem`. Four further records: a **measured value** (number, error, conditions, source), a **reaction** (what goes in and comes out, the arrows, the evidence), a **method** (what an instrument sees and what escapes it) and a **model** (what it assumes, where it fails) | Write the first records as plain files beside the first inquiry. Fix a form for them only after two inquiries have used it |
| 1, reading | One question, with a lab where a decision is to be learned, not beside every theorem | Five readings of `count-isomers` first, with *The three bottles* |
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
| 1 | `count-isomers`, complete, with its lab: written on 26 December 2026, its mathematics certified in Lean on 27 December | 5 | review of the texts, and the owner's judgement |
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
| 1 | How many ways are there to change two places of six? | Three for benzene. A third change then gives two, three or one products from them, which tells the three apart. This is the method of Körner. The lab stands here |
| 2 | Which shapes pass the same test? | A triangular prism passes it as well as the hexagon, and it passes every test of this kind |
| 3 | Why must carbon reach out of the plane? | Two equal pairs round a square give two substances, round a tetrahedron one. Four different neighbours give a left and a right |
| 4 | What did Werner conclude for six neighbours of a metal? | Two forms and not three. If there are exactly two, the shape must be a regular octahedron. But a missing third may only be a third that nobody has made |
| 5 | What settled it? | Three equal clamps give a left and a right form on the octahedron. On the hexagon and the prism they do not, if a clamp cannot reach across the longest distance |

The second reading is the reason to begin here. **The symmetries of the hexagon and of the prism, with mirror images counted once, are the same group acting in the same way on six places.** So no count of substances can ever tell them apart, however many are made. We checked this with [a program](trials/six_places.py) that renames the six places. Only telling left from right separates them: a prism with two equal changes would have four forms, two of them mirror images. The reader meets a limit of a method, exactly stated, and the experiment that goes past it.

**What the originals changed.** Read on 26 December 2026: Körner 1874 (in the reprint of 1910), Ladenburg 1876, van 't Hoff in the edition of 1891, Werner 1893, his book of 1911, and his papers in the *Berichte* of 1911 and 1912. The links stand in the readings.

- Körner's words *ortho*, *meta* and *para* name other pairs than today, so older accounts are easily misread. He knew that the hexagon was only a projection, and says so in a footnote.
- From one bottle nitric acid gave him two products, not three. He reached the third by a detour and joined it to its bottle by going backwards.
- Werner's first separation of 1911 has two clamps and two single groups. It excludes a flat shape, but a prism could be handed in the same way. Only the three clamps of the paper received in December 1911 exclude the prism, and not a stretched octahedron. This is our calculation ([trials/shapes.py](trials/shapes.py)).
- The theorem that exactly two forms force a regular octahedron goes beyond what Werner claims. We have not searched the literature for it.

Only cited, and marked *reported* on the page: Lonsdale 1928 and 1929, Katz and Acton 1973, Saito and others 1955, Eisenberg and Ibers 1965.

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

- **Virtual labs of others**: [ChemCollective](https://chemcollective.org/) is under CC BY-NC-ND 3.0, so it can be linked but neither changed nor built in. PhET's present simulations are not for commercial use either. Our labs have to be our own.

## What the review changed

Reading the finished map against each synopsis added six inquiries: how a new phase begins (`first-seed`), what lies between a crystal and a liquid (`between`), molecular machines (`little-machines`), how living things build molecules (`grown`), poisons and safe limits (`dose`), and magnetic resonance with pulses (`pulses`), which five courses had shared with a single inquiry. It is the writer's own review. It does not count as an independent one.

## What to doubt

- The number of readings is an estimate by feel, three to five for an inquiry. The plan for mathematics grew when its inquiries were designed, and this one will too.
- Synthesis and biology are thin. Cambridge gives them more lectures than this map gives them readings, on purpose: they hold many facts and few arguments that a page can carry alone.
- Some topics inside the courses have no clear home yet: how a spectrometer or a laser is built, nuclear fuel and its waste, the making of ceramics and other solids, electronic devices beyond the band gap, and the engineering side of synthetic biology. A design should say whether it takes them in.
- The order in `needs` was set by hand, and it is what a reader needs at first. A design will correct it.
- How far a screen reaches in each skill is Opus 5.6's judgement, in [practice.txt](practice.txt). Which experiments Cambridge's students do is not in its guides, so the comparison of labs rests on MIT and the Royal Society of Chemistry.
- 22 labs are much work, each with its own model, test and look. Nobody should build the second before the owner has worked at the first.
- Chemistry has no expert among its readers here yet. *Inferred* sentences most need one, and neither Lean nor a second model replaces that.

## For the owner

1. Is `count-isomers`, as written, the kind of chemistry you want? The rest of the plan waits for this.
2. Are the three new kinds of support right: *balanced*, *only one*, *inferred*?
3. Do the rules for safety go far enough?
4. Is this the right form for a virtual lab?

## Files

`inquiries.txt` is the source, `courses.txt` the courses, `left-out.txt` the exceptions, `labs.txt` the labs, `practice.txt` what a practical course asks. After a change run `python3 docs/proposals/chemistry/build.py --write`. It finds a course that nobody carries, a circle in the order, a Bachelor's inquiry that needs a Master's one, a name that does not exist, and a practical skill that a screen could reach and no lab practises. Only `count-isomers` is in `../levels`. The others go there once the owner has agreed.
