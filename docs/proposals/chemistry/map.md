<!-- Made by build.py from the .txt files beside it. Do not edit. -->

# Chemistry, inquiry by inquiry

12 treatises, 100 inquiries, about 417 readings: 72 inquiries with 305 readings for a Bachelor's degree, 28 with 112 for a Master's. How to read it is in [README.md](README.md).

## Shapes nobody could see

What was known of molecules by weighing and counting, before any instrument showed one.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **Why do things combine in whole numbers?** `proportions` | BSc | 4 | measured, follows, reported | finds a formula from masses, and says what the masses alone leave open | – | `whole-numbers` | – | C-IA.5, M-5.111, I-1, Q-1 |
| **How was the shape of a molecule known before anybody could see one?** `count-isomers` | BSc | 5 | follows, calculated, only one, reported | builds the candidates, counts what each allows, and finds two shapes that no count can separate | `proportions` | `orbit-counting` | – | C-IB.B5, C-B8, I-1, Q-1 |
| **What does a structural formula say, and what does it leave out?** `drawings` | BSc | 4 | balanced, only one, inferred | reads and writes formulas; lists every molecule with a given formula | `proportions` | `graphs-first` | – | C-IA.1, M-5.111, I-1, Q-1, Q-8 |
| **How can a molecule differ from its mirror image?** `handed` | BSc | 4 | follows, balanced, measured, reported | names a centre, counts the stereoisomers, and finds the molecule for which the rule 2^n fails | `drawings`, `count-isomers` | `reflections`, `rotations` | – | C-IB.B2, C-IB.B3, M-5.12, I-1, Q-5 |
| **What shapes does one molecule take while nothing breaks?** `turning` | BSc | 3 | calculated, measured, inferred | puts chair and boat on a map of the ring, with paper or a program | `handed` | `rotations` | – | C-IB.B3, C-IB.B4, M-5.12 |

## Where the electrons are

Why atoms hold together, and how well this can be calculated.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **Why does the periodic table have its shape?** `periodic` | BSc | 5 | follows, calculated, measured, reported | predicts a property from its place, and meets the elements that disobey | `proportions` | – | `shapes-of-atoms`, `spin`, `same-things` | C-IA.5, C-IB.A1, M-5.03, M-5.111, I-1, Q-7 |
| **What is lost when the nuclei are held still?** `clamped` | BSc | 2 | follows, calculated | reads a potential energy curve, and finds where curves come too close | `periodic` | `perturb` | `nearly`, `wave-in-box` | C-A4, C-IB.A1, M-5.612 |
| **What holds two atoms together?** `bond` | BSc | 4 | follows, calculated, inferred | calculates the ion of hydrogen with one orbital on each nucleus and compares it with the measured bond | `clamped` | `best-function`, `spectral` | `nearly`, `spin`, `same-things` | C-IA.1, C-IB.A1, C-A6, M-5.612, I-1, I-2.1, Q-4, Q-8 |
| **What does the pattern of bonds alone know about a molecule?** `hueckel` | BSc | 4 | follows, calculated | finds the energies of rings and chains by hand, and says which prediction fails for cyclobutane | `bond`, `drawings` | `spectral`, `graphs-first`, `positive-matrices`, `matching-c` | – | C-IB.A3, C-A6, C-A4, M-5.612, Q-8 |
| **What does symmetry settle before any calculation?** `symmetric-molecules` | BSc | 5 | follows, calculated | finds the point group, reduces a representation, draws the orbitals of water and ammonia | `bond`, `count-isomers` | `characters`, `complete-reducibility` | – | C-IB.A3, C-B8, C-A6, M-5.04, I-2.1 |
| **Why is water bent?** `bent` | BSc | 3 | calculated, inferred, measured | sets the rule of repelling pairs against orbitals, and finds a case where they disagree | `symmetric-molecules` | – | – | C-IA.1, C-B5, M-5.03, I-1 |
| **How far does one get if each electron sees only the average of the others?** `one-by-one` | BSc | 4 | follows, calculated | runs a small self-consistent calculation and explains why the energy stays too high | `bond` | `grassmann`, `best-function`, `numerics` | `same-things`, `nearly` | C-B10, C-A4, C-M10, M-5.613, Q-11 |
| **What is missing when electrons avoid each other?** `correlated` | MSc | 5 | follows, calculated | shows that a truncated method fails for two far molecules, with two hydrogen molecules | `one-by-one` | `tensors`, `sparse` | `nearly` | C-B10, C-M10, M-5.73 |
| **Can the density stand for the whole wave?** `density` | MSc | 4 | follows, calculated, inferred | follows the proof of Hohenberg and Kohn, and says exactly what it does not give | `one-by-one` | `optimise`, `dual` | – | C-A4, C-M10 |
| **What would a quantum computer do for a molecule?** `on-qubits` | MSc | 2 | follows, calculated | writes the hydrogen molecule on two qubits and finds its energy | `correlated` | `quantum-comp` | `measurement` | C-M10 |

## What light tells

How an instrument's line becomes a sentence about a molecule, and what the sentence is worth.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **How long is a bond that nobody has touched?** `turning-lines` | BSc | 3 | follows, measured, calculated | gets a bond length from a published microwave spectrum, with its error | `bond` | `rotations` | `shapes-of-atoms`, `atom-and-light` | C-IB.A2, C-A3, M-5.611, Q-4 |
| **What does a molecule sound like?** `ringing` | BSc | 4 | follows, measured, calculated | counts the vibrations that infrared and Raman can see, and tells two shapes apart | `turning-lines`, `symmetric-molecules` | `spectral`, `characters` | `wave-in-box`, `travelling` | C-IA.1, C-IB.A2, C-IB.A3, C-A3, C-C7, M-5.611, I-1 |
| **Why are some lines missing?** `missing-lines` | BSc | 3 | follows, measured | decides from symmetry alone which transitions vanish | `ringing` | `characters` | `atom-and-light`, `nearly` | C-A3, C-B8, C-C7, M-5.74 |
| **What happens to a molecule that has swallowed light?** `glow` | BSc | 4 | follows, measured, inferred | follows a molecule down its levels, and finds yields from lifetimes | `missing-lines`, `clamped` | `first-equations` | `atom-and-light` | C-IB.A2, C-A3, M-5.612, M-5.43, M-5.74 |
| **What does a nucleus notice of its neighbours?** `spinning-nuclei` | BSc | 5 | follows, measured, calculated | predicts a coupled pattern exactly, then watches the simple rule fail as the shifts approach | `drawings` | `fourier-transform`, `exponential` | `spin` | C-IA.1, C-B2, C-C3, C-B6, M-5.46, M-5.55, M-5.83, I-1 |
| **What can one do to a nucleus with a pulse?** `pulses` | MSc | 4 | follows, calculated, measured | turns spins by hand, calculates an echo, and reads motion from the way a signal dies | `spinning-nuclei` | `rotations`, `exponential`, `fourier-transform` | `spin` | C-C3, M-5.83, M-5.55, M-5.46 |
| **When is a structure really determined?** `read-a-spectrum` | BSc | 5 | only one, measured, inferred | solves a structure from spectra; the page lists every rival and shows which clue removed it | `spinning-nuclei`, `ringing` | – | – | C-IA.1, C-B2, M-5.13, M-5.46, I-2.2, I-1, Q-6, Q-10 |
| **How does one find a structure when the detector loses half of it?** `half-the-truth` | BSc | 5 | follows, calculated, measured | rebuilds a small pattern from its intensities, and finds two patterns with the same ones | `proportions` | `fourier-transform`, `lattices`, `tilings` | `seeing-crystals`, `interference` | C-C6, M-5.069, M-5.067, M-5.78 |
| **How does one weigh a molecule, and separate it from the rest?** `weighing` | BSc | 4 | follows, measured, calculated | reads isotope patterns; predicts how two bands on a column separate | `proportions` | `statistics`, `walks` | – | I-2.2, I-1, Q-6, Q-10, M-5.13 |
| **When may one believe that something is there?** `trust-a-number` | BSc | 4 | follows, calculated, measured | makes a calibration line, a limit of detection, and finds the sample that spoils both | `weighing` | `statistics`, `straight-line`, `chance-as-answer` | `how-sure` | Q-9, Q-10, I-2.2 |
| **What does an unpaired electron show?** `paramagnet` | MSc | 3 | follows, measured, calculated | reads a hyperfine pattern and places the electron | `spinning-nuclei`, `metal-centre` | `tensors` | `spin` | M-5.068, C-M1 |

## Which way, and how far

What decides where a change ends, whatever its path.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What does matter flow towards?** `escaping` | BSc | 3 | follows, measured | finds the chemical potential as a slope, and why it evens out | `proportions` | `optimise` | `engines` | C-IA.3, M-5.601, M-5.602, I-2.3, Q-4 |
| **Where does a reaction stop?** `how-far` | BSc | 4 | follows, calculated, measured | calculates a composition and proves that there is only one; tests the rule of Le Chatelier where it misleads | `escaping` | `continuity`, `optimise` | `engines` | C-IA.3, M-5.602, M-5.111, I-1, Q-4 |
| **What does an acid do in water?** `sour` | BSc | 4 | follows, calculated, measured | calculates the pH of a mixture exactly and finds when the usual shortcut is wrong | `how-far` | `real-roots` | – | M-5.111, I-1, C-IA.2, Q-1 |
| **Why do some liquids mix, and why does distilling not always part them?** `mixed` | BSc | 5 | follows, calculated, measured | reads phase diagrams; derives the lever rule and the rule of phases | `escaping` | `optimise` | `about-to-change` | M-5.602, I-2.3, C-B7, Q-6 |
| **Can one predict an equilibrium from a spectrum?** `from-lines` | BSc | 4 | follows, calculated, measured | calculates an equilibrium constant from published levels and compares it with the measured one | `how-far`, `turning-lines`, `ringing` | `entropy` | `counting-states` | C-IB.A4, M-5.62, M-5.70 |
| **What do molecules that feel each other do together?** `not-ideal` | BSc | 5 | follows, calculated | derives the van der Waals gas from an average, and says what the average hides | `from-lines` | `spins`, `entropy`, `concentration` | `about-to-change`, `counting-states` | C-B7, M-5.70, M-5.62 |
| **How does a reaction push a current?** `cells` | BSc | 3 | follows, measured, calculated | predicts the voltage of a cell and its change with dilution | `how-far` | – | `engines` | C-IA.3, C-BX, C-C1, M-5.065 |
| **What does a crowd of ions hide?** `ions-in-water` | BSc | 3 | follows, calculated, measured | derives the limiting law and finds the concentration at which it gives out | `cells`, `not-ideal` | `two-ends` | `counting-states` | C-C1, M-5.70 |

## How fast, and by which way

What time shows about a path, and what it cannot show.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What does the speed of a reaction depend on?** `rate-laws` | BSc | 4 | follows, measured, calculated | fits two laws to the same data and designs the experiment that tells them apart | `proportions` | `first-equations`, `straight-line` | – | C-IA.4, M-5.602, I-1, Q-4 |
| **What can a rate say about steps that nobody sees?** `steps` | BSc | 5 | follows, calculated, inferred | derives a rate from a mechanism, and finds two mechanisms with one rate | `rate-laws` | `first-equations`, `thin-layers` | – | C-IA.4, C-B3, M-5.68, M-5.111 |
| **What does the plan of a network of reactions force?** `networks` | MSc | 5 | follows, calculated | decides from the plan alone that nothing can oscillate, then meets a network that does | `steps`, `how-far` | `positive-matrices`, `plane-flow`, `graphs-first` | – | M-5.68 |
| **What happens at the top of the barrier?** `pass` | BSc | 5 | follows, calculated, measured | predicts how much slower deuterium reacts, and says what the theory assumes about turning back | `rate-laws`, `from-lines`, `clamped` | `second-order` | `counting-states`, `wave-in-box` | C-IA.4, C-IB.A4, C-C11, M-5.62, M-5.68 |
| **What does a single collision look like?** `beams` | MSc | 3 | follows, measured, calculated | turns an angle and a speed into a story of one encounter | `pass` | – | `scattering` | I-3.1, M-5.68, M-5.62 |
| **How fast can two molecules find each other?** `meeting` | BSc | 3 | follows, calculated, measured | derives the greatest possible rate in water and tests a claimed one against it | `rate-laws` | `heat-wave`, `brownian` | `jitter` | C-C11, C-B7, M-5.62 |
| **How does an electron leave?** `hop` | BSc | 4 | follows, calculated, measured | derives the parabola of Marcus and the region where more push means less speed | `pass`, `cells` | `gaussian-vectors` | `nearly` | C-A1, C-BX, C-C1, M-5.065, M-5.062 |
| **What does a current say about what happens at a surface?** `at-the-electrode` | BSc | 4 | follows, calculated, measured | calculates a voltammogram and reads a rate from it | `hop`, `meeting` | `heat-wave`, `to-algebra` | – | C-BX, C-C1, M-5.065, I-4.8 |
| **What can a catalyst change, and what can it never change?** `catalyst` | BSc | 4 | follows, calculated, inferred | uses the rule of closed cycles to refuse an impossible catalyst | `steps`, `how-far` | `positive-matrices` | – | C-B1, C-B3, M-5.111, I-4.1, Q-4 |

## How molecules change

Arrows, and the evidence that stands behind them.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What does a curly arrow claim?** `arrows` | BSc | 4 | balanced, inferred | pushes electrons on a bench that keeps the accounts, and says what the accounts cannot decide | `drawings`, `bond` | – | – | C-IA.2, M-5.12, I-1, Q-5, Q-8 |
| **Why does so much happen at one double bond to oxygen?** `carbonyl` | BSc | 5 | balanced, inferred, measured | orders leaving groups and explains one exception | `arrows`, `sour` | – | – | C-IA.2, C-IB.B4, M-5.12, I-1, Q-5 |
| **In one step or in two?** `leaving` | BSc | 4 | balanced, inferred, measured, follows | predicts rate and handedness for both paths, and reads which data support which | `arrows`, `rate-laws`, `handed` | `first-equations` | – | C-IA.2, C-IB.B3, M-5.12, I-1, Q-5 |
| **What attacks a cloud of electrons?** `rich-carbon` | BSc | 5 | balanced, inferred, calculated, measured | predicts where the second group goes on a ring, and checks it with measured shares | `carbonyl`, `hueckel` | – | – | C-IA.2, C-IB.B1, C-IB.B2, M-5.12, M-5.13 |
| **How is carbon made to attack carbon?** `enolates` | BSc | 5 | balanced, inferred | plans one bond between carbons, and explains which of two sides reacts | `carbonyl` | – | – | C-IB.B1, C-IB.B2, C-A2, M-5.12, M-5.13, I-2.6 |
| **What lives for a millionth of a second?** `short-lived` | MSc | 4 | balanced, inferred, measured | gives the evidence for a radical, a carbene and a benzyne | `arrows`, `glow` | – | – | C-B5, M-5.43, M-5.53 |
| **How does one test a mechanism?** `how-we-know` | BSc | 5 | follows, inferred, measured | chooses the experiment that would refute a mechanism; reads slopes and isotope effects | `steps`, `pass`, `leaving` | `straight-line` | – | C-C11, M-5.43, M-5.53, Q-5 |
| **Why do some rings close only when lit?** `orbital-rules` | BSc | 4 | follows, calculated, inferred | predicts which way the ends turn, by symmetry, and tests it on known reactions | `hueckel`, `symmetric-molecules`, `rich-carbon` | `reflections` | – | C-B5, C-A4, C-M5 |
| **What decides which side of a molecule is attacked?** `which-face` | BSc | 5 | balanced, calculated, inferred, measured | predicts the main product and turns a ratio into an energy | `carbonyl`, `turning`, `handed` | – | – | C-IB.B4, C-C5, C-B5, I-2.6 |

## How a molecule is planned

Thinking backwards, and choosing between ways.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **How does one plan what has never been made?** `backwards` | BSc | 5 | balanced, inferred | cuts a target into pieces, and compares routes by steps, waste and risk | `enolates`, `rich-carbon` | `algorithms`, `trees` | – | C-IA.2, C-A2, M-5.13, M-5.511, I-2.6, Q-5 |
| **How does one change one place and leave the rest?** `only-there` | BSc | 4 | balanced, inferred | plans protection and finds the route that needs none | `backwards` | – | – | C-C5, C-A2, M-5.511, I-2.6 |
| **How is only one of two mirror images made?** `one-hand` | MSc | 5 | balanced, calculated, inferred, measured | shows why things without a hand make both alike on average, and reads what a small energy buys | `which-face`, `catalyst`, `pass` | – | – | C-M5, C-L1, M-5.511, I-4.2 |
| **How do metals join carbon to carbon?** `metals-join` | BSc | 5 | balanced, inferred | closes a catalytic cycle and checks each step's count of electrons | `eighteen`, `catalyst` | – | – | C-B1, C-L1, M-5.44, M-5.061, I-2.4, I-4.1 |
| **Why are so many medicines flat rings with nitrogen?** `rings-with-nitrogen` | MSc | 4 | balanced, calculated, inferred, reported | predicts where such a ring reacts from its orbitals | `rich-carbon`, `backwards` | – | – | C-M9, M-5.45, I-2.7 |
| **What does one learn from a synthesis of fifty steps?** `long-ways` | MSc | 4 | balanced, reported, inferred | reads two published routes to one molecule and says where the idea lies | `one-hand`, `only-there`, `metals-join` | – | – | C-L8, M-5.511, I-4.2 |
| **What is a clean reaction?** `less-waste` | BSc | 4 | calculated, measured, reported | weighs two industrial routes by mass, energy and hazard, and finds what the score hides | `backwards`, `catalyst` | `optimise` | – | I-3.2, I-4.4, Q-3, Q-2, Q-12, Q-13 |

## The whole table

What the other hundred elements do that carbon does not.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What do the elements beside carbon do differently?** `main-block` | BSc | 5 | measured, inferred, calculated | follows one property down a group and explains where it breaks | `periodic`, `bent` | – | – | C-IA.5, C-IB.B6, M-5.03, M-5.05, I-1, Q-7, Q-12 |
| **How do molecules hold together with too few electrons?** `too-few` | BSc | 4 | follows, calculated, measured, inferred | predicts the shape of a cage by counting, and finds one that breaks the count | `hueckel`, `symmetric-molecules`, `main-block` | `polytopes`, `characters` | – | C-B0, C-M8, M-5.05 |
| **Why are the salts of metals coloured?** `colours` | BSc | 5 | follows, measured, calculated | gets a splitting from a published spectrum, and predicts spin and shape | `symmetric-molecules`, `count-isomers` | `characters`, `rotations` | `shapes-of-atoms` | C-IB.B5, M-5.04, I-1, I-2.1 |
| **What does a metal do to the molecules round it?** `metal-centre` | BSc | 5 | inferred, measured, calculated | sorts slow from fast exchange, and predicts which place opens next | `colours` | – | – | C-IB.B5, C-A1, M-5.04, I-2.4 |
| **Why eighteen?** `eighteen` | BSc | 4 | follows, balanced, inferred | counts electrons in two ways and says why the exceptions are exceptions | `metal-centre` | – | – | C-IB.B5, C-B1, M-5.061, M-5.44, I-2.4 |
| **What is a bond between lithium and carbon?** `metal-with-carbon` | MSc | 4 | measured, inferred, calculated | explains why such molecules gather in cubes and ladders | `too-few`, `enolates` | – | – | C-M8, M-5.05 |
| **What changes at the bottom of the table?** `heavy` | BSc | 5 | follows, calculated, measured | explains why gold is yellow, and separates what is measured from what only a calculation says | `metal-centre` | – | `same-things`, `relativity` | C-A1, M-5.03, I-1, Q-7 |
| **When do molecules become magnets?** `little-magnets` | MSc | 5 | follows, measured, calculated | derives the ladder of two coupled spins and reads its size from a curve | `colours` | `tensor-symmetry`, `spins` | `spin`, `about-to-change` | C-M1, M-5.064, M-5.068 |
| **Why does life need metals?** `metals-alive` | MSc | 5 | measured, inferred, reported | explains how one protein takes up oxygen and lets it go | `metal-centre`, `hop`, `enzymes` | – | – | C-M2, M-5.062 |

## Matter by the handful

What very many molecules do that one cannot.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **Why do crystals take the forms they take?** `packed` | BSc | 4 | follows, calculated, measured | fills space, calculates a lattice energy, and finds why its sum needs care | `periodic` | `tilings`, `packing`, `lattices` | `seeing-crystals` | C-IA.5, C-IB.A5, I-2.5 |
| **How do bonds become a metal?** `bonds-to-bands` | BSc | 4 | follows, calculated, measured | joins a ring of atoms into a band and opens a gap in it | `hueckel`, `packed` | `spectral`, `fourier-series` | `copper-and-glass`, `cold-crowds` | C-IB.A5, M-5.064, M-5.62, I-2.1, I-4.7 |
| **How does an ion walk through a solid?** `wandering-ions` | MSc | 5 | follows, calculated, measured | finds the share of open places at which a current starts | `packed`, `meeting` | `walks`, `thresholds` | `jitter` | C-L5 |
| **What is different at a surface?** `skin` | BSc | 5 | follows, measured, calculated | derives two laws of covering and finds what each assumes | `escaping`, `rate-laws` | – | `copper-and-glass` | C-C10, C-L3, I-2.3, M-5.68 |
| **What do electrons do where a metal ends?** `surface-electrons` | MSc | 4 | follows, calculated, measured | reads a photoelectron spectrum | `skin`, `bonds-to-bands` | – | `copper-and-glass`, `wave-in-box` | C-L3, M-5.068 |
| **Why does soap gather?** `soap` | BSc | 5 | follows, calculated, measured | predicts the shape of a gathering from the shape of the molecule | `not-ideal`, `ions-in-water`, `skin` | – | – | C-M3, I-3.1, I-2.3 |
| **How does a new phase begin?** `first-seed` | MSc | 3 | follows, calculated, measured | finds the smallest crystal that grows, and why a clean liquid waits | `soap`, `pass` | `first-equations` | `about-to-change` | C-M4, C-C4, C-B4 |
| **What lies between a crystal and a liquid?** `between` | MSc | 3 | follows, calculated, measured | derives when rods line up; tells a glass from a very slow liquid | `soap`, `long-chains` | `tensor-symmetry` | `about-to-change` | C-M3, C-M4, I-3.1 |
| **What does a molecule gain by being long?** `long-chains` | BSc | 5 | follows, calculated, measured | derives the spread of lengths from the way of making | `steps`, `not-ideal` | `walks`, `series` | `jitter`, `counting-states` | C-B9, C-M0, C-B7, C-M3, I-2.5 |
| **How do parts find their place by themselves?** `gather` | MSc | 5 | follows, measured, inferred, calculated | predicts what a mixture becomes, and says which knots a ring of atoms can hold | `weak-forces`, `metal-centre` | `knots` | – | C-L6, I-3.1 |
| **Can a molecule be a machine?** `little-machines` | MSc | 3 | follows, inferred, measured | finds why a ring on an axle cannot turn one way for nothing | `gather`, `how-far` | `positive-matrices` | `engines`, `jitter` | C-L6 |
| **Why does a crystal change colour when it is made smaller?** `small-crystals` | MSc | 3 | follows, calculated, measured | predicts a colour from a size, and a size from a colour | `bonds-to-bands`, `glow` | – | `wave-in-box` | I-4.5, I-4.7 |

## The chemistry of living things

What the same laws do inside a cell.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What holds molecules together without a bond?** `weak-forces` | BSc | 4 | follows, calculated, measured, inferred | derives the sixth power, and sees how little one weak bond is worth in water | `bond`, `escaping` | – | `nearly` | C-IB.B7, C-C11, C-C7, M-5.08 |
| **How does a chain find its shape?** `chain-folds` | BSc | 5 | follows, measured, inferred, calculated | reads a melting curve; finds the hole in a famous argument about searching | `weak-forces`, `pass` | `walks` | `counting-states` | C-IB.B7, C-C4, M-5.07, M-5.08, M-5.48 |
| **How does an enzyme hurry a reaction?** `enzymes` | BSc | 5 | follows, measured, inferred | tells kinds of inhibition apart from data and says what the data leave open | `catalyst`, `carbonyl`, `chain-folds` | – | – | C-IB.B7, C-B3, M-5.07, M-5.08 |
| **How does a cell pay for its chemistry?** `borrowed-parts` | BSc | 4 | follows, measured, inferred, balanced | balances the accounts of sugar being burnt | `enzymes`, `cells` | – | `engines` | C-B3, M-5.07 |
| **How does a plant build what a chemist struggles to make?** `grown` | MSc | 3 | balanced, inferred, reported | follows one natural substance from its small parts and marks what isotopes have shown | `borrowed-parts`, `long-ways` | – | – | I-4.2, M-5.49 |
| **What does the chemistry of a gene allow?** `double-thread` | BSc | 5 | measured, inferred, follows, reported | explains copying, reading and mending by structure | `weak-forces` | `knots` | – | C-C9, C-IB.B7, M-5.07, M-5.08 |
| **What are the molecules that no gene writes down?** `sugars-and-fats` | MSc | 4 | follows, measured, inferred | counts the ways of joining a few sugars, and explains a membrane | `enzymes`, `soap` | `orbit-counting` | – | M-5.75, I-4.6, I-2.5 |
| **How does a molecule become a medicine?** `medicines` | BSc | 5 | follows, measured, inferred, reported | follows a dose through the body, and sees why most candidates fail | `enzymes`, `backwards` | `first-equations`, `statistics` | – | C-IB.B7, C-M9, I-2.7, I-3.2 |
| **What makes a substance a poison?** `dose` | BSc | 3 | measured, follows, reported | reads a curve of dose and effect, and says what a safe limit assumes | `medicines` | `straight-line`, `statistics` | – | Q-2, Q-13, I-3.2, I-4.4 |
| **How can one do chemistry inside something alive?** `tools-in-cells` | MSc | 5 | follows, measured, inferred, reported | works out how fast a reaction must be at such a dilution | `enzymes`, `double-thread`, `meeting` | – | – | C-L9, C-L4, M-5.54, M-5.08, M-5.49, I-4.3 |
| **What makes bone tough?** `bone` | BSc | 3 | measured, inferred, reported | follows one material through five sizes | `chain-folds`, `spinning-nuclei` | – | – | C-B6 |

## The chemistry of a planet

Air, water and energy, where no experiment can be repeated.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What keeps the ozone, and what took it away?** `ozone` | BSc | 4 | follows, measured, calculated, reported | solves the cycle of Chapman, finds it wrong by a known factor, and finds what was missing | `steps`, `glow` | `first-equations` | – | C-B4, C-I1, I-3.2, Q-13 |
| **Why does sunlight make the air worse?** `bad-air` | BSc | 4 | follows, measured, calculated | finds the case where less of one gas makes more ozone | `ozone` | `plane-flow` | – | C-B4, C-I1, I-3.2 |
| **What does the composition of the air do to the climate?** `greenhouse` | MSc | 4 | follows, measured, calculated, reported | explains why a gas that is rare matters, and follows carbon into the sea | `ozone`, `ringing`, `sour` | – | `atom-and-light` | C-I1 |
| **How is the energy of a day kept for the night?** `stored` | BSc | 5 | follows, measured, calculated, reported | compares ways of storing by mass, loss and material | `at-the-electrode`, `packed` | – | `engines`, `copper-and-glass` | C-C2, C-I3, I-4.8, Q-13, M-5.065 |

## Chemistry in a machine

What a simulation knows, and how one would notice that it is wrong.

| Inquiry | Stage | Readings | Support | What the reader does | Needs | From mathematics | From physics | Taught in |
|---|---|---:|---|---|---|---|---|---|
| **What does one learn from moving every atom?** `all-at-once` | BSc | 4 | follows, calculated | writes a small simulation and finds the error that no single run shows | `not-ideal` | `small-steps`, `averages` | `jitter` | C-C8, C-IB.A4, Q-11 |
| **Why do random moves find the right average?** `by-chance` | BSc | 4 | follows, calculated | proves the balance of the rule and measures how slowly it settles | `not-ideal` | `chains`, `walks` | `counting-states` | C-C8, M-5.70, Q-11 |
| **What does the map of all energies look like?** `landscape` | MSc | 4 | follows, calculated | counts valleys and passes, and draws the tree that joins them | `clamped`, `by-chance` | `morse`, `graphs-first` | – | C-M4 |
| **Can a machine learn how atoms pull?** `learned-forces` | MSc | 5 | follows, calculated, inferred | finds two arrangements that a description cannot tell apart | `density`, `all-at-once` | `learning`, `invariants`, `functions-enough` | – | C-L7, M-5.65 |
| **How large is the space of molecules?** `all-molecules` | MSc | 4 | follows, calculated, only one | names a molecule so that no two names mean the same, and searches among them | `count-isomers`, `drawings` | `graphs-first`, `hard`, `orbit-counting` | – | M-5.65, I-3.2, Q-11 |

## The order

Each round needs only the rounds before it.

1. `proportions`
2. `count-isomers`, `drawings`, `periodic`, `half-the-truth`, `weighing`, `escaping`, `rate-laws`
3. `handed`, `clamped`, `spinning-nuclei`, `trust-a-number`, `how-far`, `mixed`, `steps`, `meeting`, `packed`, `skin`, `all-molecules`
4. `turning`, `bond`, `pulses`, `sour`, `cells`, `networks`, `catalyst`, `wandering-ions`
5. `hueckel`, `symmetric-molecules`, `one-by-one`, `turning-lines`, `arrows`, `weak-forces`
6. `bent`, `correlated`, `density`, `ringing`, `carbonyl`, `leaving`, `colours`, `bonds-to-bands`, `double-thread`
7. `on-qubits`, `missing-lines`, `read-a-spectrum`, `from-lines`, `rich-carbon`, `enolates`, `which-face`, `main-block`, `metal-centre`, `little-magnets`, `surface-electrons`
8. `glow`, `paramagnet`, `not-ideal`, `pass`, `orbital-rules`, `backwards`, `too-few`, `eighteen`, `heavy`, `gather`
9. `ions-in-water`, `beams`, `hop`, `short-lived`, `how-we-know`, `only-there`, `one-hand`, `metals-join`, `rings-with-nitrogen`, `less-waste`, `metal-with-carbon`, `long-chains`, `little-machines`, `small-crystals`, `chain-folds`, `ozone`, `all-at-once`, `by-chance`
10. `at-the-electrode`, `long-ways`, `soap`, `enzymes`, `bone`, `bad-air`, `greenhouse`, `landscape`, `learned-forces`
11. `metals-alive`, `first-seed`, `between`, `borrowed-parts`, `sugars-and-fats`, `medicines`, `tools-in-cells`, `stored`
12. `grown`, `dose`

## What can begin before physics

These inquiries, and everything in chemistry that they need, ask for no inquiry of physics.

`proportions`, `count-isomers`, `drawings`, `weighing`, `rate-laws`, `handed`, `steps`, `all-molecules`, `turning`.

## Kinds of support

| Kind | Inquiries that lean on it first | Inquiries that use it |
|---|---:|---:|
| follows | 73 | 77 |
| calculated | 3 | 71 |
| balanced | 15 | 18 |
| only one | 1 | 4 |
| measured | 7 | 71 |
| inferred | 1 | 43 |
| reported | 0 | 17 |

## Course by course

| Code | Course | Carried by |
|---|---|---|
| C-IA.1 | Shapes and structures of molecules | `drawings`, `bond`, `bent`, `ringing`, `spinning-nuclei`, `read-a-spectrum` |
| C-IA.2 | Reactions and mechanisms in organic chemistry | `sour`, `arrows`, `carbonyl`, `leaving`, `rich-carbon`, `backwards` |
| C-IA.3 | Energetics and equilibria | `escaping`, `how-far`, `cells` |
| C-IA.4 | Kinetics of chemical reactions | `rate-laws`, `steps`, `pass` |
| C-IA.5 | Inorganic and materials chemistry | `proportions`, `periodic`, `main-block`, `packed` |
| C-IB.A1 | Introduction to quantum mechanics | `periodic`, `clamped`, `bond` |
| C-IB.A2 | Molecular spectroscopy | `turning-lines`, `ringing`, `glow` |
| C-IB.A3 | Symmetry and bonding | `hueckel`, `symmetric-molecules`, `ringing` |
| C-IB.A4 | Molecular energy levels and thermodynamics | `from-lines`, `pass`, `all-at-once` |
| C-IB.A5 | Electronic structure and properties of solids | `packed`, `bonds-to-bands` |
| C-IB.B1 | Aromatic and enolate chemistry | `rich-carbon`, `enolates` |
| C-IB.B2 | Conjugate addition and chirality | `handed`, `rich-carbon`, `enolates` |
| C-IB.B3 | Introduction to stereochemistry | `handed`, `turning`, `leaving` |
| C-IB.B4 | Shape and organic reactivity | `turning`, `carbonyl`, `which-face` |
| C-IB.B5 | Structure, bonding and reactivity of transition metal complexes | `count-isomers`, `colours`, `metal-centre`, `eighteen` |
| C-IB.B6 | Structure, bonding and the p-block elements | `main-block` |
| C-IB.B7 | Introduction to chemical biology | `weak-forces`, `chain-folds`, `enzymes`, `double-thread`, `medicines` |
| C-A1 | Inorganic reactivity, the heavier transition metals and the f-block elements | `hop`, `metal-centre`, `heavy` |
| C-A2 | The foundations of organic synthesis | `enolates`, `backwards`, `only-there` |
| C-A3 | High-resolution molecular spectroscopy | `turning-lines`, `ringing`, `missing-lines`, `glow` |
| C-A4 | Theoretical techniques | `clamped`, `hueckel`, `one-by-one`, `density`, `orbital-rules` |
| C-A6 | Concepts in physical chemistry | `bond`, `hueckel`, `symmetric-molecules` |
| C-BX | Electrochemistry | `cells`, `hop`, `at-the-electrode` |
| C-B0 | Electron deficient compounds | `too-few` |
| C-B1 | Transition metal reactivity and organometallic catalysis | `catalyst`, `metals-join`, `eighteen` |
| C-B2 | Organic spectroscopy | `spinning-nuclei`, `read-a-spectrum` |
| C-B3 | Chemical biology I: biological catalysis | `steps`, `catalyst`, `enzymes`, `borrowed-parts` |
| C-B4 | Chemistry in the atmosphere | `first-seed`, `ozone`, `bad-air` |
| C-B5 | Structure and reactivity | `bent`, `short-lived`, `orbital-rules`, `which-face` |
| C-B6 | Biomaterials | `spinning-nuclei`, `bone` |
| C-B7 | Statistical mechanics | `mixed`, `not-ideal`, `meeting`, `long-chains` |
| C-B8 | Symmetry | `count-isomers`, `symmetric-molecules`, `missing-lines` |
| C-B9 | Polymers: synthesis, characterisation and application | `long-chains` |
| C-B10 | Electronic structure | `one-by-one`, `correlated` |
| C-C1 | Quantitative electrochemistry | `cells`, `ions-in-water`, `hop`, `at-the-electrode` |
| C-C2 | The chemistry of future energy | `stored` |
| C-C3 | NMR spectroscopy of molecules and materials | `spinning-nuclei`, `pulses` |
| C-C4 | Chemical biology II: protein folding | `first-seed`, `chain-folds` |
| C-C5 | Control in organic chemistry | `which-face`, `only-there` |
| C-C6 | Diffraction methods in chemistry | `half-the-truth` |
| C-C7 | Further quantum mechanics | `ringing`, `missing-lines`, `weak-forces` |
| C-C8 | Chemical dynamics simulation | `all-at-once`, `by-chance` |
| C-C9 | Chemical biology III: nucleic acids | `double-thread` |
| C-C10 | Surfaces and interfaces | `skin` |
| C-C11 | Investigating organic mechanisms | `pass`, `meeting`, `how-we-know`, `weak-forces` |
| C-M0 | Advanced polymer chemistry | `long-chains` |
| C-M1 | Inorganic materials (magnetism) | `paramagnet`, `little-magnets` |
| C-M2 | Bio-inorganic chemistry | `metals-alive` |
| C-M3 | Soft matter: from molecules to materials | `soap`, `between`, `long-chains` |
| C-M4 | Energy landscapes and soft matter | `first-seed`, `between`, `landscape` |
| C-M5 | Stereocontrolled organic synthesis | `orbital-rules`, `one-hand` |
| C-M8 | Main group organometallics | `too-few`, `metal-with-carbon` |
| C-M9 | Aromatic heterocycles and medicinal chemistry | `rings-with-nitrogen`, `medicines` |
| C-M10 | Advanced quantum mechanics | `one-by-one`, `correlated`, `density`, `on-qubits` |
| C-I1 | Atmospheric chemistry and global change | `ozone`, `bad-air`, `greenhouse` |
| C-I2 | The Earth system and climate change | Left out. A course of the Department of Earth Sciences. The chemistry of the oceans and the ice cores is in `greenhouse`; the rest belongs to a field of its own. |
| C-I3 | Materials, electronics and renewable energy | `stored` |
| C-L1 | Catalysis in synthesis | `one-hand`, `metals-join` |
| C-L3 | Electronic structure of solid surfaces | `skin`, `surface-electrons` |
| C-L4 | Synthetic biology | `tools-in-cells` |
| C-L5 | Solid electrolytes | `wandering-ions` |
| C-L6 | Supramolecular chemistry and self-organisation | `gather`, `little-machines` |
| C-L7 | Machine learning in atomistic simulation | `learned-forces` |
| C-L8 | Total synthesis | `long-ways` |
| C-L9 | Bio-orthogonal and site-specific chemistry for biology and medicine | `tools-in-cells` |
| M-5.03 | Principles of inorganic chemistry I | `periodic`, `bent`, `main-block`, `heavy` |
| M-5.04 | Principles of inorganic chemistry II | `symmetric-molecules`, `colours`, `metal-centre` |
| M-5.07 | Introduction to biological chemistry | `chain-folds`, `enzymes`, `borrowed-parts`, `double-thread` |
| M-5.08 | Fundamentals of chemical biology | `weak-forces`, `chain-folds`, `enzymes`, `double-thread`, `tools-in-cells` |
| M-5.111 | Principles of chemical science | `proportions`, `drawings`, `periodic`, `how-far`, `sour`, `steps`, `catalyst` |
| M-5.12 | Organic chemistry I | `handed`, `turning`, `arrows`, `carbonyl`, `leaving`, `rich-carbon`, `enolates` |
| M-5.13 | Organic chemistry II | `read-a-spectrum`, `weighing`, `rich-carbon`, `enolates`, `backwards` |
| M-5.43 | Advanced organic chemistry | `glow`, `short-lived`, `how-we-know` |
| M-5.601 | Thermodynamics I | `escaping` |
| M-5.602 | Thermodynamics II and kinetics | `escaping`, `how-far`, `mixed`, `rate-laws` |
| M-5.611 | Introduction to spectroscopy | `turning-lines`, `ringing` |
| M-5.612 | Electronic structure of molecules | `clamped`, `bond`, `hueckel`, `glow` |
| M-5.613 | Exploring quantum chemistry using Python | `one-by-one` |
| M-5.62 | Physical chemistry | `from-lines`, `not-ideal`, `pass`, `beams`, `meeting`, `bonds-to-bands` |
| M-5.3x | Laboratory subjects 5.301 to 5.383 | Left out. Laboratory subjects. They are taken module by module in practice.txt and labs.txt, with what a screen cannot reach. |
| M-5.05 | Principles of inorganic chemistry III | `main-block`, `too-few`, `metal-with-carbon` |
| M-5.061 | Principles of organometallic chemistry | `metals-join`, `eighteen` |
| M-5.062 | Principles of bioinorganic chemistry | `hop`, `metals-alive` |
| M-5.064 | Solid-state materials chemistry | `little-magnets`, `bonds-to-bands` |
| M-5.065 | Electrochemistry | `cells`, `hop`, `at-the-electrode`, `stored` |
| M-5.068 | Physical inorganic chemistry | `paramagnet`, `little-magnets`, `surface-electrons` |
| M-5.069 | Crystal structure analysis | `half-the-truth` |
| M-5.067 | Crystal structure refinement | `half-the-truth` |
| M-5.44 | Organometallic chemistry | `metals-join`, `eighteen` |
| M-5.45 | Heterocyclic chemistry | `rings-with-nitrogen` |
| M-5.46 | NMR spectroscopy and organic structure determination | `spinning-nuclei`, `pulses`, `read-a-spectrum` |
| M-5.48 | Protein folding in health and disease | `chain-folds` |
| M-5.49 | Chemical microbiology | `grown`, `tools-in-cells` |
| M-5.511 | Synthetic organic chemistry I and II | `backwards`, `only-there`, `one-hand`, `long-ways` |
| M-5.53 | Molecular structure and reactivity I and II | `short-lived`, `how-we-know` |
| M-5.54 | Advances in chemical biology | `tools-in-cells` |
| M-5.55 | NMR spectroscopy and biochemical structure determination | `spinning-nuclei`, `pulses` |
| M-5.64 | Advances in interdisciplinary science in human health and disease | Left out. A survey of current research in medicine. |
| M-5.65 | Artificial intelligence and machine learning in chemical biology | `learned-forces`, `all-molecules` |
| M-5.68 | Kinetics of chemical reactions | `steps`, `networks`, `pass`, `beams`, `skin` |
| M-5.70 | Statistical thermodynamics; statistical mechanics (5.72) | `from-lines`, `not-ideal`, `ions-in-water`, `by-chance` |
| M-5.73 | Introductory quantum mechanics I | `correlated` |
| M-5.74 | Introductory quantum mechanics II | `missing-lines`, `glow` |
| M-5.75 | Chemical glycobiology | `sugars-and-fats` |
| M-5.78 | Biophysical chemistry techniques | `half-the-truth` |
| M-5.83 | Advanced NMR spectroscopy | `spinning-nuclei`, `pulses` |
| I-1 | Year 1: language, structure, spectroscopy, carbon, toolkit, elements | `proportions`, `count-isomers`, `drawings`, `handed`, `periodic`, `bond`, `bent`, `ringing`, `spinning-nuclei`, `read-a-spectrum`, `weighing`, `how-far`, `sour`, `rate-laws`, `arrows`, `carbonyl`, `leaving`, `main-block`, `colours`, `heavy` |
| I-2.1 | Electronic states and bonding | `bond`, `symmetric-molecules`, `colours`, `bonds-to-bands` |
| I-2.2 | Analysis of molecules, materials and mixtures | `read-a-spectrum`, `weighing`, `trust-a-number` |
| I-2.3 | Solids, liquids and interfaces | `escaping`, `mixed`, `skin`, `soap` |
| I-2.4 | Chemistry of molecular systems | `metals-join`, `metal-centre`, `eighteen` |
| I-2.5 | Macromolecules and materials | `packed`, `long-chains`, `sugars-and-fats` |
| I-2.6 | Control and selectivity in molecular synthesis | `enolates`, `which-face`, `backwards`, `only-there` |
| I-2.7 | Medicinal chemistry 1 and 2 | `rings-with-nitrogen`, `medicines` |
| I-3.1 | Advanced topics 1: synthesis, materials, soft matter, reaction dynamics | `beams`, `soap`, `between`, `gather` |
| I-3.2 | Advanced topics 2: chemical biology, environmental and green chemistry, process chemistry, drug discovery | `less-waste`, `medicines`, `dose`, `ozone`, `bad-air`, `all-molecules` |
| I-4.1 | Advanced catalysis | `catalyst`, `metals-join` |
| I-4.2 | Advanced stereochemistry, synthesis and biosynthesis | `one-hand`, `long-ways`, `grown` |
| I-4.3 | Molecular imaging | `tools-in-cells` |
| I-4.4 | Sustainable chemistry | `less-waste`, `dose` |
| I-4.5 | Chemistry of nanomaterials | `small-crystals` |
| I-4.6 | Membrane biophysics | `sugars-and-fats` |
| I-4.7 | Processable electronics | `bonds-to-bands`, `small-crystals` |
| I-4.8 | Renewable energy to fuels and chemicals | `at-the-electrode`, `stored` |
| Q-1 | Key concepts and terminology | `proportions`, `count-isomers`, `drawings`, `sour` |
| Q-2 | Safe working, toxicity, risk | `less-waste`, `dose` |
| Q-3 | Less waste, disposal | `less-waste` |
| Q-4 | Thermodynamics, kinetics, quantum mechanics, spectroscopy | `bond`, `turning-lines`, `escaping`, `how-far`, `rate-laws`, `catalyst` |
| Q-5 | Predict products, mechanisms, stereochemistry; plan syntheses | `handed`, `arrows`, `carbonyl`, `leaving`, `how-we-know`, `backwards` |
| Q-6 | Purify, isolate, characterise | `read-a-spectrum`, `weighing`, `mixed` |
| Q-7 | Periodic trends | `periodic`, `main-block`, `heavy` |
| Q-8 | Orbitals, bonding and reaction pathways | `drawings`, `bond`, `hueckel`, `arrows` |
| Q-9 | Sampling, measurement, metrology, analysis | `trust-a-number` |
| Q-10 | Analytical techniques and their limits | `read-a-spectrum`, `weighing`, `trust-a-number` |
| Q-11 | Computational techniques | `one-by-one`, `all-at-once`, `by-chance`, `all-molecules` |
| Q-12 | A range of substances and their uses | `less-waste`, `main-block` |
| Q-13 | Chemistry and the modern world | `less-waste`, `dose`, `ozone`, `stored` |

## The labs

22 labs, each inside a reading of its inquiry. What the kinds mean is in the README.

| Lab | In | Kind | The reader decides | What is exact or real, what is invented | The trouble that is not announced |
|---|---|---|---|---|---|
| **The three bottles** `three-bottles` | `count-isomers` | virtual lab | which bottle to test again, and when the evidence is enough | the counting is exact; the shares of the products are invented | a product in a small share is overlooked, so a missing one proves nothing |
| **The burette** `burette` | `sour` | virtual lab | how much to weigh, which indicator, how often to repeat | the equilibria are calculated exactly; the scatter is invented | a scale that is off, and an indicator that turns too late |
| **A colour that changes with time** `fading-colour` | `rate-laws` | virtual lab | which wavelength, which times, which temperatures | the law and its constants come from a published measurement; noise and drift are invented | a second step that shows only at long times |
| **Two bands on a column** `two-bands` | `weighing` | virtual lab | the liquid, the length and the speed | the spreading is calculated; the two substances are invented | two substances that travel together in the obvious liquid |
| **The sample that spoils the line** `unclean-sample` | `trust-a-number` | virtual lab, real data | standards, blanks, and whether to add a known amount to the sample itself | the statistics are exact; the sample is invented; a published comparison between laboratories closes it | something in the sample weakens the signal, so a perfect line gives a wrong answer |
| **How much heat was that?** `heat` | `how-far` | virtual lab | the amounts, and how to correct for the heat that leaks away | the balance of heat is exact; the leak is invented | the leak goes on while one waits |
| **The unknown substance** `unknown` | `read-a-spectrum` | real data | which spectrum to buy next with a small purse | real spectra; a program lists every molecule that is left | a line that belongs to the solvent |
| **A bench of pulses** `spin-bench` | `pulses` | virtual lab, calculation | the lengths of the pulses and the waits | the motion of the spins is calculated exactly | a field that is not even, so the signal dies for two reasons |
| **From spots to atoms** `lost-phases` | `half-the-truth` | real data, calculation | which starting model, and when to stop improving | real intensities of a published crystal; the calculation is the one crystallographers do | a wrong model that also fits rather well |
| **Clean, but how much is left?** `purify` | `mixed` | virtual lab | the order of the separations | the shares between two liquids are calculated; the substances are invented and have letters for names | every step that cleans also loses |
| **The current that rises and falls** `sweep` | `at-the-electrode` | virtual lab | the range and the speed of the sweep | the diffusion is calculated; the resistance is invented | a resistance in the liquid that looks like slow chemistry |
| **The colour of a small crystal** `dots` | `small-crystals` | calculation, real data | the sizes to calculate, and where the simple model may be trusted | the wave in a sphere is solved; published colours are laid beside it | the simple model is wrong most where the crystals are smallest |
| **Counting the last photons** `afterglow` | `glow` | virtual lab, real data | how long to count and which decay to fit | the chance of each photon is exact; the lifetimes are published | the lamp itself takes time to go out |
| **What slows the enzyme?** `slowed-enzyme` | `enzymes` | virtual lab | the concentrations, on a plate with few places | the equations of the usual models; constants are published, scatter is invented | the obvious plate cannot tell two kinds of inhibition apart |
| **How fast is the medicine let go?** `let-go` | `medicines` | virtual lab | the times of sampling and the model | the release is calculated; the chain and its load are invented | taking samples changes what is left |
| **Which cut shows the change?** `cut-and-read` | `double-thread` | virtual lab, real data | the place to cut, and the control | published sequences; how far the pieces run is calculated from a fitted rule | two pieces of nearly one length look like one |
| **Chemistry in a tube** `flow` | `rate-laws` | virtual lab | the length of the tube and the speed of the flow | flow, spreading and rate are calculated; the reaction is invented | beyond a certain speed mixing sets the pace, not the reaction |
| **A hundred steps in a row** `long-chain` | `only-there` | virtual lab, calculation | where to spend effort: on each step, or on cleaning at the end | the chances multiply exactly; the losses are invented | the wrong chains are almost like the right one |
| **One calculation, begun and doubted** `first-orbital` | `one-by-one` | calculation | the set of functions, and how large is large enough | a real calculation, as in a research group | the energy settles while another property does not |
| **A box of liquid** `box-of-liquid` | `all-at-once` | calculation | the step in time, the length of the run | a real simulation | a run that looks calm and has not yet arrived |
| **How much sticks to a surface?** `layer` | `skin` | virtual lab | the pressures, and which law to fit | the laws are exact; the surface is invented | two laws fit equally well in the range first chosen |
| **Before you begin** `before-you-begin` | `dose` | virtual lab | which plan is refused, and what must change | the limits and warnings are published ones | the danger is in the waste and not in the experiment |

## What a practical course asks, and how far a screen reaches

S are the essential practical skills of the Royal Society of Chemistry, M the laboratory modules of MIT.

| Code | What is learned | A screen reaches | Why | Labs |
|---|---|---|---|---|
| S-1 | Rules of safety, storage, spillages, protective equipment | part | Knowing the rule can be trained; keeping it under pressure cannot | `before-you-begin` |
| S-2 | Write the risk assessment | most | It is written before anyone enters the room | `before-you-begin` |
| S-3 | Plan an experiment that tests a hypothesis in reasonable time | most | The plan is the reader's, and a bad one fails | `three-bottles`, `fading-colour`, `slowed-enzyme`, `cut-and-read`, `box-of-liquid` |
| S-4 | Observe, keep a record, report | most | The notebook keeps what was struck out | `three-bottles`, `cut-and-read` |
| S-5 | Behave properly and ethically in the laboratory | none | It is learned among people | – |
| S-6 | Use balances, pipettes, burettes and pH meters | part | Reading a scale and choosing the tool, without the hand | `burette`, `unclean-sample`, `heat` |
| S-7 | Put glassware together and clean it | none | Hands | – |
| S-8 | Handle solids, liquids, gases and solutions | none | Hands | – |
| S-9 | Use the words of chemistry | most | The readings do this | – |
| S-10 | Calculate quantities and concentrations | most | The bench does what was calculated, right or wrong | `burette`, `unclean-sample`, `purify`, `slowed-enzyme` |
| S-11 | Set up reactions, heated, cooled or under a gas | none | Hands, and our rule against procedures | – |
| S-12 | Stop a reaction and work it up safely | none | Hands, and our rule against procedures | – |
| S-13 | Evaporate, measure melting points and pH, find an equivalence point | part | Where to measure and what the curve means | `burette`, `purify` |
| S-14 | Separate and purify | part | The choice of method and its price, without the hand | `two-bands`, `purify`, `long-chain` |
| S-15 | Design and carry out a measurement of an amount, a rate or an energy | part | The design and the evaluation, without the building | `fading-colour`, `unclean-sample`, `heat`, `sweep`, `slowed-enzyme`, `let-go`, `flow`, `layer` |
| S-16 | Prepare samples and interpret spectra | part | The interpretation, on real spectra | `unknown`, `spin-bench`, `lost-phases`, `afterglow` |
| S-17 | Numbers, uncertainty, statistics, databases | most | The same work as in a real laboratory | `burette`, `fading-colour`, `unclean-sample`, `heat`, `lost-phases`, `dots`, `afterglow`, `slowed-enzyme`, `long-chain`, `first-orbital`, `box-of-liquid`, `layer` |
| M-5.301 | Laboratory techniques | none | Hands first | – |
| M-5.302 | Introduction to experimental chemistry | none | It lives from being there | – |
| M-5.310 | Laboratory chemistry: pH, chromatography, spectrophotometry, kinetics, simple synthesis | part | All but the synthesis | `burette`, `fading-colour`, `two-bands` |
| M-5.351 | Fundamentals of spectroscopy | part | How the instrument works, and real spectra | `unknown`, `spin-bench`, `afterglow` |
| M-5.352 | Coordination compounds and kinetics | part | The kinetics, not the synthesis | `fading-colour` |
| M-5.353 | Macromolecular prodrugs | part | How fast the drug is let go, not the synthesis | `let-go` |
| M-5.361 | Recombinant DNA technology | part | Reading a gel and planning the cuts | `cut-and-read` |
| M-5.362 | Cancer drug efficacy | part | The measurement of inhibition and what it leaves open | `slowed-enzyme` |
| M-5.363 | Organic structure determination | part | The structure from its spectra | `unknown` |
| M-5.371 | Continuous flow: vegetable oil to biodiesel | part | Flow, mixing and conversion | `flow` |
| M-5.372 | Chemistry of renewable energy | part | Currents at an electrode | `sweep` |
| M-5.373 | Synthesis of boron heterocycles | none | Work without air is a matter of hands | – |
| M-5.381 | Quantum dots | part | Colour from size, and blinking | `dots` |
| M-5.382 | Photosynthesis in time and frequency | part | Decays and the transfer of energy | `afterglow` |
| M-5.383 | Fast-flow peptide and protein synthesis | part | What a small loss at every step does to a long chain | `long-chain` |
| M-5.39 | Research and communication | none | A project of one's own in a research group | – |
