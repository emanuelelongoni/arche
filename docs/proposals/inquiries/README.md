# Inquiries: what they are, and forms for them

## Inquiries at full length

27 December 2026, Opus 5.6. The owner's main criticism of the experiments was that they are too brief. They asked for pilots several times as long, up to ten times, in style and substance between a treatise and a reading. They are "One is left over" and "Again and again". The owner's judgment, the same day: "Now, *this* is world-class." So they are the model for inquiries, and the owner chose to have many more written before the site gets a place for them.

| Inquiry | Question | Design | Words | Tasks | Pieces |
|---|---|---|---|---|---|
| One is left over | When does a number prove that a thing is there? | `fixed-points` | about 10,600 | 31 | 7 |
| Nobody left over | When can everyone be matched? | `matching-c` | about 10,300 | 43 | 9 |
| No draw | Which order can nobody avoid? | `ramsey` | about 10,900 | 30 | 8 |
| Twice the same is nothing | What does a determinant measure? | `determinant` | about 11,000 | 31 | 8 |
| Nothing between 0 and 1 | How does one prove that a number is not a fraction? | `irrational` | about 9,500 | 39 | 7 |
| The sum of its parts | When is a thing as large as its parts together? | `measure` | about 11,000 | 35 | 8 |
| The crossing | Can a list be complete? | `one-argument` | about 11,000 | 33 | 7 |
| The price of a turn | Which turns can live together? | `rotations` | about 11,800 | 32 | 10 |
| Weight and room | How far can a message be squeezed? | `entropy` | about 11,700 | 49 | 10 |
| Forbidden primes | Why do two primes know about each other? | `reciprocity` | about 9,700 | 39 | 8 |
| Home again | Must a walk without a plan come home? | `walks` | about 10,800 | 38 | 8 |
| Which one first? | When may two limits change places? | `exchange` | about 9,600 | 39 | 8 |
| All in one row | What separates easy problems from hard ones? | `hard` | about 11,000 | 31 | 8 |
| Few points decide | When must many sets share a point? | `helly` | about 10,800 | 47 | 9 |
| One colour more | Why are fewer colours not enough? | `colouring` | about 11,500 | 39 | 8 |
| All places alike | What can a rule do that treats all places alike? | `fourier-series` | about 8,700 | 33 | 8 |
| Paid in primes | Who decides how many primes there are? | `primes-first` | about 8,600 | 37 | 8 |
| The left sock | What does it cost to choose? | `choice` | about 9,600 | 30 | 7 |
| Every drawing has a twin | What can be drawn with a ruler and a compass? | `constructible` | about 10,200 | 32 | 9 |
| Two names for one place | How is a new space made from old ones? | `gluing-spaces` | about 9,500 | 26 | 7 |
| In front of everyone | How can a secret be kept while everybody listens? | `share-secret` | about 10,600 | 39 | 8 |
| The longer wait | When does an average settle down? | `averages-settle` | about 10,000 | 48 | 8 |
| Nothing more than asked | What does it mean to be the best solution? | `best-solution` | about 11,000 | 36 | 7 |
| A small sheet of paper | What can be recognised with a finite memory? | `finite-memory` | about 9,300 | 31 | 8 |
| Nothing found | When may you stop looking for a solution? | `diophantine` | about 9,100 | 42 | 9 |
| Fifteen and sixteen | How many groups have a given number of elements? | `small-groups` | about 11,500 | 39 | 8 |
| Corners, walls and water | How many corners can the walls make? | `polytopes` | about 9,700 | 30 | 9 |
| Back in order | Can one calculate with moves as with numbers? | `characters` | about 10,400 | 35 | 9 |
| Around nothing | What is a hole? | `homology` | about 10,700 | 31 | 7 |
| Again and again | When does repeating a step lead to a solution? | `contraction` | about 8,000 | 33 | 7 |

A formula counts as one word. For comparison, the median reading has about 3,000 words in its source file, the treatises 1,900 to 3,700, and the text files of the earlier experiments 900 to 5,000 with their code.

**What they take from each side.** From a treatise: one question carried from the first page to the last, theorems with full proofs, and matter from several subjects. From a reading: small steps, a task before almost every proof, and hints that open one after the other. What is their own: the reader answers the question of the inquiry four times, and each time sees what they wrote before.

- Each has seven or eight chapters, each a sitting. The last has four problems, what is still open, and our answer beside the reader's.
- They stand on their own. A reading is linked where a reader may need more, with the reason to open it.
- They go beyond the designs. "One is left over" also holds the two squares theorem with its windmills, Sperner, Brouwer and Smith. "Again and again" also holds Kepler's equation, the slow walk of the sine and the first doubling. The library has atoms with a certificate for many of these already.
- `*On trust:*` marks what is said without a proof.

**Checked.** `workshop/check.mjs` and the check of each folder test the links, the text and, by numbers, what the pieces and many sentences say: for example that recutting keeps the outline of every windmill below 120, that the walk first misses some windmills at 229, and the numbers of presses. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script.

**Not checked.** No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.

**How to write the next one:** [GUIDE.md](GUIDE.md). Each inquiry has a folder of its own in `library/inquiries/`, with its text, its pieces, its tests, and in `notes.md` its sources and what is not yet checked. `workshop/` holds what they share.

**Before one can go online**

- *A place on the site.* Built: `/inquiry/<name>` lists the chapters, and `/inquiry/<name>/<number>` is one of them, with its tasks, its pieces and the place for the reader's own answers, which are kept with the account.
- *Certificates.* Each theorem has to be compared with an atom that has one, or gets one.
- *Astra's review*, and the owner's word.

Build with `node docs/proposals/inquiries/workshop/build.mjs <folder>`, test with `workshop/check.mjs`, look with `workshop/look.mjs`.

## Second round: what is a level-2 unit?

26 December 2026, Opus 5.6. After the four forms below the owner asked for the idea itself: what exactly an inquiry is, whether it comes before or after its readings, and what a good order towards a goal is. The answer is in `units/`, as a page with five playable experiments. Nothing there is decided.

**Proposal.** A reading gives an answer. An inquiry is a question that the student holds until they can answer it. It opens before its readings and closes after them. In between the student comes back to it, and each time their answer has changed.

| Idea | Where the readings stand | What the student ends with |
|---|---|---|
| A question you carry | between opening and closing | an answer they can defend, and new questions |
| A laboratory | after | a sentence of their own, which the readings prove |
| A missing word | after | a definition that they needed |
| A common thread | before | one idea out of several proofs, used on something new |
| A chain of problems | only for looking up | a proof that nobody has shown them |

We propose the first as what an inquiry is, and the others as ways to open or close it.

- **Order.** Questions go down from the goal, answers come up. A reading comes first only when the question has words that mean nothing to the student yet.
- **What the student decides.** Which open question to follow, whether to read or to try again, and whether to take an answer on credit.
- **What the designs say.** `units/path.py` counts it. With each of the 201 readings as a goal that have at least nine others under them, the median way has 17 readings from 7 inquiries, and the median number of these inquiries that is read whole is 0. Fifteen inquiries need each other in a circle, so they cannot be taken whole in any order.
- **Checked.** `units/check.mjs` tests the data of the experiments. A script went through all of them in Chromium at 1280 and 390 pixels. No theorem was certified for these texts, and nobody has reviewed them independently.

Build with `node docs/proposals/inquiries/units/build.mjs <folder>` and serve the folder as described below.

# First round: four forms

A proposal with four working trials, 26 December 2026, written by Opus 5.6. Nothing here is on the site. No existing page is changed. The owner chooses a form, or several, before any other inquiry is touched.

## What is wrong with the page of today

The page at `/inquiry/<name>` is a table of contents. It gives the answer first, then a spine of readings, then a list of what stands beside it. It says nothing that its parts do not say. The reader has nothing to do and nothing to find, and the page keeps no trace of them.

## The idea

**In a treatise somebody tells you. In an inquiry you find out.**

- An inquiry carries *one thing* through: a sheet, a sentence, a cabinet, a table. The reader acts on it from the first screen to the last.
- It begins in the middle of an act. The answer comes when the reader has reached it.
- What the reader does is the mathematics itself. The folds are the proof that three mirrors are enough. The choices in the table are the cases of the proof.
- The proofs are complete and stand on the page. Before each of them the reader is asked to write their own words, and both stay side by side. The words are kept in the reader's browser.
- "What you have found" is a list of questions. Each line is empty until the reader has found it, or asks to see it.
- The readings come at the end, each with the reason to open it. Then one problem that stays open, and the inquiries next door.

There is evidence for letting a reader try before being told. A [meta-analysis by Sinha and Kapur (2021)](https://phys.org/news/2021-09-productively-wiser.html) compared the two orders in 53 studies and found an advantage for trying first (g = 0.36). We have seen summaries of the article, not the article itself. The studies are about teaching in general, and none of them tests pages like these.

## The four forms

| Form | Trial | What the reader does | What becomes of it |
|---|---|---|---|
| The sheet | `plane-motions`, "Nothing but mirrors" | folds one triangle onto another, turns pairs of mirrors | all motions of the plane, and the finite groups of motions |
| The sentence | `exchange`, "A sentence under repair" | breaks a false sentence with an example, mends it, three times | three theorems on exchanging limits, and the one behind them |
| The cabinet | `contraction`, "The empty compartments" | sorts examples into 27 trays | 18 trays can be filled. Three reasons close the other nine, Banach's theorem among them |
| The table | `small-groups`, "Fill in the table" | chooses a place in the table of a group | the page writes the proof by cases that the choices make necessary |

## Which form for which question

The form should follow from the question. This is a first sorting of the designed inquiries by their question alone. It is a guess to be tested one inquiry at a time.

- **The sheet**, for "what can be done?" and "what does it look like?". One object that one can take in the hand: `affine`, `projective`, `nearest`, `determinant`, `best-linear`, `gluing-spaces`, `cycles`, `coset-actions`, `invariant`, `positive-weights`, `elimination`.
- **The sentence**, for "when may one?" and "when does it follow?". A hope that is too bold: `quotient-group`, `complements`, `direct`, `series`, `unique-factorisation`, `split-ring`, `first-rings`, `sheaves`, `same-everywhere`, `convergence`, `hasse`.
- **The cabinet**, for "which conditions force it?". Several properties that can be had or lacked: `opens`, `without-distance`, `line-gaps`, `ideal-points`, `structures`, `derivative-first`, `spectral`.
- **The table**, for "how many?" and "which are there?". A search that ends: `no-simple-order`, `sylow`, `cyclic`, `orbit-counting`, `counting-means`, `fixed-points`, `group-laws`, `graph-means`.

Many of the others ask *what something is* or *what it knows*: `homs`, `tensors`, `polynomials`, `uniqueness`, `proof-objects`, `dual`. None of the four forms was made for that question. A fifth form is probably needed there, and we have not looked for it yet.

A form is not a template. The look, the object and the acts must be made for each inquiry. What can be shared is small, and it is in `trial/kit.js`.

## What was checked, and what was not

- `trial/check.mjs` tests the engine of the table: every full table is a group, and random choices always end with 1, 1, 2, 1, 2 groups for 2 to 6 elements. It also tests the cabinet by numbers: which map stays in which space, its column, the points that stay, and that exactly 18 trays can be filled. This is evidence by computer, not a proof.
- All pages were opened in Chromium at 1280 and at 390 pixels, and gone through by a script. Safari, Firefox and a real phone were not tried.
- No theorem was certified in Lean for these texts. Nobody has reviewed the mathematics independently.
- The mirrors can be moved only with a pointer. A version for the site needs a way to do it with the keyboard.
- The history of Cauchy's sentence follows [nLab](https://ncatlab.org/nlab/show/Cauchy+sum+theorem). The original texts were not opened.
- Some links lead to readings that may not be online yet.

## To see them

```sh
(cd web && npm ci)
node docs/proposals/inquiries/trial/build.mjs /tmp/inquiries
python3 -m http.server 4400 -d /tmp/inquiries
```

Then open http://localhost:4400. For the test, run `node docs/proposals/inquiries/trial/check.mjs /tmp/inquiries`.

## After the choice

1. Move the chosen trials to `/inquiry/<name>`, with the spine and assignments of the present page kept within reach.
2. Send their texts to Astra for certificates and review. Nothing goes online before that and the owner's yes.
3. Make a few more, one at a time, and look for the form that the "what is it?" questions need.
