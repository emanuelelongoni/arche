# Inquiries: what they are, and forms for them

## Third round: two inquiries at full length

27 December 2026, Opus 5.6. The owner's main criticism of the experiments was that they are too brief. They asked for pilots several times as long, up to ten times, in style and substance between a treatise and a reading. There are two in `pilots/`. The owner's judgment, the same day: "Now, *this* is world-class." So they are the model for inquiries. How many to write next, and what goes online, is not decided.

| Pilot | Question | Design | Words | Tasks | Pieces |
|---|---|---|---|---|---|
| One is left over | When does a number prove that a thing is there? | `fixed-points` | about 10,600 | 31 | 7 |
| Again and again | When does repeating a step lead to a solution? | `contraction` | about 8,000 | 33 | 7 |

A formula counts as one word. For comparison, the median reading has about 3,000 words in its source file, the treatises 1,900 to 3,700, and the text files of the earlier experiments 900 to 5,000 with their code.

**What they take from each side.** From a treatise: one question carried from the first page to the last, theorems with full proofs, and matter from several subjects. From a reading: small steps, a task before almost every proof, and hints that open one after the other. What is their own: the reader answers the question of the inquiry four times, and each time sees what they wrote before.

- Each has seven chapters, each a sitting. The last has four problems, what is still open, and our answer beside the reader's.
- They stand on their own. A reading is linked where a reader may need more, with the reason to open it.
- They go beyond the designs. The first also holds the two squares theorem with its windmills, Sperner, Brouwer and Smith. The second also holds Kepler's equation, the slow walk of the sine and the first doubling. The library has atoms with a certificate for many of these already.
- `*On trust:*` marks what is said without a proof.

**Checked.** `pilots/check.mjs` tests the links, the text and, by numbers, what the pieces and many sentences say: for example that recutting keeps the outline of every windmill below 120, that the walk first misses some windmills at 229, and the numbers of presses. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script.

**Not checked.** No sentence of the pilots has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.

**What makes the form.** For whoever writes the next one:

1. One question, which a reader can begin to answer on the first page and cannot finish there. It is asked four times, and the earlier answers stand beside the new one.
2. About seven chapters, 8,000 to 11,000 words. Each chapter has its own question, which the one before has made necessary.
3. It begins with something in the hand that needs no knowledge: thirteen points, a key on a calculator.
4. The reader tries before nearly every proof. The hints go up in steps, and our answer is complete. A failed attempt is kept when it teaches (the pairing that says nothing, the step that runs away).
5. The same idea returns in subjects that seem to have nothing to do with each other, and each return adds something.
6. A piece to work with stands where it is the mathematics, and its text answers what the reader does. Seven in each pilot.
7. A chapter on where the idea ends: what fails, what stays silent, what is slow.
8. At the end four problems in which the reader has to choose the set or the step, what is still open, and our answer to the question.
9. Readings are linked with the reason to open them. The inquiry must be understood without them.

**Before the two can go online**

- *A place on the site.* The page `/inquiry/<name>` shows a list of readings today. It needs the chapters, the tasks and the pieces, and the answers have to be kept with the account like others.
- *Links to certificates.* Among others these have an atom with a certificate in the library: Banach's theorem and its forms for powers and for a compact space, Picard's theorem, Newton's method, Kepler's equation, period doubling, self-similar sets, Sperner's lemma, Brouwer's theorem, Cauchy's theorem, the congruence for fixed points, the centre of a $p$-group, Wilson's and Fermat's congruences, Chevalley and Warning. Each has to be compared with the sentence of the pilot.
- *Without an atom, as far as a search by name shows.* The two squares theorem by windmills with its walk and the case of numbers that are not prime, Smith's theorem, the rate of the repeated sine, the estimate for collages, the doubled angle in Newton's method for $x^2 + 1$.
- *Astra's review* of both texts, and the owner's word.

**Sources for names and years.** Looked up on 27 December 2026. The originals were not opened.

| Sentence | Source |
|---|---|
| Fermat's letter to Mersenne (1640), Euler's proof (letters of 1747 and 1749) | [Euler, Goldbach and "Fermat's Theorem"](https://arxiv.org/abs/1310.6605) |
| Zagier 1990 after Heath-Brown, Spivak's windmills | [Chan](https://arxiv.org/abs/2112.02556), [Dubach and Mühlböck](https://arxiv.org/abs/2103.11389) |
| Sperner 1928, his aim, and the later use | [The lemmas of Alexander and Sperner](https://arxiv.org/abs/1909.00940) |
| Smith's theorem, Thomason 1978, long walks | [Zhong, on Thomason's algorithm](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2D6025D2237FD5C298CA04F961B3D09C/S0004972718000242a.pdf/the-complexity-of-thomasons-algorithm-for-finding-a-second-hamiltonian-cycle.pdf) |
| McKay 1959 | [nLab](https://ncatlab.org/nlab/show/Cauchy+group+theorem) |
| Wielandt 1959 | [Kayll, CMS Notes](https://notes.math.ca/en/?p=15905) |
| 49,487,367,289 groups of order 1024 | [Burrell](https://www.tandfonline.com/doi/full/10.1080/00927872.2021.2006680) |
| Erdős 1947, by counting | [Alon's notes](https://www.tau.ac.il/~nogaa/PDFS/notices.pdf) |
| Hutchinson 1981 | [Hutchinson operator](https://en.wikipedia.org/wiki/Hutchinson_operator) |
| Cayley 1879, and the common border | [Jacobsen and others](https://ejde.math.txstate.edu/conf-proc/15/j1/jacobsen-tex) |
| Bessaga 1959 | [A converse to Banach's theorem](https://arxiv.org/abs/1702.07339) |
| $3n+1$ tested up to $2^{71}$ | [Barina 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0) |
| Eccentricity of Mars and of Halley's comet | [NASA](https://nssdc.gsfc.nasa.gov/planetary/factsheet/marsfact.html), [Wikipedia](https://en.wikipedia.org/wiki/Halley%27s_Comet) |

Still without a source: the class of problems of the kind "find another end", the first ranking of web pages, and that the walk of chance comes near every point.

Build with `node docs/proposals/inquiries/pilots/build.mjs <folder>`.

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
