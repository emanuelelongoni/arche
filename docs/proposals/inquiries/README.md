# Inquiries: four forms to choose from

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
