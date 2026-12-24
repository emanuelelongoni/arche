# Handwriting

State on 24 December 2026, by Opus 5.6. The answer box described here is built. How well handwriting is read has **not been measured**: no model has yet seen any.

## The proposal

Readers write mathematics by hand, and the ink stays the original. A model proposes what it says, line by line, each line under its own ink. The reader puts it right and confirms it. Only the confirmed words are reviewed, and a remark of the review shows the handwriting it is about.

| Question | Choice | Why |
|---|---|---|
| What is kept? | The strokes, and beside them the words | Words can be made again from the ink, not the other way round. |
| Who reads it? | The model that reviews, Sonnet 5.6 | It needs no second account, and reads words, formulas and drawings together. |
| What is it told? | Nothing of the exercise or its answer | What it knows of the right answer invites it to put mistakes right. |
| Who has the last word? | The reader, on every line | See the next section. |
| What is sent? | A picture of the paper, when the reader presses the button | Nothing is read in the background. We keep neither the picture nor the reply. |

## Why the reader must check

Models that copy a learner's handwriting tend to correct it, and then the review never sees the mistake. We could read these studies only in the abstracts and excerpts that a search shows, not in full:

- Of 15 models on handwritten school mathematics, each put something right in 42 to 66% of its transcriptions. Instructions to be faithful lowered that by about 4 percentage points ([Seong and others 2026](https://arxiv.org/abs/2604.22774)).
- Ten of ten models read a digit as it was written when asked for it alone, and "repaired" it when they copied the whole equation ([Kawakatsu and Ishiyama 2026](https://arxiv.org/abs/2611.38852)).

So the instructions ask for a faithful copy, but the design does not rely on them. The page also says to the reader what kind of mistake to look for.

## What was not chosen

- **Turning ink into text while one writes**, as the iPad does in text fields. We know of no such conversion for formulas in a web page, and it interrupts thinking.
- **A service that reads strokes**, such as Mathpix or MyScript. It would be a second company, contract and price, and we found no public price for reading strokes. It is the first thing to compare if Sonnet reads badly.
- **The browser's own recogniser.** Safari has none.
- **Sending the picture straight to the reviewer.** It would save a step and hide every wrong reading.

## How it works

`web/README.md`, "Handwriting", describes the code. A page of writing costs about 2 cents by our estimate: up to 4,800 tokens for a picture, and one or two thousand for the reply. One reader may ask 40 times a day.

## Measuring it

1. The owner copies about ten answers from [cases.yaml](../ai-review/cases.yaml) by hand, mistakes included, into the matching exercises on the site. There the right words and the planted mistakes are known.
2. Each is read, compared with care, put right and confirmed.
3. A copy is downloaded from the desk, and `node scripts/measure-reading.mjs <copy>` in `web/` lists every line that had to be put right.

What matters most is whether a planted mistake was corrected, less how many signs were misread. If planted mistakes vanish, the next things to try are reading each line alone, and a second reading to compare with the first. A reader's own handwriting goes into the public test set only if they agree each time.

## Not built

- Reading whiteboards, notes and what is written on pages: choose some ink, and have it read.
- Finding one's handwriting by its words on the desk.
- A photograph of paper.
- Rubbing out by scribbling over something.
- Deciding whether a drawing, such as a commutative diagram, needs more than one sentence.
