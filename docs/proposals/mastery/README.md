# Drills, and pages that lead to mastery

**Status: 24 December 2026. A proposal by Opus 5.6, with a working prototype. The owner asked for prototypes to compare and refine; nothing here is built into the site, and no page of the library has changed. The mathematics of the exercises has not been reviewed by another agent, and no exercise has a Lean certificate.**

The prototype is in [`prototype/`](prototype/). Serve that folder (`python3 -m http.server` in it) and open the page.

## What each level is for

The seven [capabilities](../../vision/gluing-trial.md#the-capabilities-defined) divide the work by themselves, once one sees that a page about one thing has already named the tool.

| Level | It should leave the student able to | Its exercises |
|---|---|---|
| 0, a page | **state** it, **recognise** it among near misses, **apply** it, **reconstruct** its proof, **explain** each assumption | Name the thing, vary the case |
| 1, a reading | follow one question to its answer, and **select** the fact that a problem needs | Draw on several pages and do not say which. The student answers first and names the fact afterwards |
| 2, an inquiry | see one idea in things that look different, and see where it stops | Set side by side what separate readings have shown |

So `select` is never recorded from a level-0 page. The `able` lines of the inquiry designs (pull request 1208, `docs/proposals/levels/designs/`) say what a reading should leave one able to do; they are the natural source of level-1 exercises, and nothing here replaces them.

## A drill is a family, not a list

The prototype has 22 kinds of exercise. Ten are families: they make a new case on demand, with a key that is computed, a reason with the actual numbers in it, and a first hint. The other twelve are written: true-or-false claims, the two proofs, recall. Families answer three needs.

1. **Plenty.** Practice does not run out, and review meets a new case, not a remembered one ([exercises report](../../research/exercises.md), F14).
2. **Certificates that keep pace.** A fixed exercise needs a certificate each. A family needs one theorem: for all values of its parameters the key is right. This is a proposal; none has been written.
3. **Sharing.** Four small groups and a dozen forms of question serve most of elementary group theory. A new page mostly needs a choice of families, not new code.

The forms are: a number, a choice, several marks, lines to put in order (marked against what depends on what, so every sound order passes), a witness to construct, and recall compared by oneself.

## What a page offers besides drills

| Feature | Formula | Definition |
|---|---|---|
| A picture that computes | Each element of the group stands over the point it carries $x$ to | Rows are left cosets, colours are right cosets; normal means one colour in each row |
| The proof, asked where an assumption is used | yes | yes |
| Without a word | What is left of it when an assumption goes, with an example | What the definition becomes when a word changes |
| Neighbours | What it is mistaken for, with the difference in a sentence | the same |
| Recall | The page covers itself while one remembers | the same |
| In your own words | One writes, then compares with three points | the same |

## Three versions of the page

| Version | It bets that | It risks |
|---|---|---|
| **In the text** | Reading and practice belong together; each part asks before one goes on | A long page, exercises far apart |
| **The bench** | Most of a sitting should be work; the system chooses and mixes, the page stands beside | Practising without having read |
| **The leaf** | Seeing what mastery consists of tells one what is missing | A choice before every sitting |

**Recommended:** *In the text* for the first visit and *The bench* from the second, on the same page and the same exercises. The leaf then serves as the small sign of what has been shown, in the list beside the bench and on the tree. The reasons are the report's findings that work teaches more than reading (F15) and that learners mostly take the order they are shown (learning-and-memory, A19); both come from other audiences and other material, so the owner's own use decides.

## What is recorded

Dated events, never a score (R6). *Shown alone* needs different exercises, right and without help, in a row: three for recognising and applying, two for stating, fewer where a family has few cases. A hint, a look at the covered page or a wrong answer starts the run again. One's own judgement is kept but does not count. The numbers are guesses. The prototype keeps the record in the browser and does not yet schedule review.

## What the library can already supply

Counted on `main`, 24 December 2026, 31,922 atoms.

| | Statements | Definitions | Techniques |
|---|---:|---:|---:|
| In all | 6,400 | 973 | 279 |
| Have a proof with three recorded steps or more: *put it together* | 3,246 | | |
| Have a proof that says where each hypothesis is used: *where is it used?* | 2,289 | | |
| Have a named near neighbour: *tell it apart* | 693 | 102 | 259 |
| Have none of these, nor two proofs, a linked example or a linked false claim | 1,969 | 830 | 20 |

Two kinds of drill could therefore be made for about half and a third of the statements without writing anything new, though the recorded steps are summaries and each would have to be read before it is used as a line of a puzzle. Definitions are the gap: they need families that compute, and those have to be made field by field. 734 of the 5,300 problems say what they train.

## What comes next

1. The owner uses the versions and chooses.
2. The chosen page, on ten atoms of the inquiry "Uniform fibres", with level-1 exercises for its written readings. A technique is among the ten, since neither page here is one.
3. An independent review of the mathematics, and the first certificate of a whole family.
4. Growth by the usual factor, along the inquiries as they are completed, and not across the whole library at once.

## Checking

`python3 docs/proposals/mastery/prototype/check.py` reads each generated question afresh and finds its answer by brute force, in Python, sharing no code with the page. It also computes the examples that the written items name. It does not judge wording, the authored verdicts beyond those examples, or the two proofs.
