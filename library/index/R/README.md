# Roman · Ring Theory (2022)

[Open obligations by ticket](gaps.md) · [Edition and counts](edition.json)

Look up a place with `python3 tools/source.py R.x6.2` or read in reverse with
`python3 tools/source.py ring.divisors.ring`. Each chapter has an editable JSON
file and a generated page. Change the entry and its gap group together, then
run `python3 tools/book_index.py --write` and `python3 tools/book_index.py --check`.

## Reading the matches

The 64 tables under #408 are the baseline, revised after review in #598. Exact means the
same hypotheses and conclusion, possibly in one clause. Stronger requires a
specialisation. Partial may cover only one implication or a related example.
Missing records a search that found no match. A match can concern the corrected
claim. Each ticket should check its print reports against the pages.
A statement match alone does not set an exercise or establish a proof route.

The route columns count recorded comparisons only. Pending means
the route still needs checking. Links alongside a comparison identify the
ticket's matches, which may be statements or problems rather than separate proofs.
A blue answer is located at exercise level. Its page span applies to the whole
response and does not imply that it solves each part. A source map links to an
existing reading of the passage or task. The first entry in an overlapping
passage carries the link.

<!-- table -->
| Chapter | Entries | Exact | Stronger | Partial | Missing | Exercise parts that a problem atom sets | Questions to the reader that a problem atom sets | Printed proofs held by the same route | Printed answers held by the same route | Closest match has a linked Lean certificate | Closest match has Lean named only in a comment | Faults in print |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| [1. Ring operations and subrings](chapter-1.md) | 157 | 91 | 25 | 13 | 28 | 24 of 37 | 0 of 0 | 24 of 30 | 20 of 22 | 88 of 157 | 11 of 157 | 36 |
| [2. Ideals and quotients](chapter-2.md) | 133 | 122 | 11 | 0 | 0 | 38 of 38 | 1 of 1 | 49 of 51 | 33 of 38 | 114 of 133 | 1 of 133 | 48 |
| [3. Ring maps and congruences](chapter-3.md) | 60 | 51 | 2 | 4 | 3 | 21 of 27 | 0 of 0 | 16 of 17 | 14 of 18 | 48 of 60 | 0 of 60 | 16 |
| [4. Domains and fractions](chapter-4.md) | 101 | 97 | 4 | 0 | 0 | 30 of 30 | 0 of 0 | 23 of 24 | 30 of 30 | 82 of 101 | 0 of 101 | 40 |
| [5. Factorisation and Euclidean norms](chapter-5.md) | 81 | 78 | 3 | 0 | 0 | 18 of 18 | 0 of 0 | 38 of 41 | 16 of 18 | 69 of 81 | 0 of 81 | 33 |
| [6. Polynomials](chapter-6.md) | 149 | 140 | 9 | 0 | 0 | 35 of 35 | 0 of 0 | 52 of 61 | 25 of 34 | 116 of 149 | 1 of 149 | 58 |
| [7. Chain conditions](chapter-7.md) | 52 | 46 | 6 | 0 | 0 | 12 of 12 | 0 of 0 | 25 of 25 | 10 of 11 | 42 of 52 | 0 of 52 | 17 |
| [Appendix A. Background](chapter-A.md) | 29 | 26 | 3 | 0 | 0 | 0 of 0 | 0 of 0 | 7 of 7 | 0 of 0 | 12 of 29 | 0 of 29 | 4 |
| [Appendix B. Ordered sets](chapter-B.md) | 67 | 57 | 4 | 5 | 1 | 18 of 20 | 0 of 0 | 15 of 15 | 0 of 0 | 2 of 67 | 2 of 67 | 17 |
| [Front and back matter](chapter-F.md) | 7 | 4 | 0 | 3 | 0 | 0 of 0 | 0 of 0 | 0 of 0 | 0 of 0 | 0 of 7 | 0 of 7 | 3 |
| **Whole book** | 836 | 712 | 67 | 25 | 32 | 196 of 217 | 1 of 1 | 249 of 271 | 148 of 171 | 573 of 836 | 15 of 836 | 272 |
<!-- /table -->

## Conventions

* **Associates** differ by a unit factor. Mutual divisibility alone can be weaker. The existing `ring.factors.associates` uses that weaker convention. Check the meaning before citing it (#420).
* **Relatively prime** nonzero elements have only units as common divisors. Check for a Bézout hypothesis before concluding that they generate the unit ideal.
* **Zero divisors** exclude zero. A nonzero element can annihilate a nonzero factor on either side. Check which side the element occupies.
* **Simple** excludes proper nonzero two-sided ideals. Roman adds nonzeroness separately in the field criterion. Check it when using a definition that excludes the zero ring.

Rings have a two-sided identity unless qualified. The zero ring is allowed.
Commutativity requires a hypothesis.

## Counting the pages

The chapter totals in the edition file count coloured result and example headings,
black exercise numbers, top-level lettered prompts and exercises with blue answers.
The chapter files list the labels and explain additional editorial subdivisions.
There are 142 result headings, 99 example headings and 168 exercises. The 217
exercise entries include subtasks. F collects seven units outside the chapters.

* On PDF 37 the blue 7 answers 1.6. There is no prompt 1.7.
* PDF 81 prints 2.16 in Chapter 3. Use `R.t2.16.in-chapter-3`.
* PDF 121 and 134 refer to Example 4.9 on PDF 92–93. Neither is a fresh example heading.
* On PDF 175 the repeated b is `R.x6.2.b-second`. The answer begins under 1. On PDF 179 the response to 6.17 begins under 16.

## Cluster plan

#409 and #475 add no atoms. Each row assigns new work to one topic. Existing
atoms stay where they are. In particular, keep the seven atoms of `ring-coprime`
in place. Plan no additions to `forced-maps` (36) or `wedderburn` (104) unless
a unit belongs specifically to their subject. The families in #443 belong in
`ordered-sets` because indexed sets and their products require no group operation.

The two numbers after each ticket count **untitled atoms in its original table /
those first reached here** in #408 order. These are distinct ring, field,
linear algebra and geometry IDs within each ticket, including problems.
Group citations and techniques are excluded. There are 180 first assignments.

“Now” counts atom files before the chapter work. To estimate the final size,
allow a problem and solution for each exercise still to set, one atom for each
partial or missing unnumbered item, and two for each other partial or missing
unit. Allow one further proof where a held result lacks the printed route.
Count each unit once. These estimates may change through reuse or splitting.
Revisit the topic boundary before a cluster passes about 150 atoms.

| Cluster | Tickets (untitled / first) | Now | Estimated final |
|---|---|---:|---:|
| `ring-identities` | #410 (11/11), #412 (0/0), #421 (3/3) | 8 | 73 |
| `zero-divisors` | #415 (9/6), #416 (2/2) | 37 | 63 |
| `sequence-rings` | #411 (2/2), #413 (6/6) | 49 | 89 |
| `residues` | #414 (1/1) | 52 | 70 |
| `ring-maps` | #417 (9/9), #422 (3/3), #427 (3/1), #431 (3/2) | 0 | 80 |
| `ring-divisibility` | #418 (4/4), #419 (2/2), #420 (1/0) | 0 | 32 |
| `ring-ideals` | #423 (4/2), #428 (10/9), #430 (5/3), #444 (4/4) | 0 | 68 |
| `quotient-rings` | #426 (2/2), #435 (1/1) | 0 | 40 |
| `maximal-ideals` | #429 (2/1), #432 (0/0), #446 (2/1) | 0 | 52 |
| `ring-spectrum` | #434 (6/6), #445 (3/1) | 33 | 80 |
| `ring-crt` | #433 (4/3), #436 (5/1) | 8 | 39 |
| `quadratic-rings` | #437 (16/5), #459 (1/0), #462 (3/1) | 0 | 61 |
| `ring-factors` | #438 (8/3), #455 (2/1), #456 (5/4) | 6 | 60 |
| `gcd-domains` | #439 (3/2), #440 (2/0), #452 (1/0) | 0 | 77 |
| `fractions` | #453 (12/11), #454 (4/0) | 0 | 30 |
| `ring-euclid` | #457 (4/3), #458 (2/1), #460 (0/0), #461 (3/0) | 5 | 76 |
| `polynomial-rings` | #424 (11/4), #425 (1/1), #441 (1/1), #442 (0/0), #463 (2/2) | 0 | 78 |
| `ring-content` | #464 (7/1), #465 (10/6) | 29 | 71 |
| `ring-splitting` | #467 (9/7), #468 (19/16), #469 (10/6) | 28 | 90 |
| `ring-reduction` | #470 (5/5), #471 (6/5), #472 (0/0) | 28 | 82 |
| `ideal-chains` | #447 (11/6), #448 (0/0) | 46 | 74 |
| `artinian-rings` | #449 (1/0), #450 (0/0), #451 (0/0) | 0 | 50 |
| `ordered-sets` | #443 (3/3), #473 (1/0), #474 (0/0) | 0 | 20 |
