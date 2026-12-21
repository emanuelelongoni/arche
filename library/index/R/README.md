# Roman · Ring Theory (2022)

[Open obligations by ticket](gaps.md) · [Edition and counts](edition.json)

Look up a place with `python3 tools/source.py R.x6.2` or read in reverse with
`python3 tools/source.py ring.divisors.ring`. Each chapter has an editable JSON
file and a generated page. Change the entry and its gap group together, then
run `python3 tools/book_index.py --write` and `python3 tools/book_index.py --check`.

## Reading the matches

These are the initial judgments from the 64 tables under #408. Exact means the
same hypotheses and conclusion, possibly in one clause. Stronger requires a
specialisation. Partial may cover only one implication or a related example.
Missing records a search that found no match. A match can concern the corrected
claim. The 243 reports about the print still need checking by the owning tickets.
A statement match alone does not set an exercise or establish a proof route.

The route columns count only comparisons supplied in the tables. Pending means
that the table gave no comparison. Links alongside a comparison identify the
ticket's matches, which may be statements or problems rather than separate proofs.
A blue answer is located at exercise level. Its page span applies to the whole
response and does not imply that it solves each part. A source map links to an
existing reading of the passage or task. The first entry in an overlapping
passage carries the link.

<!-- table -->
| Chapter | Entries | Exact | Stronger | Partial | Missing | Exercise parts that a problem atom sets | Printed proofs held by the same route | Printed answers held by the same route | Closest match has a linked Lean certificate | Closest match has Lean named only in a comment | Faults in print |
|---|---|---|---|---|---|---|---|---|---|---|---|
| [1. Ring operations and subrings](chapter-1.md) | 157 | 24 | 22 | 40 | 71 | 4 of 37 | 5 of 16 | 7 of 10 | 19 of 157 | 23 of 157 | 33 |
| [2. Ideals and quotients](chapter-2.md) | 133 | 14 | 0 | 31 | 88 | 1 of 38 | 9 of 22 | 3 of 6 | 17 of 133 | 2 of 133 | 42 |
| [3. Ring maps and congruences](chapter-3.md) | 60 | 5 | 2 | 31 | 22 | 0 of 27 | 1 of 11 | 1 of 9 | 10 of 60 | 3 of 60 | 14 |
| [4. Domains and fractions](chapter-4.md) | 101 | 10 | 5 | 33 | 53 | 0 of 30 | 4 of 12 | 0 of 8 | 23 of 101 | 8 of 101 | 34 |
| [5. Factorisation and Euclidean norms](chapter-5.md) | 81 | 3 | 1 | 17 | 60 | 0 of 18 | 3 of 14 | 0 of 2 | 4 of 81 | 1 of 81 | 29 |
| [6. Polynomials](chapter-6.md) | 149 | 17 | 2 | 46 | 84 | 0 of 35 | 5 of 33 | 0 of 3 | 26 of 149 | 3 of 149 | 55 |
| [7. Chain conditions](chapter-7.md) | 52 | 7 | 3 | 4 | 38 | 1 of 12 | 3 of 5 | 2 of 2 | 8 of 52 | 0 of 52 | 11 |
| [Appendix A. Background](chapter-A.md) | 29 | 22 | 0 | 5 | 2 | 0 of 0 | 3 of 7 | 0 of 0 | 6 of 29 | 0 of 29 | 4 |
| [Appendix B. Ordered sets](chapter-B.md) | 67 | 63 | 1 | 3 | 0 | 18 of 20 | 13 of 16 | 0 of 0 | 1 of 67 | 2 of 67 | 18 |
| [Front and back matter](chapter-F.md) | 7 | 4 | 0 | 2 | 1 | 0 of 0 | 0 of 0 | 0 of 0 | 0 of 7 | 0 of 7 | 3 |
| **Whole book** | 836 | 169 | 36 | 212 | 419 | 24 of 217 | 46 of 136 | 13 of 40 | 114 of 836 | 42 of 836 | 243 |
<!-- /table -->

## Conventions

* **Associates** differ by a unit factor. Mutual divisibility alone can be weaker.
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

#409 and #475 work across the index and add no atoms. Each destination is for
new material. Keep held atoms in place. The counts at planning time cover
distinct untitled ring, field, linear algebra and geometry IDs including problems.
The last column assigns each ID once in #408 order, which differs from numeric order.
Group citations and techniques are excluded. Allow space for separate arguments
and solutions. Split a topic before its inventory would exceed about 150 atoms.

| Ticket | Destination | Untitled held atoms | First here |
|---|---|---|---|
| #410 | ring-identities | 11 | 11 |
| #411 | sequence-rings | 2 | 2 |
| #412 | ring-units | 0 | 0 |
| #413 | power-series | 6 | 6 |
| #414 | residues | 1 | 1 |
| #415 | zero-divisors | 9 | 6 |
| #416 | ring-idempotents | 2 | 2 |
| #417 | subrings | 9 | 9 |
| #418 | integer-divisibility | 4 | 4 |
| #419 | ring-divisibility | 2 | 2 |
| #420 | ring-associates | 1 | 0 |
| #421 | ring-characteristic | 3 | 3 |
| #422 | ring-maps | 3 | 3 |
| #423 | ring-ideals | 4 | 2 |
| #424 | polynomial-degree | 11 | 4 |
| #425 | polynomial-division | 1 | 1 |
| #426 | quotient-rings | 2 | 2 |
| #427 | ring-images | 3 | 1 |
| #428 | ideal-generation | 10 | 9 |
| #429 | maximal-ideals | 2 | 1 |
| #430 | principal-ideals | 5 | 3 |
| #431 | ring-isomorphisms | 3 | 2 |
| #432 | local-rings | 0 | 0 |
| #433 | ring-coprime | 4 | 3 |
| #434 | ring-spectrum | 6 | 6 |
| #435 | ideal-correspondence | 1 | 1 |
| #436 | ring-crt | 5 | 1 |
| #437 | quadratic-domains | 16 | 5 |
| #438 | ring-factors | 8 | 3 |
| #439 | domain-gcd | 3 | 2 |
| #440 | bezout-domains | 2 | 0 |
| #441 | polynomial-gcd | 1 | 1 |
| #442 | polynomial-interpolation | 0 | 0 |
| #443 | set-families | 3 | 3 |
| #444 | matrix-ideals | 4 | 4 |
| #445 | ring-spectrum | 3 | 1 |
| #446 | jacobson-radical | 2 | 1 |
| #447 | ideal-chains | 11 | 6 |
| #448 | hilbert-basis | 0 | 0 |
| #449 | artinian-radical | 1 | 0 |
| #450 | artinian-structure | 0 | 0 |
| #451 | artinian-length | 0 | 0 |
| #452 | gcd-domains | 1 | 0 |
| #453 | fraction-fields | 12 | 11 |
| #454 | localisation | 4 | 0 |
| #455 | unique-factorisation | 2 | 1 |
| #456 | ring-factors | 5 | 4 |
| #457 | ring-euclid | 4 | 3 |
| #458 | euclidean-algorithm | 2 | 1 |
| #459 | quadratic-norms | 1 | 0 |
| #460 | universal-side-divisors | 0 | 0 |
| #461 | non-euclidean-pids | 3 | 0 |
| #462 | gaussian-primes | 3 | 1 |
| #463 | polynomial-functions | 2 | 2 |
| #464 | ring-content | 7 | 1 |
| #465 | gauss-lemma | 10 | 6 |
| #467 | root-extensions | 9 | 7 |
| #468 | ring-splitting | 19 | 16 |
| #469 | multiple-roots | 10 | 6 |
| #470 | ring-reduction | 5 | 5 |
| #471 | eisenstein | 6 | 5 |
| #472 | reciprocal-polynomials | 0 | 0 |
| #473 | order-extrema | 1 | 0 |
| #474 | lattice-operations | 0 | 0 |
