# Notes on "Only one way there"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 30 December 2026.

| Sentence | Source, and what was read |
|---|---|
| The list of all positive fractions is named after Calkin and Wilf, 2000. Here numerator and denominator are exchanged from their order | the article "Calkin–Wilf tree" in Wikipedia, opened. The year is that of their paper "Recounting the rationals" |
| Sardinas and Patterson, 1953 | the abstract of Cassaigne and Nicolas, [arXiv 0808.3112](https://arxiv.org/abs/0808.3112), opened |
| The two machines with 2/3 and 3/5, the two histories with 27 steps, and that there is no shorter pair | the same paper, Example 6.6, opened. Calculated again: see below |
| The question for all pairs of upper triangular tables of fractions with two rows and two columns is counted among the open ones, and it is reduced to the question for the machines with any two fractions | the same paper, version 4 of 4 May 2012, open question 8 and section 6.2.1, opened (the title page of the PDF bears the date 18 November 2018). The reduction is by Cassaigne, Harju and Karhumäki, and it is only cited there. A search on 30 December 2026 found nothing newer that settles it |
| Steps with three numbers: no method; 1991; the gap closed thirty years later; more proved in another way before | Birget and Talambutsa, [arXiv 2112.02408](https://arxiv.org/abs/2112.02408), introduction to section 3, opened |
| Steps with two numbers: open | Cassaigne and Nicolas, section 6, opened. Look again before this goes online |
| Lindemann, 1882 | the article "Lindemann–Weierstrass theorem" in Wikipedia, opened |
| Lyndon and Ullman asked about fractions; the theorem on numerators up to 27 except 24 | Kim and Koberda, [arXiv 1901.06375](https://arxiv.org/abs/1901.06375), introduction, opened. There the steps are 1 and q, which is our m with m² = q. For m = s/r this gives the numerator s², in lowest terms, so s from 1 to 5 is covered, and 24 is no square |
| "A long-standing open problem", for all fractions α with −4 < α < 4, July 2026. Our question is the case α = m² | Jang and Yi, [arXiv 2512.20524](https://arxiv.org/abs/2512.20524), version 3 of 31 July 2026, introduction, opened |

That a conjugate number gives an isomorphic group is well known (Kim and Koberda give the example 4 − √2). Nothing here is claimed to be new. Put together for this text: the words as histories that are read from the end, Euclid for numbers and for words, the late agreement as a warning, the one word for all turns and shifts, the small worlds of remainders and how few of them one word deceives, and the rounds with the step 2 sin(jπ/k).

## The library

| Theorem | Entry |
|---|---|
| Going back is the algorithm of Euclid | `nt.division.euclid` |
| Long steps | `grp.free.sanov-subgroup`, for all real m with \|m\| ≥ 2 |
| In a free group two elements with a relation are powers of one (told in try inside) | `grp.letters.one-relation`, and the reading that is linked |
| Multiples of √2 without their whole part come near every number | `nt.approx.kronecker` |
| Every word is noticed by some finite world | `grp.free.residually-finite`, with another proof |
| Two bricks, One past, the remnants, Rounds, The twin | no entry found |

## Told as history, without a proof on the page

The theorem of Lindemann (used in the task "unknown" as an example), the theorems on steps with three numbers, and the theorem of Kim and Koberda. No argument in the main line leans on them.

## What was checked

`check.mjs` runs the pieces' own code: for all pairs of positive whole numbers up to 40 whose greatest common divisor is 1 the way back and the way there again from (1, 1), all words with up to 12 steps, for each pair of different bricks with one to three letters the method against a search through the texts with one to ten letters, which stops at the first text with two readings, all sets of three such bricks by comparing two forms of the method and by counting the readings of each text that it finds, the two long histories with exact fractions, the way home for all pairs except (0, 0) whose numbers have an absolute value of at most 25, all reduced words with up to 7 letters for m = 2 and up to 8 for √2 − 1, the word with 14 letters for 200 random pairs of maps, the law on small worlds for all reduced words with up to 6 letters and all odd primes below 200, the shortest words for 3, for 5, for 7, and for 3 and 5 together, and the rounds for k up to 30.

That no two histories with at most 26 steps give the same map for 2/3 and 3/5 was calculated once by a program in C++. It calculated the number that is added modulo the prime 2^61 − 1 for all words of each length and sorted the results together with the number of steps T. No two agreed. Different remainders belong to different maps. (Words with different numbers of D or T never agree, by the task "slopes".) `check.mjs` repeats this up to 16 steps.

That the shortest word for 3, 5 and 7 together has 16 letters was calculated once with the same function `least`, which takes too long for each check.

Not checked by a computer: the general proofs. No certificate exists yet. The independent reviews by GPT-6.3 Astra and our answers are on pull request 3406.

## Who has read it

Two fresh sessions of Opus 5.6 that did not write it. One reviewed the mathematics and read the corrections again. The other read chapters 3, 4, 6 and 7 as a beginner, on pictures of the page.
