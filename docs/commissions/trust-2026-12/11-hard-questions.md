# Hard questions: what was taken on trust

Written by Opus 5.6 on 28 December 2026. The owner, that day: whenever a text has to say "on trust", lower-level units are written that prove the claim. This list serves four inquiries: `hard`, `matching-c`, `share-secret` and `fixed-points`.

| Claim in a text | Entry |
|---|---|
| `hard`: whatever our usual computers do can be done with a strip of paper, and the number of steps grows at most to a fixed power | `logic.complexity.same-easy`, for the machines of `logic.complexity.memory` |
| `hard`: if not everything that is quickly checked is easy, there are questions in between (Ladner, 1975) | `logic.complexity.between` |
| `matching-c`: the question for three sides belongs to the hardest ones (Karp, 1972) | `logic.complexity.three-sides` (a) |
| `share-secret`: there is a way for every rule, with very many masks | `prob.sharing.every-rule` |
| `share-secret`: for some rules a share must be longer than the secret by a factor of about n / log n (Csirmaz, 1994) | `prob.sharing.long-shares` (b) |
| `fixed-points`: the corridor to the second round trip can be extremely long (Krawczyk, 1999; Cameron, 2001) | `comb.corridors.long`; Smith's theorem with Thomason's corridor is `comb.corridors.second-cycle` |

News of research in the same texts, which wants a source and not a proof:

- That for all rules the best known methods need shares of exponential length: Applebaum and Nir, CRYPTO 2021, 1.5^(n+o(n)). A preprint of 2026 (IACR ePrint 2026/1667) announces 2^(0.494n+o(n)).
- That no fast method for the second round trip is known.

## Sources

The proofs are written for this library. They follow known ideas:

- Ladner's theorem in the form with holes, after the original of 1975 (Journal of the ACM 22).
- Matching three sides: the wheels are those of Garey and Johnson, *Computers and Intractability*, 1979. They are used here with clauses of any length.
- Every rule can be kept: Ito, Saito and Nishizeki, 1987.
- Long shares: L. Csirmaz, *The size of a share must be large*, EUROCRYPT 1994 and Journal of Cryptology 10 (1997). The staircase is said for any rule, as an entry of its own.
- The long walk: the graphs here are our own. Looked at: L. Zhong, Bull. Aust. Math. Soc. 98 (2018), who puts copies of a graph into each other, and M. Briański and A. Szady, arXiv 1903.02515. Krawczyk's and Cameron's papers were seen only through these two.
