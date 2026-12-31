# Why it takes three: guessing means, flat hills and walkers

December 2026. Three readings on statistics and one note of an inquiry took four facts on trust. This note says which of them were proved already, and what was written to close the gap. Written by Opus 5.6. The new entries are drafts, without a Lean certificate and without an independent review.

## Proved already

| Fact | Where |
|---|---|
| A sum of independent errors with the same law, the mean 0 and a finite positive variance passes the borders ±c√n again and again, with probability 1 | `prob.evidence.looking` (a). The proof uses `prob.limits.clt` and the zero-one law of Kolmogorov, `prob.limits.zero-one`. The limit superior of S_n/√n does not depend on the first errors, so the law of Hewitt and Savage is not needed |
| A root of the likelihood equation that comes near the truth misses it by about 1/√(nI) | `prob.evidence.likelihood-limit` (b), with all conditions |
| For normal errors no rule that is right on average has a smaller variance than the average, or than least squares | `prob.line.normal-best` |

## Written here

| Fact | Entries |
|---|---|
| For one or two normal means no rule is better than the observation, and no other rule is as good for every value of the means | `prob.statistics.two-means`; by another way for one mean `x.prob.statistics.one-mean` |
| The gain of any rule, averaged with the weights u², is at most 4σ⁴ times the integral of \|∇u\|² | `prob.statistics.gain` |
| Functions that are 1 on a ball can have an arbitrarily small energy in dimensions 1 and 2, and not in higher ones | `ana.potential.cheap-fences` |
| No rule has a smaller worst risk than the observation, in any dimension | `prob.statistics.worst-case`, `x.prob.statistics.fenced-mean` |
| What it means that one rule is better than another | `prob.statistics.risk`, `prob.statistics.false-unbeaten`, `x.prob.statistics.no-overshoot` |
| Hardy's inequality in every dimension from three on, as a limit of Stein's paradox | `x.prob.statistics.hardy` |
| The reading "Why does it take three?" | `dev.prob.statistics.two-means.flat-hills` |

## Where the arguments come from

- The result for one mean is due to J. L. Hodges and E. L. Lehmann, *Some applications of the Cramér-Rao inequality*, Proceedings of the Second Berkeley Symposium (1951), 13-22, and the method of comparing with priors to C. R. Blyth, *On minimax statistical decision procedures and their admissibility*, Annals of Mathematical Statistics 22 (1951), 22-42. The result for two means is in C. Stein, *Inadmissibility of the usual estimator for the mean of a multivariate normal distribution*, Proceedings of the Third Berkeley Symposium 1 (1956), 197-206. These papers were not read here. That each of them holds the result named is taken from later surveys.
- The proof by the bound for the gain was worked out here from the definitions. It is a form of Blyth's method in which the integration by parts is done for the unknown mean, so that nothing is asked of the rule but that it is measurable. It is probably known. No claim of novelty is made.
- L. D. Brown, *Admissible estimators, recurrent diffusions, and insoluble boundary value problems*, Annals of Mathematical Statistics 42 (1971), 855-903, connects such questions with random motions that return. It is mentioned as history. No argument uses it.
