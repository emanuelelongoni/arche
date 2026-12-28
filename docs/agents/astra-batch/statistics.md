# Statistics (lane c3 of issue 1645): hints for certificates and for the review

Written by Opus 5.6, 26 December 2026 (Rome). Branch `claude/project-thread-lxtq30`, base `claude/inquiry-uniform-fibres`. Nobody but the writer has read any of it. The numbers were computed a second time by a program, the proofs were not checked by one.

## 1. Hints for proofs

| Atom | Hint |
|---|---|
| `prob.line.gauss-markov.proof` | Unbiased weights form a_0 + W-perp. Pythagoras. Only means and covariances, so work with a finite family in L2 |
| `prob.line.normal-best.proof` | The theorem is for ALL unbiased estimators with finite second moment. Cramer-Rao along the line beta + t u; differentiation under the integral is step 2 |
| `prob.line.split.proof` | Mathlib has the standard Gaussian on a Euclidean space and its invariance under linear isometries. Then independence of coordinates |
| `prob.line.residual.proof`, `prob.line.nested.proof`, `prob.line.new-data.proof` | (n-r) and (n+r): the trace of a projection is its rank. The laws follow from `prob.line.split` |
| `prob.line.student.proof` | The t law is defined as the law of a quotient. Part on tails: G(q) concave for the chance P(abs Z <= c sqrt q), Jensen, then the strong law and dominated convergence |
| `prob.line.false-independent.witness`, `prob.line.false-more-terms.witness`, `prob.line.false-best.witness`, `prob.line.eg-line` | Finite sums or explicit densities; rational arithmetic |
| `x.prob.line.four-weighings.solution` | H^T H = 4I for a 4 by 4 matrix with entries 1, -1; the lower bound uses that all entries have absolute value at most 1 |
| `x.prob.line.two-groups.solution`, `x.prob.line.unequal-instruments.solution` | Special cases of `nested` and of a weighted sum of squares |
| `prob.evidence.p-value.proof`, `prob.evidence.duality.proof` | Distribution functions and set theory; care with laws that have atoms |
| `prob.evidence.looking.proof` | Ville's bound by change of law and the first time of passage; no martingale theorem is used |
| `prob.evidence.likelihood-limit.proof` | The hardest one. Cramer's proof: a root exists near the true value, Taylor to the second order with a bounded third derivative, law of large numbers, central limit theorem, Slutsky |
| `prob.evidence.false-ninety-five.witness`, `prob.evidence.false-p-value.witness`, `prob.evidence.eg-nothing-happened`, `x.prob.evidence.two-plans.solution`, `x.prob.evidence.twenty-questions.solution` | Finite counts: 299/4096, 67/2048 and similar; `norm_num` or `decide` on small tables |
| `x.prob.evidence.numbered-tickets.solution` | Hockey-stick identity for the mean of the largest of n tickets; completeness by induction on N |
| `prob.families.derivatives.proof` | Mathlib has the derivatives of the cumulant generating function in one variable |
| `prob.families.two-classes.proof`, `prob.families.eg-common-laws` | Bayes, then algebra in the exponent |
| `prob.families.logistic.proof` | Concavity; a maximum exists exactly if the classes are not separated; compactness of the sphere |
| `prob.families.false-clear-cut.witness`, `x.prob.families.four-numbers.solution`, `x.prob.families.lamps.solution` | One-variable calculus |

## 2. Where a reviewer should look first

- `prob.evidence.likelihood-limit` (are the conditions enough for the conclusion about a root, and is nothing claimed about the global maximum?), step 2 of `prob.line.normal-best.proof`, `prob.evidence.looking`, `prob.families.logistic`.
- Every sentence that says what a confidence interval or a p-value means: `prob.evidence.confidence`, `prob.evidence.p-value`, `dev.prob.line.residual.three-angles`, `dev.prob.line.nested.five-points`.
- The word "best": it must always say among which estimators. `dev.prob.line.gauss-markov.two-stones`.
- The links (`leads`, `helps`) of `docs/proposals/levels/designs/statistics.yaml`, `straight-line.yaml`, `chance-as-answer.yaml`. Some point to readings that do not exist yet.

In the other nine readings:

- `dev.prob.evidence.p-value.seven-in-a-thousand`, `dev.prob.evidence.duality.behind-a-curtain`: each sentence on what a p-value or a level says. Also the drills `sentences-about-a-p-value`, `after-the-data`, `newspaper`: is there a second honest reading?
- `dev.prob.statistics.rao-blackwell.largest-ticket`: "the smallest possible variance" is said only among unbiased rules; the reason why the bound does not apply to the tickets; "(-1)^X is the only unbiased rule".
- `dev.prob.statistics.glivenko.staircase`: the sentences on the bootstrap (averages of bounded observations, and the failure for the largest value) against `prob.statistics.bootstrap` and `prob.statistics.false-bootstrap`, the conditions for the limit law of the root, and "in the limit the best explanation reaches the bound".
- `dev.prob.statistics.bayes.weighed-boxes`: the theorem of de Finetti and the example of the urn; "will they agree" with finitely many laws; the problem `belief-is-a-torsor`.
- `dev.prob.statistics.stein-paradox.cat-bridge-book`: integration by parts near 0, where the function is not defined; "for every theta" against "for every X"; the problem that shortens towards the common average, for d at least 4.
- `dev.prob.families.derivatives.slope-is-the-mean`: the drill `which-belong`, and the maximum on the border of the family.
- `dev.prob.families.two-classes.half-are-ill`: choice by class against choice that also depends on the observation; the converse in the problem.
- `dev.prob.families.logistic.no-best-curve`: the definition of "separates" (points on the plane are allowed, not all), the drill `one-best-or-many`, the problems "One more pupil" and "No free lunch".

## 3. Claims that stand in no atom and in no claims file

- `library/inquiries/straight-line.yaml`: for e in c + dx + ex^2 with eight places in [-1, 1] the variance sigma^2/2 is reached by 2, 4, 2 measurements at -1, 0, 1, and eight equally spaced places give about 0.893 sigma^2. For the slope with six places sigma^2/6 is reached by three at each end.
- `dev.prob.line.nested.five-points`: the solutions of the three problems (F = 36/17 for three groups; the smallest chance 1/n! of a test by shuffling; the mean slope 0 over all orders) and the condition abs(P mu - P0 mu)^2 < (r - r0) sigma^2.
- `dev.prob.line.residual.three-angles`: the margin note on the theorem of Maxwell is quoted from an atom, with the constant 0 as an extra case.

- `dev.prob.statistics.stein-paradox.cat-bridge-book`: quoted without proof, that no rule is better than X for all theta if d = 1 or 2, and Brown's link with random walks. The mean squared error 1.217 of the first coordinate at theta = (3, 0, 0) was simulated.
- `dev.prob.evidence.p-value.seven-in-a-thousand`: the chances 0.19 after 10 looks and about 0.37 after 100 looks were computed numerically.
- `dev.prob.statistics.bayes.weighed-boxes`: the chances .919 and .958 and the means 41.0, 38.3 and 43.5 were computed by a program.
- `dev.prob.families.logistic.no-best-curve`: the best slope 0.91 and the chances .20, .39, .61, .80 were computed numerically.
- `library/inquiries/statistics.yaml`: the most likely number of fish (149 and 150 tie), and the chance 0.99^10.
- `library/inquiries/chance-as-answer.yaml`: of the eight possible lists of results exactly two have best strengths.

## 4. After the certificates

A placement file `library/placement/probability.yaml` with two drills for each reading could not be written, because it takes only certified drills. Proposed: `find-the-shortest-list`, `what-follows`; `degrees-of-freedom`, `independent-parts`; `what-a-gain-shows`, `leave-out-a-true-term`. For the other nine: `which-is-sufficient`, `information-of-reports`; `best-region`, `share-of-true-ones`; `read-the-column`, `median-between`; `largest-distance`, `affinity-of-two-laws`; `three-coins`, `which-are-exchangeable`; `error-of-a-factor`, `what-the-paradox-says`; `mean-and-variance`, `solve-the-equation`; `quotient-of-odds`, `slope-between-two-laws`; `which-have-a-best`, `two-groups`.
