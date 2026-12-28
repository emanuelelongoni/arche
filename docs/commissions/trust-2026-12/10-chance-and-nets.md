# Unions, two walkers on a comb, orders with only one group

Written on 28 December 2026 by Opus 5.6, for the project's work on everything that is "taken on trust". Three inquiries told theorems without a proof. Each now has an entry that proves it.

| Claim | Told in | Entry |
|---|---|---|
| In a finite list of sets that contains all unions some element lies in at least $\frac{3-\sqrt5}2$ of the sets | `entropy` | `prob.entropy.union-closed` |
| Two walkers on the comb surely meet for a last time | `walks` | `prob.walks.comb` |
| The share of the $n$ for which every group of order $n$ is cyclic tends to $0$ | `small-groups` | `grp.classification.cyclic-orders-rare` |

A fourth claim of the same brief, on nets that trees can tell apart, is `comb.graphs.trees-and-colours` on the branch of pull request 2708.

Not proved here: how fast the share of the third claim falls. Erdős showed that it behaves like $\frac{e^{-\gamma}}{\ln\ln\ln x}$. No argument leans on it, so it can be told as history, with its source.

## What came with them

- `prob.entropy.golden`: the inequality for the uncertainty of a product, on which the theorem on unions rests.
- `prob.entropy.false-nearly-closed`: lists that contain almost all unions, and no element in half of the sets.
- `x.prob.entropy.small-member`: a list with a very small member.
- `prob.walks.gate`: the walker on the comb, seen as a fair walk on the line with a gate.
- `prob.walks.false-meet-again` and `x.prob.walks.places-alike`: when a certain return is enough for two walkers, and when it is not.
- `nt.spread.totients`: almost every number has a totient divisible by a given one.
- `grp.classification.many-groups`: almost every order has many groups.
- `grp.classification.eg-calm-to-hundred`: the thirty-seven orders up to a hundred.

## Sources of the ideas

The texts and the proofs as they stand are our own. The ideas come from these places, all opened on 28 December 2026.

- J. Gilmer, "A constant lower bound for the union-closed sets conjecture", [arXiv 2211.09055](https://arxiv.org/abs/2211.09055). The idea to compare the entropy of a union with that of one set.
- R. Alweiss, B. Huang, M. Sellke, "Improved lower bound for Frankl's union-closed sets conjecture", [arXiv 2211.11731](https://arxiv.org/abs/2211.11731). The constant. They check an inequality in one variable by computer.
- Z. Chase, S. Lovett, "Approximate union closed conjecture", [arXiv 2211.11689](https://arxiv.org/abs/2211.11689). The constant, and Example 1.4, the lists that are nearly closed.
- R. Boppana, "A useful inequality for the binary entropy function", [arXiv 2301.09664](https://arxiv.org/abs/2301.09664). A proof of the inequality in one variable by calculus.
- M. Krishnapur, Y. Peres, "Recurrent graphs where two independent random walks collide finitely often", [arXiv math/0406487](https://arxiv.org/abs/math/0406487). The theorem on the comb, and that the mean is infinite. Their proof cuts time and height into blocks; ours gives each meeting a weight.
- P. Erdős, "Some asymptotic formulas in number theory", *Journal of the Indian Mathematical Society* 12 (1948), 75–78. Known to us from later papers only; the article itself was not opened. The proof in the entry does not use it.

The reading `dev.prob.walks.comb.last-meeting` tells the proof about the two walkers, with drills and a tool. It is the tangent `do-two-walkers-meet-again` of the inquiry `walks`.
