# Boxes and nails: what two stories took on trust

Written on 28 December 2026 by Opus 5.6, for the project's work on everything that is "taken on trust". The stories are Boxes (a hundred people, a hundred boxes) and Nails (a picture that falls when any nail is pulled). Each claim below was told there without a proof.

## The claims and the entries that prove them

| Claim | Entry |
|---|---|
| No plan is better than following the loops, for $n$ people who may open $m$ of $n$ boxes | `grp.permutations.best-plan` |
| With $2m$ people and $m$ boxes each, the chance stays above $1-\log 2$ | `grp.permutations.no-long-cycle` |
| A cord hangs on $n$ nails if and only if its word does not cancel | `top.turns.n-nails` |
| How the word of a cord is read off, and how a cord with a given word is hung | `top.turns.spell-a-cord` |
| Every rule in which pulling more nails never puts the picture back has a cord | `grp.letters.falling-rules` |
| Some rules need very long cords | `grp.letters.long-cords` |
| The three rings cannot be parted | `top.knots.borromean` (diagrams), `top.knots.rings-in-space` (motions of space) |
| Three round rings cannot be linked like this | `top.knots.round-rings` |
| The nails and the cord, closed to rings, are these three rings | `top.knots.cord-is-rings` |

Also written: `grp.permutations.false-open-boxes`, `x.grp.permutations.other-plans` and `x.grp.letters.red-and-blue`.

## Sources of the ideas

The texts are our own. The ideas come from these places.

- E. Curtin, M. Warshauer, "The locker puzzle", *The Mathematical Intelligencer* 28 (2006), 28–31. The comparison with a game in which opened boxes stay open. Read in full.
- E. D. Demaine, M. L. Demaine, Y. N. Minsky, J. S. B. Mitchell, R. L. Rivest, M. Pătraşcu, "Picture-hanging puzzles", arXiv 1203.3602. Rules in which more pulled nails never help, and their words. Read in full. For "and" we use a product in place of their construction.
- M. Freedman, R. Skora, "Strange actions of groups on spheres", *Journal of Differential Geometry* 25 (1987), 75–98. Round circles as the borders of hemispheres. The paper itself could not be opened; the reference and the idea were taken from secondary accounts. The proof in the entry is complete in itself and does not use the paper.

## What a computer checked

- All plans, with choices that depend on what was found: for 2 people and 1 box, 3 people and 1 box, and 3 people and 2 boxes, the largest number of winning arrangements is 1, 1 and 4. For 4 people and 2 boxes it is at most 10. In each case this is the number for the loops.
- $\sigma_1^2\sigma_2^2\sigma_1^{-2}\sigma_2^{-2}=(\sigma_1\sigma_2^{-1})^3$, in the Burau representation at $t=3$.
- The words in the examples of `grp.letters.falling-rules`, for every set of pulled nails.

## For the certificates

TauCeti is said to hold the fundamental group of the plane without finitely many points, free on them: `TauCeti.nonempty_fundamentalGroup_compl_mulEquiv_freeGroup` in `AlgebraicTopology/FundamentalGroup/PlaneMinusPoints.lean`. It may help with `top.turns.n-nails`. It was not compiled here, and the entry also says which loops are the free generators.

## The reading

`dev.grp.permutations.best-plan.open-boxes`, "Can another plan for the boxes be better?", tells the proof of `grp.permutations.best-plan`.
