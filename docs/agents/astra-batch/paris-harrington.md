# The theorem of Paris and Harrington (brief 16)

Seven proofs, one witness and one solution, from docs/commissions/trust-2026-12/16-paris-harrington.md. In this order:

1. `comb.disorder.large-single.proof`: finite counting. By computer the formula holds for (c, m) = (1,1), (1,4), (2,1), (2,2), (2,3), (2,5), (3,2), (3,3), (3,4), (4,2).
2. `comb.disorder.large-to-regressive.proof`: Finset only. State the property of N as in `Arche.Lessons.Next.N7Ramsey.Infinite.large_sets`, so that it can be applied afterwards.
3. `comb.disorder.regressive.proof`: from 2, `large_sets` and `Arche.Lessons.Ramsey.Hypergraph.ramsey`.
4. `comb.disorder.false-one-value.witness`: short.
5. `logic.proof-theory.initial-segment.proof`: the language, its symbols and `PA` are in `lean/Arche/Lessons/OrdinalsAndArithmetic/`. A first-order structure for this language and truth in it are needed; the certificate of `logic.diagonal.second-incompleteness` already argues in arbitrary models of PA. Mathlib has Ackermann's bound for primitive recursive functions.
6. `logic.proof-theory.below-the-large-set.proof`: compactness is `FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable` in Mathlib. An ultrapower of the whole numbers does it too: for each finite set of demands choose the values of step 2, and take an ultrafilter on the finite sets of demands.
7. `logic.proof-theory.paris-harrington.proof`, `logic.proof-theory.large-set-growth.proof`, `x.logic.proof-theory.missing-set.solution`: short after 6.

To review first: step 3 of the initial segment (the choice of the indices), and steps 2 and 3 of the model (the numbers r = 2n+2, c = 3^p+1, m = s+4n+4 and the size of H).
