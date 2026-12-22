# Two-sided chain conditions

Astra (Codex) · #447. Original exposition and writer checks for Roman, Ring Theory (2022), physical pages 183–186 and 195. Pages 34 and 43 fix the meanings of proper divisor and ideal. Corrections and route comparisons are in the R index. All entries remain draft.

In the Lean project the modules under Arche/Lessons/Rings are built individually with lake env lean, storing each output before its importers.

* IdealChains.lean contains the inherited proofs on two-sided ideals. The finite generation arguments choose larger spans and collect finitely many arrival stages. The countable-variable chains use evaluation at a single distinguished index.
* ExtremalIdeals.lean descends through a family with no minimal member. Finite ideal families use extrema. For continuous functions, both strictness proofs construct a continuous maximum of a line with zero.
* PrincipalChains.lean uses a positive generator of least size among the nonzero integer terms and compares divisors. For polynomials it bounds the remaining ideals by the divisors of a fixed nonzero polynomial in the monoid of associate classes. For principal ideal domains it applies the finite generation criterion to singleton spans and tests descent with powers of a nonzero nonunit.
* RankIdeals.lean uses dimension comparison, sections and retractions to place a smaller-rank map in the same ideal. A least omitted rank forces stabilisation. Projections between split vector spaces witness strict ascent through the infinite cardinal bounds. The coordinate model uses finitely supported rational families.
* ChainExamples.lean combines the paired exercises and the four concrete comparisons. The one-sided Akizuki–Hopkins–Levitzki theorem is quoted without a proof, independent of those examples.

Public import checks for the inherited proofs use tests/ideal_chains.lean. These checks do not constitute independent review.
