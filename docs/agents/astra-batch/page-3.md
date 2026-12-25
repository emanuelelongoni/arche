# Lane page-3: full pages on topology and analysis

## Certificates wanted: PR 1682, branch claude/project-thread-ke8jee, not merged
Page library/pages/ana.exchange.uniform.md. The exact claims are in library/pages/ana.exchange.uniform.mathematics.yaml (7), the drills in library/drills/ana.exchange.uniform.yaml (8). Files expected: lean/Arche/Drills/Claims/UniformConvergence.lean and lean/Arche/Drills/Items/UniformConvergence.lean, names as in the YAML (a hyphen becomes _). Then add both imports to lean/Arche/Drills.lean, fill in status and scope, and run tools/pages.py and tools/drills.py. Pattern: Claims/DerivativeOfAFunction.lean and Items/DerivativeOfAFunction.lean.

Hints for the claims (Mathlib names from memory, not looked up)
- wave: at s all n > s + 1 give 0; not uniform by the value at s = n. On [-R, R] all n > R + 1 give 0.
- table: state each d_n as `IsLUB` of the set of errors. Cutting off: 0 <= y - floor y < 1 for y = 10^n x, and the bound is approached, not reached. x^n on [0, 1): the errors come near 1 by continuity at 1. Humps: 2t/(1 + t^2) <= 1, equality at t = 1.
- areas: `intervalIntegral.norm_integral_le_of_norm_le_const` for the difference. The strip: square both sides.
- arrive: the page's proof. First the remark that (b) also holds along a subsequence (fill up with x), then continuity, then a contradiction from `IsCompact.tendsto_subseq`. Mathlib may have it through `tendstoLocallyUniformly_iff_forall_tendsto`; state the final theorem with sequences.
- rivals: the fourth line is the completeness of the reals (`UniformCauchySeqOn`); the last is `TendstoLocallyUniformly.continuous`.
- neighbours: a bounded closed interval is compact, so finitely many neighbourhoods cover it. The alternating series: `Antitone.tendsto_alternating_series_of_tendsto_zero`. The harmonic series: `Real.not_summable_one_div_natCast`.
- problems: (1) Dini, possibly in Mathlib (Topology/UniformSpace/Dini). (2) a real polynomial that is bounded on the line is constant (`Polynomial.tendsto_abs_atTop`). (3) the remainder of the exponential series on [-R, R].

Hints for the drills
- one-number: antitone powers; 10^2 = 100 is the edge, 2^6 < 100 < 2^7, 0.9^43 > 0.01 > 0.9^44.
- which-uniform: also prove the pointwise limits of all four, the bound x^n (1 - x) <= 1/(n + 1), the value 1/4 of the second, and (1 - 1/n)^n >= 1/4 for n >= 2.
- bounded, jump-lost, two-pieces, product: the counterexamples and proofs are in the explanations. Certify the sentences beside the answer too (pointwise limit of bounded functions; infinitely many pieces; bounded factors; sums).
- order-of-choice: line 2 (index 1) is the first that does not follow. Witness: a hump at each stage.
- negation: exactly the second option is equivalent to the negation. Separate the others by examples.

## Independent review wanted (in the base branch, certified in Lean, read only by Opus 5.6 subagents)
- PR 1641: top.limits.continuity, top.compact.sequential, ana.contract.banach
- PR 1649: ana.line.supremum
- PR 1656: ana.deriv.derivative
- PR 1664: top.trace.connected
Look first at the prose between the claims: "Why this is the right definition", the tables of changed definitions, captions, neighbours. The last corrections on each page were read by nobody after the writer. Then read the page of PR 1682 in full: nobody but its writer has read it.

## Noticed, not changed
- The atom top.family.compact holds several definitions at once.
- The atom ring.multiple.derivative does not contain the formula f(x + e) = f(x) + f'(x) e with e^2 = 0, for which the page on the derivative links it.
- On 25 Dec, 23:32 Rome, the RG book index in the base branch was out of date (from other lanes): run `python3 tools/book_index.py --write` before the next merge into main.
