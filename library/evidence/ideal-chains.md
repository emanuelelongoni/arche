# Can you finish the list?

M041 · [#204](https://github.com/emanuelelongoni/arche/issues/204) ·
[Try the game](../study/ideal-chains.html#list) ·
[Draft blueprint](../clusters/ideal-chains.json)

## Three ways in

* **The list.** Start with sets, natural numbers and the ring laws.
  The long entry explains a two-sided ideal and its generators.
  The short one fixes sides and notation. The first hint compares two
  spans. The second asks where to look for one list that controls the
  entire sequence. Test an empty list in the converse. Only the first
  direction uses the permission to fix infinitely many replies.
* **[The count](../study/ideal-chains.html#length).** Use integer
  divisibility. Compare two members in a family, then seek maximality
  in an arbitrary family and finally try to control length. The two
  hints move from membership and the range to a choice of successor
  and a family of powers. Principality and the generation criterion
  can be quoted here. In the bound question the ring stays fixed.
* **[7.3](../study/ideal-chains.html#variables).** Use formal
  polynomials over a field. The first hint asks for two selections,
  the second for a substitution. Only then take the optional detour
  to [ring maps](../study/forced-maps.html#classes). Bring back the
  kernel, close the tab and try the same map on an infinite set.
  The return asks for more than both failures. Could different
  generators save the ascending union? A direct reader gets the
  whole common stage argument again in the final check.

The tabs work offline. Notes stay on the open page until reload. Native
disclosures work without scripts, when browser Find can also open answers.
These are worked comparisons. No automatic marking or skill credit follows.

## Edition and passage keys

Steven Roman, *Ring Theory*, volume III, 2.0.0. SHA-256 checked against
the edition in each source map. Locations give physical PDF / printed
page, then y in points from the top. They are one-based pages. No
number offset is applied between chapters.

| Source | Reading |
| --- | --- |
| [Chapter 2](../sources/R.p046-049.span.json) · 46 / 35, 369.8 | The definition starts with nonempty sets. Use the two-sided case, allowing empty input as an extension. Our forward construction starts with the singleton zero. The reverse induction handles the empty set separately. |
| 47 / 36, 447.8 and 48 / 37, 277.5 | Theorem 2.9(2) gives the singleton formula. Use the assertion of Example 2.12 about integer ideals. Keep its least-positive-element argument for the nonzero case with M038. |
| [Chapter 7](../sources/R.p183-186.chains.json) · 183 / 173, 340.6 and 574.2 | Apply both conditions to the whole ring. The more general families inside a fixed ideal are not classified here. |
| 184 / 174, 92.0 and 583.5 | Example 7.1 supplies the integer ACC conclusion only. Use principality and the union argument in its place here. The finite generation definition precedes the theorem. |
| 184–185 / 174–175, 634.5 | Theorem 7.5(2). The text leaves (a) ⇔ (b) to the reader on 185 at 225.1. The moves at 237.1 and 273.1 respectively enlarge a list and gather its generators. We supply the missing choice, closure and finite gathering details. |
| [Appendix B](../sources/R.p207-210.extremes.json) · 209 / 200, 273.3 and 218 / 209, 257.7 | Use maximum and maximal relative to a family, then the convention for finite chain length. Chapter 7 uses indexed sequences. In counting changes ignore repeated values. |
| [7.3](../sources/R.x7.3.json) · 184 / 174, 266.4 and 195 / 185, 276.5 and 300.5 | Example 7.2(2) specifies a field. The exercise repeats the two demands. Blue 3 lists the initial segments and tails. Our indices start at zero. Keep the intact exercise once. The evaluation argument fills in strictness. The union question is extra. |

The game, family of two integer ideals and arbitrary proposed length
are original. The proof of the maximal condition uses a value maximal
among the terms. No ideal maximal in the whole ring is needed.

## Reuse and boundaries

Checked the live IDs, cluster anchors, migration crosswalk and pending
ledgers. No other two-sided ideal proof of the equivalence or implementation
of 7.3 appeared in the integration branch.

* [M037](zero-divisors.md) supplies `ring.divisors.ring` with identity,
  including the zero ring. [M038](ring-splitting.md) supplies
  `ring.split.ideals`. The two sides matter even when the example
  that follows is commutative. M038 retains the chapter 2 surveys.
* [M039](forced-maps.md) supplies the kernel and map laws for the
  substitution. Its `ring.forced.generator` includes a test for maps
  out of ℤ. Counting uses just the singleton membership criterion.
  [M040](content.md) concerns one indeterminate, degree and content.
  No degree, factorisation or reduction hypothesis enters 7.3.
  Keep M040’s earlier principal ideal domain argument at PDF 123–126.
* Use `grp.order.extremal-elements` and `grp.order.axiom-of-choice`.
  Compare `grp.order.acc-iff-maximal-condition` and its proof, which
  uses a strict sequence in the return direction. Our range can have
  repetitions. The older `grp.order.false-both-conditions-finite-height`
  assumes both chain conditions. The integer witness here tests ACC alone.
* `grp.series.max-iff-subgroups-finitely-generated` and
  `x.grp.order.chains-and-antichains.10` use subgroup generation.
  Their missing element move is shared, their generation laws differ.
  No group prerequisite or review credit transfers. The commutative
  Noetherian hypothesis in `x.ring.residues.krull` is a possible use.
  No intersection theorem is supplied here.
* [M095](order-return.md) already maps [R.xB.9](../sources/R.xB.9.json).
  Keep its three appearances and solution together. The maximal
  condition here needs neither order transport nor Zorn’s lemma.

## Proof reading

Compare [the public module](../../lean/Arche/Lessons/Rings/IdealChains.lean)
in namespace `Arche.IdealChains` with the
[project import test](../../tests/ideal_chains.lean).
Here `TwoSidedIdeal R` orders two-sided ideals by inclusion for any
`[Ring R]` in any universe. `Generated` uses a finite set and the
two-sided span. ACC and DCC quantify over all weakly monotone or
antitone sequences indexed by ℕ. They require a constant tail.

| Argument | Named steps |
| --- | --- |
| [List](../atoms/ideal-chains/ring.chains.finish.proof.yaml) | `enlarge` finds a missed element by failure of inclusion, inserts it and witnesses strictness. `climb` chooses a successor for every position and iterates. `finish` applies this to finite subsets of the given ideal from {0}. |
| [Union](../atoms/ideal-chains/ring.chains.union.proof.yaml) | `gather` constructs an ideal by zero, maximum for addition, negation and both absorptions. `gathered` identifies membership with existence of a stage. |
| [Finite capture](../atoms/ideal-chains/ring.chains.capture.proof.yaml) | `commonStage` inducts from the empty set at zero and takes binary maxima. `settle` uses `span_le` and both inclusions for every later stage. It assumes generation only for this union. |
| [Converse](../atoms/ideal-chains/ring.chains.reverse.proof.yaml) and [list solution](../atoms/ideal-chains/x.ring.chains.list.solution.yaml) | `reverseChain` applies the hypothesis to this union. `finiteCriterion` pairs it with `finish`. |
| [Maximality](../atoms/ideal-chains/ring.chains.maximal.proof.yaml) | `maximalCriterion` applies `climb` inside the family. For the converse it takes a maximal member of the nonempty range and traps every later term. |
| [Integer membership](../atoms/ideal-chains/ring.chains.multiples.proof.yaml) and [pair](../atoms/ideal-chains/ring.chains.pair.witness.yaml) | `multiples` quotes the ordinary singleton formula via `Ideal.mem_span_singleton`, then uses right absorption for the reverse. `incomparable` checks divisibility. `twoMaxima` checks both members and rules out any greatest. |
| [ℤ](../atoms/ideal-chains/ring.chains.integer-acc.proof.yaml), [bound](../atoms/ideal-chains/ring.chains.uniform.witness.yaml) and [count](../atoms/ideal-chains/x.ring.chains.count.solution.yaml) | `integers` takes the principal ideal generator, translates by `multiples` and invokes `reverseChain`. `powers` uses divisibility and positivity. `noBound` uses truncated natural subtraction in the exponent, giving L strict steps and the constant tail for each L. `count` collects the three answers. |
| [Separation](../atoms/ideal-chains/ring.chains.separate.proof.yaml) | `separate` evaluates one variable at 1 and every other at 0. It uses `MvPolynomial.eval_X` and `TwoSidedIdeal.mem_ker` to test omission for any set. |
| [Both chains](../atoms/ideal-chains/ring.chains.failure.proof.yaml) | `change` proves strictness. `initialStrict` adds index n + 1 and `tailStrict` removes n. `chainFailures` contradicts each stopping stage at its successor. |
| [Return](../atoms/ideal-chains/ring.chains.unfinished.proof.yaml) and [7.3](../atoms/ideal-chains/x.ring.chains.variables.solution.yaml) | `unfinished` uses `settle` on the explicit union and the strict increase. `bothFailures` includes the two strict adjacent comparisons, both failures and this extra conclusion. |

The import test checks types, dependencies of named steps and the axiom
footprint against `propext`, `Quot.sound` and `Classical.choice`.
Choosing a successor in advance is an explicit classical route.
Taking finitely many maxima calls for no such global selection in the
mathematical argument. A kernel dependency check alone cannot certify
the correspondence of two arguments. Integer calculations are inside
Lean. No separate finite replay is claimed.

## Reproduce

From the repository root with [browser dependencies](../study/README.md)
and the pinned Lake environment. Add `--copy "$PDF"` locally to a source
lookup for the edition check.

```sh
python3 tools/source.py ring.chains.finish.proof
python3 tools/source.py ring.chains.extremes
python3 tools/source.py ring.chains.multiples
python3 tools/source.py R.x7.3
python3 tools/source.py ring.chains.failure
python3 tools/work.py coverage --edition R --passage R.p183-186
python3 tools/work.py coverage --edition R --unit R.x7.3
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_ideal_chains.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/ideal-chains.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/ideal_chains.lean
python3 ../tools/validate_atoms.py --lean-checks > .lake/ideal-chains-atoms.lean
lake env lean .lake/ideal-chains-atoms.lean
```

Author checks only. The coverage index counts proof imports separately
from the witnesses and solutions also checked in the public test. Drafts
await independent mathematical and teaching readings of the integrated
revision and owner acceptance.

## M041 relay

Retain `M041/<passage>/survey/source` for all eleven blocks and
`M041/R.x<chapter>.<number>/survey/source` for the eleven chapter 7
and fourteen Appendix B starts. There are no numbered Appendix A starts.
This opening supplies `M041/R.p183-186/generation/lists`,
`M041/R.p183-186/maximal/range`, `M041/R.p183-186/length/powers`
and `M041/R.x7.3/strict/evaluation`. It also reads the bounded
definitions above. Keep the two links to 7.3 under one task.

| Block | Remaining reading and exercises |
| --- | --- |
| R.p183-186 | Survey relative chain conditions, 7.1’s generator argument and descending failure, 7.2(1), 7.3–4 as theorems, the descending half of 7.5, 7.6, 7.10 and the start of 7.11. Link to exercises 1–3, 5, 7–8. |
| R.p187-190 | Finish the leading coefficient proof and corollaries. Check Artinian nonunits, primes, maximal ideals, nil and nilpotence. |
| R.p191-194 | Continue the radical, product decomposition and vector space reductions. Check every hypothesis of the commutative Artinian to Noetherian argument. |
| R.p195-198 | R.x7.1–2 and 4–11, continuing 6 and 8 across page breaks. Recheck the two occurrences and answer of 3 before disposition. Start Appendix A on multisets and well-defined operations. |
| R.p199-202 | Background on representations, Bézout, families, products and binary relations. Relatively prime and pairwise relatively prime lists are drafted in `ring.coprime.lists` and `ring.coprime.pairwise` (#318). |
| R.p203-206 | Relation laws, partitions and equivalence relations. Carry Appendix B’s order conventions into the next block. |
| R.p207-210 | Examples, diagram references around Figures B.1–2, remaining extrema, Zorn, bounds and lattices. |
| R.p211-214 | Lattice diagrams, embeddings, isomorphisms and reversal. Compare the earlier M095 reading before treating the examples. |
| R.p215-218 | Intersection structures, chain and antichain material and R.xB.1–14. Reuse M095 for B.9. B.10–14 include the later questions after the intervening discussion. |
| R.p219-222 | References and symbol list. Check the latter against notation in the text, retain any substantive conventions and classify bibliographic entries separately. |
| R.p223-226 | Index pages. Check references before recording the non-instructional disposition. |

**Next claim** `M041/R.x7.4/functions/support`, PDF 195 / 185,
y 389.3. Give both strict chains of continuous real functions, with
explicit separating functions, continuity and ideal checks. Another
independent unit is `M041/R.x7.8/quotient/intersection`, PDF 196 / 186,
y 515.5 through 197. Recover the exact ideal family and both implications
in the ascent case of 7.6. Retain the issue and assignment keys until
successors are coordinated. Check live claims before taking either.
