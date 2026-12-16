# What can two readings tell you?

M091 · [#263](https://github.com/emanuelelongoni/arche/issues/263) ·
[Study instructions](../study/README.md) · [Browser journeys](../../tests/product-return.test.cjs) ·
[New argument](../../lean/Arche/Lessons/Products/LatticeProbe.lean) ·
[Public import tests](../../tests/lattice_probe.lean)

## Reproduce the reading

Run `python3 tools/product_reading.py` from the root and open
`build/study/product-return.html` locally. Keep it in the checkout for the
source links. The builder reads the [public template](../study/product-return.template.html)
and marked passages of the three named lessons below. The two lamp diagrams,
tables, inputs, help and solutions are the same ones used on those pages.
Only the proposal's link to its prerequisite changes to a jump inside the
assembled reading. A missing or ambiguous passage stops the build.

* Starting with sets, try “right only” and the changed wire. The diagram asks
  for a whole script. Shrink the source to one cue. Does the smaller question
  still test what you need? Decide first. Try the desk at (1, 0) and (0, 0).
  Compare the two proposed repairs, try the new readings and return to the
  wiring. A reader who knows composition can skip the notation lesson.
* Starting with groups, keep all three instructions in exercise 11. Write
  an open question and an attempted proof. The return link does not name a
  subgroup. Visit the desk, test a proposal and try the mixed projections.
  Go back to your source rule, then to the exercise. What did your reasoning
  use to distinguish two answers? Which source does the task require?
* Try `ℤ × ℤ`. This was a valid unrecognised answer in M005. Follow its proof
  to the integer test and back, then change it to `ℤ × C₂`. The latter
  spelling is ungraded and keeps no verdict from the earlier proposal.
  A match only identifies a named rule. No prose is graded.

The open question and the attempted answers are separate text fields.
Navigation keeps the same controls alive and restores the last writing
place in each passage. A folded proposal stays folded. Exercise help closes
on departure. The group proof can also be opened directly with `#probe`,
without a claim that the reader visited the desk. A return to a previously
seen example supplies no independent transfer evidence. The mixed readings
are a different problem which may also be attempted with help.

The page accepts no saved state. It writes no browser storage, study reports
or scores. Local proof links open separately or download, keeping attempts in place. Reloading loses the writing. It does not import M007
orbit bookmarks. Use the in-page return links. With scripts disabled, use
the ordinary section links and open disclosures deliberately. Browser Find
can then reveal their contents. Public builds take only checkout files as
inputs. Private revision history and recovery across sessions remain open.

## What each passage assumes and proves

Read the linked records for the exact capabilities. Entry choices are the
reader's, with no inference of mastery. The joins rename symbols or ask
questions. The mathematical steps keep the hypotheses in the cited proofs.

| Passage | Local use | Evidence |
| --- | --- | --- |
| [M017, dial and pairing](../study/pair-codes.html) | The first hint selects rows. The next copies a column. The guided passage introduces a function, composition and equality on inputs. The short passage assumes them. Neither needs groups. For any set S, existence reads the table and uniqueness uses the reverse lookup. | [PairCodes guide](pair-codes.md) maps the cue, rewiring, switches and dial to `rightOnly`, `table`, `rewired`, `switches`, `dial`. The two columns have type Bool. Set 0 for off and 1 for on. |
| [M005, point request](../study/product-test.html) | The source is now a singleton. A global element is an arrow out of the terminal object. Into it there is exactly one arrow. The [singleton proof](../atoms/cat-products/cat.products.singleton-test.proof.yaml) needs constant functions and equality on every input. For groups use homomorphisms, preservation of identity in hint 1 and addition modulo two in hint 2. | `Arche.PairCodes.singletonTerminal`, then `Arche.OneProbe.singletonTest`, `terminal`, `point` and `pointTest`. [The witness](../atoms/products/grp.products.terminal-probe.witness.yaml) uses `missedRow` for identity and zero from C₂ and parity and zero from ℤ. One missing pair defeats existence. |
| [M084, two repairs](../study/one-probe.html) | Read X, Y, p₁, p₂ as G, H, q₁, q₂. A code is an element of P. Keep every pair of requests and both equations. The [categorical rule](../atoms/cat-products/cat.products.binary.yaml) is the definition. For ℤ the first hint uses integer powers, the second compares lifts at 1 and the third uses uniqueness over a product. No commutativity is assumed. | [OneProbe guide](one-probe.md) maps evaluation, entries, multiplication of the inverse and arbitrary lifts to `evaluation`, `entries`, `inverseMap`, `allSources`, `oneSourceIff`. The guided pairing of homomorphisms uses `pairHomUnique`. |
| [Practice](../atoms/products/x.grp.products.mixed-readings.solution.yaml) | Use the direct-product law in hint 1 and left division in hint 2. Only commuting the middle factors needs the abelian assumption on A. The conclusion needs the entry criterion backwards and the integer test. | `mix` and `mixedReadings` in OneProbe. The source group is arbitrary. |
| [Exercise 11](../atoms/products/x.grp.products.direct-product.11.yaml) | Hint 1 asks for two lifts of one request. Hint 2 needs the kernel subgroup and identity preservation. Hint 3 uses integer power maps. The [solution](../atoms/products/x.grp.products.direct-product.11.solution.yaml) uses the trivial-kernel criterion, uniqueness on the subgroup and existence at ℤ. | [DirectProduct](../../lean/Arche/Lessons/Products/DirectProduct.lean), `directExerciseProductMapByKernelAndIntegers`, from `first`, `second`, `same`, `trivialKernel` to the lifted generator. The [comparison](../atoms/products/grp.products.cyclic-probe.comparison.yaml) keeps the inverse construction out of this task. |

## Exercise 11 after the matched reading

At `a1044ad4` the M099 reading found that the entry listed homomorphisms
and coordinatewise multiplication while the solution also relied on two
kernel facts and integer powers. Opening `#groups` skipped even that list.
This was an omission in the explanation of the prerequisites. The exercise,
its constraints and the two proofs are unchanged.

For the next independent reading, compare direct `#groups` entry with arrival
after studying the integer test. Also try *Start with groups* from the menu
and the [standalone exercise](../study/one-probe.html#exercise-11). Each reader
now gets the same local orientation. Try the entire challenge before using
the reminders. Record each reminder separately as help. Seeing the integer
argument earlier may already have supplied the idea for surjectivity.

* For the first reminder, the [kernel subgroup fact](../atoms/homomorphisms/grp.homs.kernel-image-subgroups.yaml)
  permits N as a source. The [injectivity criterion](../atoms/homomorphisms/grp.homs.injective-iff-trivial-kernel.yaml)
  is applied only after proving N trivial. In [Homomorphisms](../../lean/Arche/Lessons/Homomorphisms/Homomorphisms.lean)
  inspect `kernelBySubgroupTest`, `kernelBySubgroupTestAgrees` and
  `homInjectiveIffTrivialKernelByCollision`. The exercise certificate itself
  uses the subgroup `θ.ker` and the implication `θ.ker_eq_bot_iff.mp`.
* The second reminder quotes [integer powers](../atoms/foundations/grp.foundations.laws-of-exponents.yaml).
  See [FirstConsequences](../../lean/Arche/Lessons/Foundations/FirstConsequences.lean)
  for `addExponents`. The two requests in DirectProduct use `exponentHom`
  with `zpow_zero` and `zpow_add`, then `zpow_one` at the generator.
  The solution spells out the multiplication law even with both reminders closed.

This is the writer's account of the repair. M099 owns the second reading
on the revised text and the comparison of the two histories.

## A third proposal

The new [statement](../atoms/products/grp.products.lattice-probe.yaml) and
[proof](../atoms/products/grp.products.lattice-probe.proof-axis.yaml) use
the integer lattice with coordinatewise addition. The input is a pair of
homomorphisms on the lattice, with no restriction to requests constant in
the second coordinate. The proof may choose such requests because it is
given **every** pair. Both factors and P can be infinite or noncommutative.

1. `Arche.OneProbe.latticeIff` specialises the all-source property to
   the lattice. For the other implication use `firstAxis`.
2. The first hint needs the first projection π. The second uses the inclusion
   i of the first axis. Both are homomorphisms by the product law.
   `MonoidHom.fst`, `MonoidHom.inl` and `back` give π(i(m)) = m.
   In Lean the multiplicative identity on the second axis wraps additive 0.
3. For any integer requests a and b, precompose with π. Apply the hypothesis
   to these two maps. Restrict its lift u along i. The two projection
   equations hold by evaluating `l` and `r` at i(m) and applying `back`.
4. Given a rival v, `vl` and `vr` show that v ∘ π is a lift of the same
   extended requests. Uniqueness gives `rival`. Evaluate at i(m) and use
   `back` again. This step is essential because uniqueness on one domain
   has to be proved on the other.
5. The established integer test feeds `allSources`. The displayed equivalence
   quantifies over small sources. The public import test also instantiates the
   hard implication at an arbitrary source universe. It checks both equations,
   existence and uniqueness. `firstAxis` reports `propext` and `Quot.sound`.
   `latticeIff` also reports `Classical.choice` through the integer route.

## Sources and continuing work

This is original Archē assembly, key `M091/M084.q01/product-test/return`,
with the new argument `M091/M091.q01/lattice-test/first-axis`. It reuses
M005’s discovery and M017’s [Smith question](../sources/S.p116-119.q01.json),
*Introducing Category Theory* 3.4a, §12.1(a–b), PDF 115–116, printed
97–98, diagram (P) and Definition 47. See the M017 and M084 guides for
the adjacent pairing pages, the two-map comparison and the archived group
exercise at lines 804–827 of the direct-product lesson. The old crosswalk
and pending targets supply no lattice test. The M084 cyclic theorem
still has its own source. The two new drafts add one statement and one
proof to products. They consume no other ID in G.products.054. No change
to #120, #167, #168 or #169 is implied.

* Next under #263 take `M091/M091.q01/generator-test/separate-arrows`.
  Distinguish detecting equality of parallel arrows from recognising
  products. Work out the cogenerator question separately.
* `M091.q02` retains products up to unique isomorphism. Compare M017's
  projection-equation route with the distinct group comparison and
  reconcile the remaining routes before writing.
* `M091.q03` elementary toposes, `q04` choice, Boolean logic and
  well-pointedness, `q05` natural numbers objects and parameterised
  recursion, `q06` ETCS and `q07` universes, size and foundations remain
  open as listed in the [commission](../../commission/inquiries.csv).

## Replay and review boundary

Use the [study setup](../study/README.md) for Playwright. Keep the existing
pinned Lake environment with TauCeti and run the heavy checks serially.

```sh
python3 tools/product_reading.py
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/*.test.cjs
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
mkdir -p build/dot_sage
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/cat.products.dial.sage.py
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/grp.products.probes.sage.py
python3 tools/validate_atoms.py --lean-checks > build/atom-declarations.lean
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean --stdin < ../tests/lattice_probe.lean
lake env lean --stdin < ../tests/pair_codes.lean
lake env lean --stdin < ../tests/one_probe.lean
lake env lean --stdin < ../tests/two_point_action.lean
lake env lean --stdin < ../build/atom-declarations.lean
```

The local writer replay used the matching pinned cache. The build and
import checks passed. Sage 10.10 reproduced the [dial](replays/cat.products.dial.sage.json)
and [group](replays/grp.products.probes.sage.json) outputs at the recorded
script hashes. Those finite checks cover two wirings, C₁ and C₂ requests
and mixed readings on C₂ squared. The infinite lattice argument rests on
its Lean proof. Independent mathematics and assembled-reading reviews
must cover the actual proposed revision. Both remain separate from this
writer replay and owner acceptance. All changed atoms remain drafts.
