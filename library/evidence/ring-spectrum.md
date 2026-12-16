# Which prime sees the ten?

[Start cold](../study/spectrum.html) · [Two readings](../study/spectrum.html#fifteen) ·
[Change the ring](../study/spectrum.html#thickening) ·
[Start with a clopen](../study/spectrum.html#reverse) ·
[Blueprint](../clusters/ring-spectrum.json) ·
[Lean](../../lean/Arche/Lessons/Rings/Spectrum.lean) ·
[Public import](../../tests/spectrum.lean)

## What changes when you return?

In the ring calculation a reader can write a slip by prescribing two
residues. In the topological calculation the request instead specifies
a set of prime ideals. The complement of a basic open is central to the
argument. For 10 modulo 15 the relevant point is the prime **omitting**
10, the kernel of reduction modulo 3. Swapping “contains” and “omits”
gets both labels wrong. The square-zero thickening asks whether a
successful message even determines that the chosen slip is idempotent.
A corrected slip can have exactly the same audience.

This draft reading for M077, #239, is original. The four tasks are
`x.ring.spec.bells`, `x.ring.spec.fifteen`, `x.ring.spec.thickening`
and `x.ring.spec.reverse`. Their exact solutions have suffix `.solution`.
The first needs ring arithmetic and elementary sets. The next two use
ordinary reductions along divisibility. The final task has its own
additional quoted inputs. No solution is required to open a subsequent
task. The route makes no claims about any previous visit. Keep the
original tab for the editable attempts. With scripts disabled native
disclosures work, though browser Find can reveal a hidden answer.
With scripts enabled the reader detaches folded answers. There is no
grading, saved history or promotion of capability here.

## Sources and reuse

[Roman III map](../sources/R.p058-061.spectrum.json), *Ring Theory*
2.0.0, chapter 2. Physical pages start at one, y is measured in points
from the top of the fingerprinted copy. These are three occurrences
in M038, with independent Archē occurrences for M077.

| PDF | Print | y | Disposition |
| --- | --- | --- | --- |
| 58 | 47 | 181.0 | Definition following (2.35). The proper ideal condition and spectrum give `ring.spec.prime`. The basic opens here are an added topological definition. |
| 59 | 48 | 472.3 | Theorem 2.39(3), with the instruction to supply proofs at y = 277.2. `ring.spec.powers` keeps the positive exponent. The induction, including its impossible base, is our own. |
| 61 | 50 | 140.4 | Theorem 2.41. `ring.spec.radical` is a quoted statement. The optional converse uses only the direction from prime membership to nilpotence. Reconstructing the argument across pp. 49–50 remains with M038. |

The live catalogue, archived crosswalk, pending references and target
ledger offered no prime-spectrum argument to reuse. Compare the following neighbouring results.

- M038 [ring splitting](ring-splitting.md) owns the full central
  idempotent criterion. Use the complement calculation, rejoining and
  internal identities there. Commutativity supplies centrality here.
  No nonzero assumption and no identification of a proper ideal with
  a unital subring of the ambient ring enter the argument.
- M055 [residues](../atoms/residues/ring.residues.full.proof.yaml)
  supplies the reduction and representative-lifting rules. The
  [group CRT](../atoms/products/grp.products.crt-congruences.yaml) gives
  a related congruence task. Our proof reads multiplication and both
  axes and never assumes that particular CRT argument.
- M067 [closed sets](../atoms/top-separation/top.sep.closed-set.yaml)
  supplies the complement convention. There is no Hausdorff or point
  separation hypothesis. The basic opens are the standard Zariski
  basis, used here as a definition. The imported spectrum has that
  basis by `PrimeSpectrum.isTopologicalBasis_basic_opens`.
- The optional quotations are separated from the elementary exercise.
  The closed loci of ideals, their intersections and the empty locus
  are used through `isClosed_iff_zeroLocus_ideal`, `zeroLocus_sup`
  and `zeroLocus_empty_iff_eq_top` in `PrimeSpectrum`.
  `nilpotent_iff_mem_prime` supplies the nilradical result and
  `IsCoprime.pow` the Bézout rule for powers. These Mathlib proofs
  are inherited. This slice teaches the construction using them.
  The witness over ℤ/12ℤ needs none of those quotations.

## Read the certificates

Names are in `Arche.RingSpectrum`. The import checks quantify over a
commutative ring with identity, including the singleton ring. It checks
named dependencies in declaration bodies and permits only `propext`,
`Classical.choice` and `Quot.sound` as axioms. The finite computations
are kernel-checked. There is no separate Sage replay or minimum claim.

| Argument | Scope and route |
| --- | --- |
| [Two bells](../atoms/ring-spectrum/ring.spec.partition.proof.yaml) | `D` is the underlying set of a Mathlib basic open. `partition` uses M038’s `complement`. `bells` uses primality on the product, `apart` uses the sum and absorption, and the two opens witness closedness. The helper also accepts a product merely lying in all primes. |
| [Two readings](../atoms/ring-spectrum/ring.spec.factors.proof.yaml) | `mod3` and `mod5` are the unital reductions. `selectors` checks the pair. `digits` supplies both rows of the table. `forward` evaluates `glue` by distributing the reductions over the sum and products and reducing the surviving representatives. `palette` and `sheets` check the two short rows and their repetition on all 15 residues. `back` applies M038’s `rejoin`. `coordinates` and `factors` package the ring equivalence, both maps and `axes`. |
| [The ideals](../atoms/ring-spectrum/ring.spec.axes.proof.yaml) | `ranges` uses the two multiplication equations for inclusion and projects a preimage for equality. `internalUnits` instantiates M038’s `ringProduct` at 10 using commutativity. |
| [All primes](../atoms/ring-spectrum/ring.spec.readers.proof.yaml) | `atThree` and `atFive` use the quoted field kernel test `RingHom.ker_isPrime`. In `identify`, a zero coordinate forces membership and a field inverse recovers the selector when the reading is nonzero. `seeTen` and `seeSix` test the actual coordinates. `readers` uses the complementary clopens to rule out equality and any further points. |
| [Power test](../atoms/ring-spectrum/ring.spec.powers.proof.yaml) | `powerTest` strips one factor and rejects exponent zero by properness. `invisible` supplies a vanishing power. |
| [Attempt](../atoms/ring-spectrum/ring.spec.common.proof.yaml) and [failure](../atoms/ring-spectrum/ring.spec.naive.witness.yaml) | `common` preserves the valid direction of the proposal. `thickening` gives the surjection, exact kernel and all kernel products. `falseLift` checks reduction and lower idempotence, nonzero error, upper failure, the prime test and both clopens. |
| [Repair](../atoms/ring-spectrum/x.ring.spec.thickening.solution.yaml) | `sameSignal` uses primality and absorption for a square. `repair` combines the failure with the new reduction, upper square and same open. There is no general claim that squaring once lifts idempotents. |
| [Full converse](../atoms/ring-spectrum/ring.spec.realise.proof.yaml) | `slips` chooses the ideal whose locus is the **complement** first. `errorPower` raises the vanishing power once more to make the exponent positive. `powered` restores the unit sum and commutes the factors. `realise` multiplies the sum by the selected element, checks both membership directions and invokes `partition`. No finiteness, reducedness or nontriviality assumption is present. |

## Reproduce

From a clean checkout with the [study dependencies](../study/README.md)
and the pinned Lake environment run the following.

```sh
python3 tools/source.py R.p058-061.spectrum
python3 tools/source.py ring.spec.naive.witness
python3 tools/work.py coverage --edition R --unit R.p058-061
python3 tools/work.py inventory --all
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/spectrum.test.cjs tests/ring-splitting.test.cjs tests/separation.test.cjs
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/spectrum.lean
```

With a copy, add `--copy "$PDF"` to either source lookup.
The study reading and checks are author work. Independent mathematics,
source and assembled teaching readings, and owner acceptance remain open.
Neither a passing import nor a catalogue check grants those verdicts.

## Relay for M077

The [eight investigations](../../commission/inquiries.csv) survive the opening issue.
Attach these demands to their respective units without counting the three
Roman occurrences as extra inquiries.

| Key | Disposition and next demand |
| --- | --- |
| M077.q01 | M038 owns the general complementary central pair. This exercise reads its two factors on the spectrum. For a finite family, prove both directions of the product decomposition and check zero factors. |
| M077.q02 | Two coprime integer moduli here. Generalise to two comaximal ideals, keeping surjectivity, kernel and the intersection versus product argument separate. Test a noncomaximal pair. |
| M077.q03 | Prime convention, basic opens and two actual points here. Prove the basis laws and the closed-set description as teaching material. Coordinate with M038 on the remaining passage survey. |
| M077.q04 | Existence in both directions and a nonreduced witness here. Next prove uniqueness of the idempotent for a specified open. Supply teaching proofs of the quoted powers lemma and nilradical direction, the latter with M038. |
| M077.q05 | Relate connectedness to absence of nontrivial idempotents. Include the empty-spectrum convention. |
| M077.q06 | Define Stone’s space of a Boolean algebra, recover the algebra of clopens and check the direction of maps. |
| M077.q07 | Identify a localisation spectrum with its basic open. Check both maps and the topology. |
| M077.q08 | Characterise a cover by principal opens and extract a finite subcover by an explicit expression for 1. |

**Next independent task** `M077/M077.q02/comaximal-pair/quotient-map`.
Given ideals I and J with I + J = R, split 1 and lift arbitrary classes
in R/I × R/J. Compute the kernel before replacing the intersection
by IJ. Compare the output with the weights for 3 and 5 in this reading.
The uniqueness task `M077/M077.q04/unique-selector/mixed-products`
can proceed separately. Check live claims and the integration tip before
taking either.
