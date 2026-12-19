# Can the last reading be right?

Try [the slip](../study/residues.html) before reading the calculations here.
The [direct entry](../study/residues.html#challenge) starts with the whole
task available before help. No coins, previous attempts or group theory
are required for that route. Compare your own answer in the same tab.
Notes are temporary. Closed help stays out of browser Find while scripts
are enabled. With scripts off the disclosures still work and Find may open them.

## Source and blueprint · M055, #218

The [cluster](../clusters/residues.json) separates the power diagram of an
ideal, integer powers at one prime and the divisibility diagram of all
positive moduli. Follow each link below for the edition digest, one-based
physical PDF pages, printed pages, heading position, intact challenge,
subparts, local conventions and original Archē work. Numbering is Paolo
Aluffi’s *Algebra, Chapter 0*, supplied corrected reprint, VIII.1 Exercises.

| Source | Printed / PDF | What this reading takes or leaves |
| --- | --- | --- |
| [1.17](../sources/A.xVIII.1.17.json) | 498 / 521 | The compatible subring and canonical kernel solve the first two parts. Uniqueness is among maps inducing the specified projections. The power series identification remains open. The bracket names 1.18 and 1.19 as consumers. |
| [1.18](../sources/A.xVIII.1.18.json) | 498 / 521 | The exercise grants the product equality. It directs the reader to VIII.4.20 for its proof and VI.3.7 for the Nakayama step. Its injectivity corollary uses 1.17. No such input is needed for digits. |
| [1.19](../sources/A.xVIII.1.19.json) | 498–499 / 521–522 | Parts 1 and 2 use the diagram of 1.17. The last three bullets continue onto 499. The printed unit test has a₀ ≠ 0, confirmed visually since the text extraction lost the negation. The reference to II.2.3 concerns notation. |
| [1.20](../sources/A.xVIII.1.20.json) | 499 / 522 | The diagram and the additive endomorphism problem are separate atoms. The [problem is solved](../atoms/residues/x.ring.residues.endomorphisms.solution.yaml) along the suggested numerators. The restriction question is Archē’s. The bracket points to 1.21. |
| [1.21](../sources/A.xVIII.1.21.json) | 499 / 522 | The [first bullet is solved](../atoms/residues/x.ring.residues.combine.solution.yaml) by the Chinese remainder theorem, one prime at a time. The [second bullet and the closing identification](../atoms/residues/x.ring.residues.product.solution.yaml) follow from that family, the limit property and 1.20. The [whole exercise](../atoms/residues/x.ring.residues.prime-product.solution.yaml) puts the two together. |

The slips, the comparison via p + 1 and the return to finite fields are
original practice. The catalogue, migration crosswalk and pending ledgers
had no matching residue construction. The
[missing cubic](../atoms/finite-fields/fld.finite.directed-exhaustion.witness.yaml)
uses the special missed divisor 3 for powers of 2. Its conclusion concerns
a generator in a field. It supplies neither an identification of the
rings nor a proof about all primes. M047 and M075 retain their own work.

## Read the certificates

[Lean source](../../lean/Arche/Lessons/Rings/Residues.lean) ·
[Public import tests](../../tests/residues.lean) · namespace `Arche.Residues`.

| Consumer | Steps and declarations |
| --- | --- |
| [Slip](../atoms/residues/x.ring.residues.slip.solution.yaml) and [failure](../atoms/residues/ring.residues.bounds.witness.yaml) | `regroup` is the neighbouring-piles hint for any divisible sizes. `badSlip` checks bounds, reductions, the first three reports from 14 and the failed reduction. `noExtension` applies compatibility to the last pair even in an infinite reading. `fixedSlip` evaluates the four repaired coordinates of 50 and their extracted digits. |
| [Cone](../atoms/residues/ring.residues.cone.proof.yaml) | `reduceIdeal` uses containment of powers and the quotient map. `idealArrows` checks identity and composition. `families` checks closure under the ring operations, `project` reads an entry, `pack` builds the map and `uniqueLift` uses equality on each input and coordinate. The generic construction works with any indicated arrows. The two actual diagrams satisfy their laws separately. |
| [Kernel](../atoms/residues/ring.residues.kernel.proof.yaml) | `complete` packs the quotient maps. `kernel` reduces each implication to zero in the quotient. Level zero imposes the full-ring ideal. For integer powers `powerIdeal`, `stage` and `stageReduction` identify the quotients and reductions. `integerCone` and `integerUnique` instantiate the cone for ℤ. |
| [Representatives](../atoms/residues/ring.residues.representatives.proof.yaml) | `representatives` selects `ZMod.val`, proves all reductions, takes natural casts back and checks both inverse laws. `classBlank` adds or deletes the unique class modulo 1. `blank` and `withBlank` do the same for readings. The printed positive levels are indexed by r + 1. |
| [Digits](../atoms/residues/ring.residues.digits.proof.yaml) | `extract` and `splitReport` identify the quotient and remainder. `prefixSum`, `append`, `bounded` and `forget` construct compatible readings by induction. `recoverReadings` uses the division equation. `recoverDigits` uses the strict bound. `digitsEquiv` packages both returns and `uniqueDigits` gives unique existence. `padicExpansion` applies this to the actual classes at a prime. Division itself works for every positive base. The equivalence concerns sets, with no claim about digitwise arithmetic. |
| [Practice](../atoms/residues/x.ring.residues.binary.solution.yaml) | `binarySlip` checks the four additions, divisions, remainders and wrong range. `restoreColumn` uses the original labels to recover a missing second entry from any such family. |
| [All moduli](../atoms/residues/ring.residues.full.proof.yaml) | `fullArrows` checks the onto ring maps and their laws using the standard `ZMod.castHom` lemmas. `common` uses a product and `allLimit` packs the cone. |
| [Maps to every modulus](../atoms/residues/x.ring.residues.combine.solution.yaml) | In [ResiduesCombine](../../lean/Arche/Lessons/Rings/ResiduesCombine.lean), `classAtPrimes` gives the unique class with prescribed classes at the largest prime powers in n, with n = 1 apart. `combineAny` builds the maps, checks the ring laws and every reduction at the primes, and proves that the family extends the given maps and is the only one. `combine` is the commutative case of the exercise. It makes no claim about the product of the rings ℤₚ. |
| [Product of the p-adic integers](../atoms/residues/x.ring.residues.product.solution.yaml) | In [ResiduesProduct](../../lean/Arche/Lessons/Rings/ResiduesProduct.lean), `productUniversal` turns ring maps to every ℤₚ into maps at prime powers and applies `combine` and `allLimit`, for existence and for uniqueness. `toProduct` and `fromProduct` are the two maps between the limit and the ring of families. `toFrom` and `fromTo` are their composites. `productSolution` adds the composite with the endomorphism ring of ℚ/ℤ and its coordinates. |
| [Endomorphisms of ℚ/ℤ](../atoms/residues/x.ring.residues.endomorphisms.solution.yaml) | In [ResiduesEndomorphisms](../../lean/Arche/Lessons/Rings/ResiduesEndomorphisms.lean), `fraction` embeds ℤ/nℤ as the elements of ℚ/ℤ killed by n. `numerators` reads an endomorphism at 1/n. `extendWellDefined` proves independence of the fraction through the denominator nm, and `extend` builds the endomorphism. `numeratorsExtend` and `extendNumerators` are the two composites. `endomorphismSolution` is the ring isomorphism with both formulas. |
| [Restriction](../atoms/residues/ring.residues.restriction.proof.yaml) and [missed modulus](../atoms/residues/ring.residues.noncofinal.witness.yaml) | `restrict` packs the selected projections, `restrictAt` identifies the entry. `miss` proves that p + 1 divides no power via coprimality. It makes no claim about surjectivity or injectivity of restriction. |

The first hint uses division and the regrouping identity. The digit hints
use a bounded representative and Euclidean division. Practice uses the
same division with different labels. The optional cone detour assumes
ideals, quotients, product rings and unital maps. The comparison uses
coprimality of consecutive integers and its persistence under powers.
The diagrams take a higher report to a lower one. The field detour
introduces its own base field, closure and field symbols in another tab.

## Pass the question on

For [#258](https://github.com/emanuelelongoni/arche/issues/258) start at
[every size](../study/residues.html#all) and
[Roman’s directed union](../study/finite-towers.html#attempt).
Use `M075/M075.q03/restriction/frobenius` to decide exactly when
two powers of Frobenius give the same action on a finite subfield. Prove
the compatibility law on an inclusion before constructing the two inverse
assignments on the union. Compare [cofinality](../atoms/finite-fields/fld.finite.cofinality.proof.yaml)
and the two-adic case at `M075/M075.q04/two/tower`.
Use `families reduceAll` for positive degrees and
`families (reducePower 2)` for the doubling list. The reduction of
exponents is the proposed next argument. The topology, density,
fixed fields and subgroup correspondence remain with M075.

| Remaining key | Next checkable demand |
| --- | --- |
| `M055/A.xVIII.1.19/unit/digits` | Next, solve the unit criterion using the first digit. Supply the carrying rules separately, then the domain, maximal ideal and valuation arguments, including the fraction field, and reassemble all five parts. |
| `M055/A.xVIII.1.17/polynomial/truncation` | Compare truncated polynomial coefficients, check the two ring operations and construct the isomorphism with formal power series. |
| `M055/A.xVIII.1.18/annihilator/nakayama` | Preserve the supplied equality as conditional, prove both inclusions and both corollaries, and trace VIII.4.20 and VI.3.7 separately. |
| `M055/A.p506-509/survey/source` | Read the five passage blocks 506–509, 510–513, 514–517, 518–521 and 522 with separate keys. VIII.1.1–16 and 22–24 retain their exercise starts. Keep 1.19’s continuation on 522 and 1.24’s on 523 under their original starts. |

## Replay

From the repository root with the [browser setup](../study/README.md)
and pinned toolchain available, run

```sh
python3 tools/source.py A.xVIII.1.19
python3 tools/source.py ring.residues.digits.proof
python3 tools/work.py coverage --edition A --unit A.xVIII.1.19
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test tests/residues.test.cjs
mkdir -p build/dot_sage
DOT_SAGE="$PWD/build/dot_sage" timeout 60 sage -python library/evidence/replays/ring.residues.sage.py
cd lean
lake build
lake env lean ../tests/residues.lean
```

The [Sage 10.10 replay](replays/ring.residues.sage.json) checked all
3,123 four-digit prefixes in bases 2, 3, 5 and 7, reductions and the
missed modulus through level four, the broken slip and both examples.
This finite evidence is separate from the general Lean proofs.
The project includes TauCeti’s action-as-functor and Yoneda imports.
The author’s checks leave independent mathematical and teaching review
open. All atoms remain drafts pending owner assessment.
