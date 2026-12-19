# Which factor survives?

[Open the question](../study/witt.html) before reading the proof map below.
The page works offline. Attempt VII.5.13 on its own or start at
[Witt’s five-part problem](../study/witt.html#whole). Both offer return
links to the same notes. The text boxes hold work on the page only.
No attempt is assessed. With scripts enabled, closed solutions also
stay out of browser Find. With scripts disabled, native disclosures
remain usable and Find can open them.

## Two trails through Aluffi

These are original retellings for M094 (#259) of the supplied corrected
reprint of Paolo Aluffi’s *Algebra, Chapter 0*. Physical PDF pages count
from one. The introduction on printed xix (PDF 20) explains the example
and the bracket convention. A list in brackets names passages which
**refer to** an exercise. A reference may be a comparison. The table
records what the consumer actually does. Follow each public source map
to its ordered parts and each atom to its own outgoing links.

| Source in reading order | Printed / PDF | What to recover |
| --- | --- | --- |
| [Example III.1.3](../sources/A.p142-145.zero-ring.json) | 121 / 144 | The one-element ring is permitted. |
| [Definitions III.1.13 and III.1.14](../sources/A.p146-149.wedderburn.json) | 123 / 146 | The division-ring condition quantifies over nonzero elements. The field condition also requires a nonzero ring. |
| [Remark III.1.16](../sources/A.p146-149.wedderburn.json) | 124 / 147 | Announcement after Proposition 1.15. Points ahead to the exercise which supplies the proof. |
| [III.2.9](../sources/A.xIII.2.9.json) and [III.2.10](../sources/A.xIII.2.10.json) | 137 / 160 | Centre, single-element ring centralisers and their intersection. III.2.9 is explicitly cited in VII.5.14. A ring centraliser and its unit group still need to be related. |
| [III.2.11](../sources/A.xIII.2.11.json) | 137 / 160 | Special case of order p². The scan has r ∉ C. The negation disappeared in plain text extraction. |
| [IV.2.17](../sources/A.xIV.2.17.json) | 204 / 227 | Special case of order 64. III.2.11 is a comparison. Use Sylow, the group of order 9, and the centraliser of a set. |
| [V.2.13](../sources/A.xV.2.13.json) | 259 / 282 | Two biconditionals. VII.5.13 takes only the integer direction from divisibility of differences of powers back to divisibility of exponents. |
| [VII.5.2](../sources/A.p468-471.cyclotomic.json) | 446–447 / 469–470 | Definition 5.9, Example 5.10, Lemma 5.11 and Corollary 5.12. The corollary gives integrality. The exercise with the same number has a different aim. |
| [VII.5.12](../sources/A.xVII.5.12.json) and [VII.5.13](../sources/A.xVII.5.13.json) | 452 / 475 | Size and survival of the top factor. Both list VII.5.14 as their consumer. |
| [VII.5.14](../sources/A.xVII.5.14.json) | 452–453 / 475–476 | Witt’s route. The fourth bullet uses the quotient lemma first, then the size lemma. The end reference to §III.1.2 closes the opening promise. |
| [VII.5.16](../sources/A.xVII.5.16.json) | 453–454 / 476–477 | Aluffi attributes this route to Nicolas Lichiardopol. It invokes both special cases before using an assumed primitive divisor theorem. The postscript proposes a further shortcut in Witt’s equation. It needs a separate check of the exceptions. |

**Convention check.** The literal wording of III.1.13 does not exclude
the zero ring. In the [one-element trial](../atoms/wedderburn/ring.witt.literal-centre.witness.yaml)
there are no nonzero elements and zero is a unit. Commutativity holds.
The centre has only one element and fails III.1.14. For the field
assertion in III.2.9 and the routes in VII.5.14 and VII.5.16 we explicitly
add 0 ≠ 1. This is Archē’s repair. The corrected centre result is proved
in [its own atom](../atoms/wedderburn/ring.witt.centre-field.proof.yaml).
The claim of commutativity alone keeps its original scope.

**Reconciliation.** The inherited
[class equation](../atoms/actions/grp.actions.class-equation.yaml)
applies to the unit group in part 3. It does not identify the centralisers
or the centre of that group with the ring data. The existing
[Sylow existence](../atoms/sylow/grp.sylow.existence.yaml) and
[groups of order p²](../atoms/pgroups/grp.pgroups.order-p-squared.yaml)
statements concern groups, and serve IV.2.17. Neither asserts the order-p²
division-ring result. The
[quaternion witness](../atoms/abelian/grp.abelian.false-finite-subgroup-of-division-ring-cyclic.witness.yaml)
has a finite subgroup in an infinite ring. It cannot settle the finite-ring
question. No matching proof of either numerical lemma was found in the
local catalogue, migration crosswalk or pending ledgers. These drafts
leave the group work and owner statuses intact.

## Match the proofs

[Lean source](../../lean/Arche/Lessons/Rings/Witt.lean) ·
[Public import tests](../../tests/witt.lean) ·
[Cluster inventory](../clusters/wedderburn.json)

[Convention proofs](../../lean/Arche/Lessons/Rings/WittConventions.lean) ·
[Unit and centre import checks](../../tests/witt_conventions.lean)

The namespace is `Arche.Witt`. Natural parameters encode nonnegative
integers with explicit strict bounds. Evaluations, divisibility, quotient,
sum and subtraction are in ℤ. Every use of division on the route has an
exactness condition. Here are the consumer steps in study order.

| Draft and step | Declaration and scope |
| --- | --- |
| [One-element ring](../atoms/wedderburn/ring.witt.zero.yaml) and [unit criterion](../atoms/wedderburn/ring.witt.units.proof.yaml) | `zeroRing` checks the literal condition, the exceptional unit, commutativity and failure of `IsField` on the centre of ℤ/1ℤ. `unitsIff` uses `IsUnit.ne_zero` under 0 ≠ 1 and invokes the given inverse condition for the other direction. |
| [VII.5.13](../atoms/wedderburn/ring.witt.quotient.proof.yaml) · read | `readExponents` translates the exact divisibility and applies the relevant half of `Nat.pow_sub_one_dvd_pow_sub_one_iff`. The hypotheses include a > 1. V.2.13 remains a quotation. |
| Collect, retain, evaluate | `setAside` uses the subset of divisor indices, the quoted product formula twice and the product over a set difference. `keepTop` puts n in that difference using d < n. `quotientFactor` evaluates the identity and cancels the positive denominator. No coprimality between evaluated factors is assumed. |
| [VII.5.12](../atoms/wedderburn/ring.witt.small-divisor.proof.yaml) · strict | `farther` rules out a common ray with every primitive root when n > 1. The equality case of the reverse triangle inequality, unit modulus and the description of argument zero are quoted. |
| Multiply and compare | `productBound` exhibits a primitive root, compares the products of positive factors and transports the complex norm to integer absolute value. Integrality applies to the whole product Φₙ(a). `smallDivisor` uses the positive upper bound on a divisor. |
| [VII.5.14, part 4](../atoms/wedderburn/ring.witt.equation.proof.yaml) · total, classes, subtract, size | `classEquation` evaluates the standard top-factor lemma, applies `quotientFactor` to each summand, removes the sum and applies `smallDivisor`. The list indexed by `Fin r` can be empty or have repeated entries. The class equation, exact divisions, positive dimensions and strict inequalities are **inputs**. This theorem gives both divisibility and n = 1. |
| [Ordinary division](../atoms/wedderburn/ring.witt.false-cancel.witness.yaml) and [shared prime](../atoms/wedderburn/ring.witt.shared-prime.yaml) | `lostFour` checks both divisors of 12 and the failure at 6. `shareTwo` evaluates the first two polynomials at 3 and checks both even. |
| [Change of base](../atoms/wedderburn/x.ring.witt.transfer.solution.yaml) and [boundary](../atoms/wedderburn/ring.witt.false-equal.witness.yaml) | `newBase` reuses the quotient proof, calculates the example and evaluates Φ₃(4) by the prime formula. `equalIndices` sets d = n = 3 and checks the failed conclusion. |

## Reproduce the gap

1. Open the full challenge, write in the ring box and open the solution to
   part 4. Check *Rehearse a gap*. The quotient proof and dependent
   explanations are withdrawn. The reason is visible beside part 4.
   Restore the result and compare your earlier draft. The control affects
   only this view. The browser test also removes the result from a test
   page while the solution is open.
2. Use the catalogue report. The focused result names the exact step
   and dependency. The Python regression removes the actual quotient
   proof file in a temporary copy. Part 4 becomes missing. VII.5.12
   remains available. A recorded historical Lean import can still exist
   for the numerical equation even when the reading has this gap.

```sh
python3 tools/source.py A.xVII.5.14
python3 tools/source.py ring.witt.quotient.proof
python3 tools/work.py coverage --edition A --passage A.p472-475 --unit A.xVII.5.14 --part deduction
python3 -m pytest -q tests/test_witt.py
NODE_PATH="$PWD/build/study/node_modules" node --test tests/witt.test.cjs
python3 tools/validate_atoms.py --report
cd lean
lake build
lake env lean ../tests/witt.lean
lake env lean ../tests/witt_conventions.lean
```

See [study setup](../study/README.md) for Playwright. The pinned project
also imports the TauCeti action and Yoneda material. The numerical
proofs use Mathlib. The import checks guard the declared axiom sets.

The [Sage replay](replays/ring.witt.sage.json) separately checks 132
evaluations in bases 2 through 12 and indices 1 through 12. Among 726
strict triples, 253 have exact division. It tests the two failures and
the examples. This finite check establishes no general theorem.

## Continue from the first missing use

The [exercise starts](../../commission/starts.csv) keep their source
assignments. These are cross-links from M094, with work still to be done.
The inventory includes intact problems alongside their parts. A missing
intact solution stays missing even when one part has a solution.

| Continuing key | Next work and residuals |
| --- | --- |
| `M094/M094.q01/nonzero/uses` | M050 and M054. Trace further uses of III.1.13, especially nonzero-element counts, through both chapters. Check each convention before importing a target. |
| `M094/M094.q01/prime-square/centraliser` | M050 (#213), III.2.9–11. The centre is drafted, with a Lean certificate, in [III.2.9](../atoms/wedderburn/x.ring.witt.centre-facts.solution.yaml) and the three centraliser facts in [III.2.10](../atoms/wedderburn/x.ring.witt.centraliser-facts.solution.yaml). The four prime-square steps are drafted, with a Lean certificate, in [III.2.11](../atoms/wedderburn/x.ring.witt.square.solution.yaml). M051 (#214) has the independent order-64 route. Its four parts are drafted, with a Lean certificate, in [IV.2.17](../atoms/wedderburn/x.ring.witt.sixty-four.solution.yaml), where the third part extends [the single centraliser assertion](../atoms/wedderburn/ring.witt.centraliser-division.yaml) to an intersection over the subgroup of order 9. |
| `M094/M094.q02/class-sizes/witt` | M054 (#217), VII.5.14. [Part 1](../atoms/wedderburn/x.ring.witt.centre.solution.yaml), [part 2](../atoms/wedderburn/x.ring.witt.centralisers.solution.yaml) and [part 3](../atoms/wedderburn/x.ring.witt.classes.solution.yaml) are drafted, with the Lean certificates `wittCentre`, `wittCentralisers` and `wittClasses` in the [Lean source](../../lean/Arche/Lessons/Rings/WittClasses.lean). There `primeField` builds the prime field inside the centre from the least vanishing multiple of 1, and the counts name the dimensions n of R and d of a centraliser over the centre. [Part 5](../atoms/wedderburn/x.ring.witt.conclude.solution.yaml), the [five-part solution](../atoms/wedderburn/x.ring.witt.solution.yaml) and the [proof of III.1.16](../atoms/wedderburn/ring.witt.wedderburn.proof.yaml) are drafted, with `conclude`, `wittExercise` and `wedderburn` in the [Lean source](../../lean/Arche/Lessons/Rings/WittConclusion.lean). The independent review is outstanding. |
| `M094/M094.q02/quotations/witt` | M052 (#215), V.2.13 needs both directions in both rings by the suggested remainder method. M054 needs the primitive root facts, complex distance background, product formula and integrality proofs. Preserve separate exercise and corollary identities. |
| `M094/M094.q03/exception-cases/primitive` | VII.5.16 supplies a second route conditional on Birkhoff–Vandiver. Establish the arithmetic context in VII.5.15, account for the primitive divisor theorem and all exceptions, solve all seven steps, audit the closing suggestion, then compare the complete routes. Keep hypotheses and the two bases distinct. |
| `M094/M094.q04/locate/homological` | Identify a cross-chapter homological-algebra chain in the supplied edition. Inspect the actual consumer and preserve its method and all intermediate demands before authoring. No such chain is mapped here. |

The independent review of `d14c6459` identified the zero-ring issue,
prime index wording, the scope of integrality and the direction of the
remainder hint. The author corrected all four. Import records identify
the checked revisions. The repaired mathematics and teaching route need
a fresh independent reading. No atom has owner acceptance.
