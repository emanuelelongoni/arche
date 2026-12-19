# Which mark is missing?

M057 · [#220](https://github.com/emanuelelongoni/arche/issues/220) ·
[Read offline](../study/cone.html) · [Drafts](../atoms/cone/) ·
[Blueprint](../clusters/cone.json) · [Provenance](../sources/A.p626-629.cone.json)

## Scope and entry

Open [the square](../study/cone.html#fold) with integer arithmetic,
kernels and residue classes. The class reminder is optional. Its
[detour](../study/balance.html) uses the roles of the incoming and
outgoing maps. Here degrees increase. Choose a sign before reading
the solution. The two hints concern the two paths and then the choice
of coordinate. The extra practice on inverses is independent.

At [the inverse tests](../study/cone.html#undo) start with ℤ-linear maps
and additive quotients. The definitions and both rows are local. The
first hint concerns corrections, the second suggests inputs. An optional
[resolution](../study/cyclic-tor.html#echo) uses different indexing.
The last disclosure combines both solutions. No previous attempt is
assumed. Neither task is a verbatim exercise. In particular A.xIX.4.1
still requires the unrestricted proof. There is no automated grading.
Close any evidence tab to resume your notes. Notes live only in the open
tab. Without scripts browser Find may open an answer.

## Provenance and boundaries

The supplied corrected reprint of Paolo Aluffi, *Algebra, Chapter 0*,
matches the edition digest in [the public record](../sources/A.p626-629.cone.json).
Locations below give physical PDF pages first and printed pages second.
The map includes heading positions in points. Its heading belongs to
A.p626-629. Keep the continuation into A.p630-633 and the later
homotopy discussion under their own passage surveys.

| Pages | Use here | Outstanding |
| --- | --- | --- |
| 614–615 / 591–592, 617 / 594, 619 / 596 | IX.3.1–2. Increase degree by one, use commutative squares, put the shift first and negate its differential. | Categories of complexes and general shift functors. |
| 620–622 / 597–599 | IX.3.3. Lift, differentiate, then take the target class. | The long exact sequence in its full setting. |
| 628–630 / 605–607 | IX.4.1. Construct the cone, compare with the short row and recover the connecting arrow in Proposition 4.1 for two-term rows. | The general square-zero exercise, exact triangle and both directions of Corollary 4.2. |
| 630–631 / 607–608 | Definition 4.3. Example 4.6 motivates II. We change two to three and ask for an additive representative. | Reconstruct the printed example and its consequences. |
| 634–636 / 611–613 | Definitions 4.8–9, Proposition 4.10, Corollary 4.11 and Remark 4.12. Apply the correction to two-term composites. For complexes of modules over any ring, Definition 4.8 is [a homotopy](../atoms/cone/mod.cone.homotopy.yaml) and Proposition 4.10 is [homotopic maps on cohomology](../atoms/cone/mod.cone.homotopic-homology.yaml). In an abelian category it has [its own statement](../atoms/cone/mod.cone.homotopic-homology-abelian.yaml). | Corollary 4.11 for arbitrary complexes, additive functors and the later projective and injective hypotheses. |

The integer square, sign test, zero endomorphism, changed modulus
and the two questions are Archē contributions. The claims under
`mod.cone.positive`, `mod.cone.strict` and `mod.cone.weak` are proposals
to test. The only misprint recorded is an index in
the proof of Proposition 4.10, whose last display needs the
differential that leaves degree i − 1. Follow each `refuted_by`
link in the public report. Each witness names `refutes` separately
from its mathematical dependencies.

### Existing work

A search of atoms, the crosswalk and the pending ledgers at 48cf6752
found no equivalent mapping-cone or homotopy-inverse claim.

* [M050](balance.md) supplies the kernel/image test, the middle quotient
  and its vanishing criterion. The source degrees 2,1,0 decrease. The
  same three roles are now −1,0,1. The proof uses the two ordered arrows
  directly and imports the prior vanishing theorem.
* [M055](residues.md) compares entire inverse systems.
  [Additive residues](../atoms/foundations/grp.foundations.eg-residues-under-addition.yaml)
  suffice here. Modulo three to modulo six doubles representatives.
  No inverse limit or cofinality is used.
* [M056](cyclic-tor.md), integrated at 30f23450, resolves the first
  variable and tensors. We use exactly [the integer row](../atoms/cyclic-tor/mod.tor.row.proof.yaml)
  for cancellation and reduction. The free terms labelled 1 and 0 there
  become 0 and 1 here, in that order. Reduction is the right vertical
  edge. The proofs use neither Tor nor flatness.
* M058 (#221, `mod.columns`, in flight) increases total degree in a
  double complex. Its test already includes a vertical sign. Here the
  sign belongs to the shifted source. No comparison of cone and
  total-complex sign conventions is assumed. The distinct
  [M079](sections.md) cochain convention concerns group extensions.
  Preserve IX.9.10 and its separate construction under M058 and M079.

## Formal reading

Use [Cone.lean](../../lean/Arche/Lessons/Cone.lean) and
[the external importer](../../tests/cone.lean). In `Arche.Cone` a pair
of abelian groups in `Type` with its unique displayed ℤ-linear differential
represents a complex supported in degrees 0 and 1. Zero outside the
displayed degrees is part of this finite representation. A `Square`
contains the verticals and the one nontrivial commutation equation.
The bottom submodule of ℤ represents the zero group in II. The
cohomology groups are actual kernels and quotients. The formal scope
is this explicit model. No equivalence to a general derived-category
construction or Mathlib sign convention is claimed.

| Target or task | Declaration and decisive steps |
| --- | --- |
| [Two paths](../atoms/cone/mod.cone.cancel.proof.yaml) | `enter` and `leave` are linear. `cancel` moves negation through the right edge, then uses the square. |
| [Integer square](../atoms/cone/mod.cone.maps.proof.yaml) and [wrong sign](../atoms/cone/mod.cone.positive.witness.yaml) | `bridge` checks 2(3x) = 6x. `fold` gives both formulas. `slip` uses input 1 to refute the positive choice as a universal rule. |
| [Cohomology](../atoms/cone/mod.cone.parity.proof.yaml) | `lower` projects to z and then uses z to hit any middle cycle. `even` factors out two and hits 2k at (k,0). `label` descends reduction, checks the kernel and lifts representatives. `parity` includes the nonzero class. |
| [Short sequence](../atoms/cone/mod.cone.row.proof.yaml) | `row` checks injection, image, kernel and surjection on pairs. At the ends the maps are the identities on the original terms. It evaluates both differential identities and proves invariance of kernel and image under negation. |
| [Connecting maps](../atoms/cone/mod.cone.chase.proof.yaml) | `cycles` and `boundaries` use the square in `base` and `upper`. `lift` handles the unique lift of a kernel element and every second coordinate for the other lift. The class equation uses the actual quotient by the image. |
| [Missing mark](../atoms/cone/mod.cone.detect.proof.yaml) | `firstZero` uses `integerRow`. `connect` specialises `lift`, distinguishes 2 from −2 and applies `misses` to refute surjectivity. `marks` assembles the [first solution](../atoms/cone/x.mod.cone.fold.solution.yaml), including the three labels and the criterion `reaches`. |
| [Implications](../atoms/cone/mod.cone.implications.proof.yaml) | `Reverses` and `Corrects` describe one order. `Strict` and `UpTo` require both. `zeroCorrection`, `onClasses` and `implications` apply both correction equations and exhibit inverses on both groups. |
| [I](../atoms/cone/mod.cone.strict.witness.yaml) and [II](../atoms/cone/mod.cone.weak.witness.yaml) | `erase` rules out strict inversion at 1 but takes identity homotopies. `integerRow` invokes `Arche.CyclicTor.row` at 3. `reduces` checks the square, `projected` the two bijections. `impossible` kills the image of 1. `project` applies the target homotopy equation at 1. |
| [Second task](../atoms/cone/x.mod.cone.undo.solution.yaml) and [return](../atoms/cone/mod.cone.return.proof.yaml) | `undo` assembles the implications and both counterexamples. `noInverse` separately combines the failure found in `connect` and both contrapositives. |

The general proof about [homotopic maps](../atoms/cone/mod.cone.homotopic-homology.proof.yaml)
was added under [#346](https://github.com/emanuelelongoni/arche/issues/346).
Its certificate is in [ChainHomotopy.lean](../../lean/Arche/Lessons/ChainHomotopy.lean),
for families of left modules indexed by ℤ. The [proof in an abelian category](../atoms/cone/mod.cone.homotopic-homology-abelian.proof.yaml)
is certified in [HomotopicCohomology.lean](../../lean/Arche/Lessons/Category/HomotopicCohomology.lean).
Each atom states its scope.
The author checks at the end of this note predate it.

## Continuing assignment

The supplied PDF matches the [ledger](../../commission/starts.csv)
by heading, physical page and top coordinate for all 96 starts in
582–663. Counts by section are 22, 17, 15, 16, 14 and 12. IX.6.13
starts on 664 at 91.2 points and belongs to M058. Keep all 96 starts
and all 21 passage ranges A.p582-585 through A.p662-663 open under
`M057/<unit>/survey/source`. Only the identified parts above have been
used. No whole passage or numbered exercise is discharged.

1. Next take `M057/A.xIX.4.1/square-zero/general-complexes` at
   637 / 614 / 362.3. Preserve the intact problem, expand the two
   consecutive differential matrices in an additive setting and
   check both diagonal terms as well as cancellation. The triangular
   mark and the reference on 629 at 278.9 identify §4.1 as the
   consumer. Our calculation has only one possible nonzero composite.
2. `M057/A.xIX.4.2/single-terms/cone` starts at 637 / 614 / 380.4.
   Reconstruct the printed single-term task and all its requested
   identifications. It can start independently.
3. `M057/A.p626-629/prop-4.1/exact-triangle` needs the general long
   exact sequence, with the lift convention checked through the
   backlink to 630. Preserve
   `M057/A.p630-633/cor-4.2/both-directions` and the reference
   to A.xIX.3.14 at 627 / 604 / 596.9.
4. `M057/A.p630-633/example-4.6/printed-map` should reconstruct the
   original modulus, the possible reverse maps and the distinction
   between a map and a zigzag. Retain the general homotopy and
   localisation questions, the categorical preliminaries, complexes
   of projectives and injectives, resolutions and derived categories
   in the full passage surveys.
   The degree-zero lift in Lemma IX.6.3 is now
   [written for modules](../atoms/resolutions/mod.resolution.start.yaml)
   and [in an abelian category](../atoms/resolutions/mod.resolution.start-abelian.yaml),
   with its own [passage record](../sources/A.p650-653.lemma-6-3.json).
   The lifts in negative degrees and the uniqueness up to homotopy
   stay open.

## Reproduce the checks

Use the [browser setup](../study/README.md#reproduce-the-checks).
For a private byte comparison append `--copy "$PDF"` to the source
command. The public route is self-contained.

```sh
python3 tools/source.py mod.cone.chase
python3 tools/work.py coverage --edition A --unit A.p626-629
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_cone.py
export NODE_PATH="$PWD/build/study/node_modules"
node --test tests/cone.test.cjs
ARCHE_EVIDENCE_READING=cone node --test tests/evidence-notes.test.cjs
mkdir -p lean/.lake
python3 tools/validate_atoms.py --lean-checks > lean/.lake/cone-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/cone.lean
lake env lean --stdin < .lake/cone-atoms.lean
```

## Author checks and release status

On the inputs at bf78edc6 over 48cf6752 an isolated copy of the
matching dependency cache supported the pinned Lake build of Arche
and both TauCeti modules. It completed 18,593 jobs. The pins are
Lean 4.37.0-rc1, Mathlib 6ebcce37 and TauCeti 1ecb9b50.
The public importer checked the displayed types, dependencies of 25
declarations and an axiom allowlist of `propext`, `Quot.sound`
and `Classical.choice`. The aggregate importer checked 927 names.
[The coverage record](../../commission/coverage/A.p626-629.cone.json)
fingerprints the eight proof claims. The importer separately exercises
all three witnesses and both solutions. All integer calculations are
Lean proofs. There was no separate finite replay.

The graph and anchor checks passed. The catalogue reports 37 drafts,
eight exact proof targets and 37 prerequisite lists. The supplied
edition matched the source locator. Six focused Chromium checks cover
direct entry, keyboard operation and narrow screens with and without
scripts. The focused evidence traversal checks retention of both
notes on 17 visits in each mode. Recheck the integrated build after
merging 370e6cea. Independent mathematical and teaching readings of the
proposed revision, integration and owner acceptance remain open.
