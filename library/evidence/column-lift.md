# Can you hide a pulse?

[M058 · #221](https://github.com/emanuelelongoni/arche/issues/221) under
[#170](https://github.com/emanuelelongoni/arche/issues/170) ·
[Cluster](../clusters/column-lift.json) · [Drafts](../atoms/column-lift/)

## Three ways in

* [The pulse](../study/column-lift.html#pulse) starts with two needles.
  The guided route builds the pages. A reader familiar with filtered
  complexes can skip directly to the calculation. Keep the entries in
  their given positions. D raises the total degree by one and v already
  includes the sign. We start counting differentials at E₁. The vertical
  map that forms E₁ is itself nonzero.
* [Two lamps](../study/column-lift.html#lamps) asks what an observer
  can learn from two reported pieces. Knowing a product group suffices
  to try the problem. Return to the last needle to see what the
  actual inclusion adds. Reading [the switches](../study/carry.html)
  first makes this a return to a familiar pair.
* [IX.9.9](../study/column-lift.html#deadline) asks when one can stop.
  Apply the given displacement in both directions. The solution gives
  the offending array even on direct entry. Return to the pulse for
  the full calculation. Both encounters use the same lift.

Bring residues, additive maps, kernels, images and quotients. The
first isomorphism theorem is the quoted result identifying quotient
labels. The page rule is given. The comparison with the actual total
cohomology is proved directly. There is no automatic assessment.
Keep the tab open for unsaved work. With scripting off browser Find can
open a disclosure. Answers and evidence are optional.

## Source and overlap

The opening key is `M058/A.p712-715/column-lift/vertical`. The
[passage record](../sources/A.p712-715.column-lift.json) carries the
checked fingerprint of the corrected reprint. Read physical and printed
pages separately. Coordinates locate the first text span in points from the top.
The pulse and lamp exercises are original. Definitions 8.5 and 8.6
on 690–691 / 667–668 give the signs and totalisation. The general
forms are in [the total complex](../atoms/column-lift/mod.columns.total-complex.yaml)
and Claim 8.7, for given sums of the diagonals, in [D² = 0](../atoms/column-lift/mod.columns.square-zero.yaml),
which is also Exercise IX.8.3. On 713–714 /
690–691 follow the cuts to the image filtration, Definition 9.3,
Remark 9.4 and the comparison requested by Theorem 9.5. The proof of
that general theorem and the derivation by exact couples stay open.

* [M050](../atoms/balance/mod.balance.homology.yaml) uses the same
  kernel modulo incoming image in a chain context. [M056](cyclic-tor.md)
  uses positive homological degrees on a resolution. Here p + q is
  cohomological throughout. On the concurrent M057 branch the draft
  `mod.cone.grading` uses that direction for a square in degrees 0
  and 1, and `mod.cone.connecting` lifts then differentiates. Here
  the total terms occupy 1 and 2. A second lift through a cut in
  cohomology is essential. The reader needs neither cone calculation.
* [M079](sections.md) uses [the IX.7.6 group cochain formula](../atoms/sections/grp.sections.differential.yaml)
  on 680 / 657. A page differential is a different map. Also distinguish
  subsection 7.6 from **Exercise** 7.6 on 682 / 659.
* [M089](carry.md) supplies the very same
  [dial and lamps](../atoms/carry/grp.carry.machines.yaml).
  We compare both actual subgroup inclusions and both readings.
  Reuse the doubling obstruction in `Arche.Carry.noProduct`. Neither
  nilpotence nor a section is needed to attempt the filtration question.
  The older [extension witness](../atoms/extensions/grp.extensions.false-kernel-and-quotient-determine-group.witness.yaml)
  covers a wider claim and also discusses other orders. We draw no
  conclusion about least orders. At `48cf6752` no spectral sequence
  target matching this calculation appeared in the live or migration
  records. No inherited status or competing branch was changed.

## What failed in IX.9.9?

The [exercise record](../sources/A.xIX.9.9.json) separates the printed
task, the candidate claim and the refutation. Check the actual indices
on 717 / 694 at 384.7 and the inequality on 720 / 697 at 121.7.
The target row is j + 1 − r. Its negativity says nothing about the
incoming column i − r. At (2,0), r = 2, the C₄ is still exposed to the
nonzero image from (0,1). The next page has only C₂. Pulling back the
zero subgroup of each later quotient leaves the same denominator.

The separate required key `M058/A.xIX.9.9/stability/incoming` asks
for a proof in the full setting of the proposed bound r > max(i,j+1)
and a search for dependent uses. This suggestion has no general proof
in this slice. No use of the faulty inequality underwrites the pulse
calculation or IX.9.10.

## Reading the certificates

Open [ColumnLift.lean](../../lean/Arche/Lessons/ColumnLift.lean)
and the [public imports](../../tests/column-lift.lean).
The representation uses all four abelian groups in their two total
degrees, extended by zero. The first and last columns are singletons
in the sense of having one occupied position apiece. Column 1 carries
the only vertical arrow. The cochain laws, cuts and quotient calculations
are checked in coordinates. We supply the convention translating a
lift in the exact couple to equality of two classes, then test that
equality in the actual quotient. No general spectral sequence API or
abstract convergence theorem is claimed.

| Argument | Lean steps in `Arche.ColumnLift` |
| --- | --- |
| [Arrows](../atoms/column-lift/mod.columns.wire.proof.yaml) | `across`, `up` and `D` enforce addition on the cyclic inputs. `wire` checks the double and total composites, output formula, cut preservation and the restriction to input (0,b). |
| [Pages](../atoms/column-lift/mod.columns.pages.proof.yaml) | `readings` and `vertical` check the signed list, zero fibre, quotient and d₁ for every lift. `candidates` checks all possible bidegrees on this support and independence in the first-cut quotient. `correction` converts equality in T²/D(0,C₄) to D(a,b) = (0,w). `liftRule` proves both directions, including uniqueness of the output. `pages` identifies the injection, parity quotient and width bound. |
| [Total](../atoms/column-lift/mod.columns.total.proof.yaml) | `cohomology` reads b and then a. `erase` subtracts D(0,d) and checks the switch image in both directions. `labels` gives the additive isomorphism on T² modulo the image. No page result enters. |
| [Layers](../atoms/column-lift/mod.columns.match.proof.yaml) | In that coordinate, `compareLayers` computes all three image cuts, the representative identities and the quotient by the hidden subgroup. The bit insertion is the same doubling formula as d₂ but has a different role. |
| [Pulse](../atoms/column-lift/x.mod.columns.pulse.solution.yaml) | `pulse` assembles these four arguments and checks the exact set of b settings hiding one press from the first or both needles. |
| [Failure](../atoms/column-lift/mod.columns.unique.witness.yaml) and [lamps](../atoms/column-lift/x.mod.columns.lamps.solution.yaml) | `ambiguity` identifies the four maps in the two existing exact extensions, checks injectivity and images, labels both quotients and calls the doubling proof. `lamps` compares the actual lift (1,0) doubled with the hidden class (0,1). |
| [Incoming arrow](../atoms/column-lift/mod.columns.early.witness.yaml) and [IX.9.9](../atoms/column-lift/x.mod.columns.deadline.solution.yaml) | `outgoing`, `early` and `deadline` use the signed example. `absent` checks the incoming column on page 3+n. `later` pulls its zero image back to the original dial. `unchanged` proves the denominator identity for all n by induction. `noDial` transfers doubling through any proposed isomorphism to this quotient. |

## Continuing assignment

All 44 starts matched the supplied edition by number, physical page and
top coordinate in [the ledger](../../commission/starts.csv). Retain
IX.6.13 on 664, all 19 starts of IX.7, 14 of IX.8 and 10 of IX.9.
Retain all 19 passage blocks from `A.p664-667` through `A.p736-738`
under `M058/<unit>/survey/source`. Only the mapped parts above have
been addressed. In particular retain the text and end matter beyond 720.
An exercise start with a mapped prompt alone remains unsolved.

Next take the IX.9.9 repair above, or work on
`M058/A.xIX.7.6/cartan-eilenberg/horizontal` at 682 / 659 / 263.6.
Coordinate `M058/A.xIX.8.8/total/acyclic` at 701 / 678 / 195.8
with it. The bounded example uses neither claim. M079.q07–08 retain
the general comparison of filtrations, edge maps and convergence.

[IX.9.10](../sources/A.xIX.9.10.json) on 720 / 697 / 152.2 is a
**separate required construction** under [#277](https://github.com/emanuelelongoni/arche/issues/277),
shared with M079.q09 and M079.q10. The exercise calls for left derived
functors with projectives. Translate the derived indices using H⁻ⁱ on
669 / 646. Check the signs in IX.8.8 before carrying them across.
The stronger illustrative assumptions on 718 / 695 cannot be imposed
silently. Entry capabilities, all arguments and every certificate here
remain open.

| Required key | Work remaining |
| --- | --- |
| `M058/A.xIX.9.10/hypotheses/horizontal` | Additivity, enough projectives in A and B, G-acyclic images of projectives under F and right exactness of G. |
| `M058/A.xIX.9.10/resolutions/horizontal` | Choose the projective resolution of X and construct the Cartan–Eilenberg resolution after F. |
| `M058/A.xIX.9.10/filtration/horizontal` | Apply G, fix signs, totalise and give the horizontal cuts and page indexing. |
| `M058/A.xIX.9.10/derived-comparison/horizontal` | Use IX.7.6 for the first page and identify the second page including the derived functor maps. |
| `M058/A.xIX.9.10/convergence/horizontal` | Prove the horizontal comparison with the associated graded object in these degrees, including boundedness on diagonals. |
| `M058/A.xIX.9.10/naturality/horizontal` | Handle maps and independence from the choices of resolutions, including the M079 continuation. |
| `M058/A.xIX.9.10/abutment/horizontal` | Use IX.8.8 to identify the total cohomology with the left derived composite. State what survives as extension data. |

## Reproduce

Follow the [browser setup](../study/README.md#reproduce-the-checks).
The source tool additionally accepts a private matching copy.

```sh
python3 tools/source.py mod.columns.pages
python3 tools/source.py A.xIX.9.9
python3 tools/work.py coverage --edition A --unit A.p712-715
python3 tools/work.py coverage --edition A --unit A.xIX.9.10
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests/test_column_lift.py
export NODE_PATH="$PWD/build/study/node_modules"
node --test tests/column-lift.test.cjs
ARCHE_EVIDENCE_READING=column-lift node --test tests/evidence-notes.test.cjs
mkdir -p lean/.lake
python3 tools/validate_atoms.py --lean-checks > lean/.lake/column-atoms.lean
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
(cat ../tests/column-lift.lean && grep '^#check Arche\.ColumnLift\.' .lake/column-atoms.lean) | lake env lean --stdin
```

Writer checks at `e2686477` used the pinned project with cached dependencies.
The project build completed and all nine attached declarations and
the candidate-arrow check imported. The axiom reports contained only
`propext`, `Classical.choice` and `Quot.sound`. Small residue identities
are finite Lean proofs by reduction. No separate computer algebra replay
is claimed. Structural and browser tests do not confer independent
mathematical or teaching review. All atoms remain drafts.
