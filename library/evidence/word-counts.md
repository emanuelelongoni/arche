# Which words does a counter forget?

M086 · #248 · [Try the two lists](../study/word-counts.html) before reading
this guide. The [cluster](../clusters/word-counts.json) and its
[31 draft atoms](../atoms/word-counts/) belong to the return through free
and abelian groups in #170. The original task and both worked solutions
are part of the public, offline reading.

## Reader routes and boundaries

* Start with reversible buttons and try P and Q. In the first hint keep r
  fixed. In the second try swaps on three positions. Only a permutation
  and its inverse are needed for that experiment. The optional reconstruction
  of descent takes group maps, freeness, normal kernels and the quotient
  property as background. A reader who already knows descent can skip it.
  The list, the order of composition and the notation F, N, G, π remain visible.
* At [the additive question](../study/word-counts.html#counts), the first
  hint asks for separate tallies. The second offers directions in ℤ². Use
  signed integer combinations, congruences, and factorisation through a
  surjection when its kernel is killed. For the final comparison quote
  the usual universal property of the derived quotient. No choice of basis
  for an arbitrary module, rank theorem or general Smith algorithm is needed.
* Leave a proposed change of coordinates in the box. Visit the optional
  [mixer](../study/coordinates.html) from M029 and close its tab. Recover
  each coefficient uniquely, as in `lin.coords.test`. Here only integer
  inverses work. No rational division is imported. The reader can enter
  without having mixed any signals.
* On the [six-hour clock](../study/word-counts.html#clock), the first
  hint reduces the job to r. The second suggests comparing a full and
  half turn, then offers the two directions for reading a new word.
  A direct arrival can recover the lists and return to the same attempt.
  The clock prompt defines both axes. The optional recap supplies the
  counter rule and a round trip to its derivation. The solution checks
  both words and traces piece 1 without assuming an earlier reveal.
  The setting (1,2) would be lost by dividing a row by two. The comparison
  of the empty sequence with c sends the learner back to the original
  message question. Work in a text box lasts in that tab until reload.
  No assessment or durable attempt is inferred.

The warrant for the bridge is T ∘ e = f on the free group followed by
exact kernel descent. Equality of the two matrices cannot establish equality of the
original normal closures. The example separates marked
presentations. No claim about abstract classification of the two groups
or least possible size of a witness is required.

## Read the formal argument

The [certificate](../../lean/Arche/Lessons/Free/WordCounts.lean) is imported
in [the project](../../lean/Arche/Lessons.lean). The
[type checks](../../tests/word_counts.lean) import `Arche` and both
TauCeti modules for actions and Yoneda. Names below are in
`Arche.WordCounts`. For letters, false and true are x and y. For lists,
false and true are P and Q. A presented group is the free group modulo
the normal closure. Multiplicative wrappers on ℤ², C₂ × ℤ and C₆ turn
addition into a product and integer scaling into powers. The arbitrary
target is a commutative group in any universe. We use row coordinates.

| Reading and draft target | Declarations and what to check |
| --- | --- |
| [Descent](../atoms/word-counts/grp.tally.descent.proof.yaml) | `tryPair` uses `FreeGroup.lift` and `FreeGroup.ext_hom`. In `normal`, apply minimality to the kernel and check both listed elements in reverse. In `descend`, quote `QuotientGroup.lift` and use surjectivity of the quotient map for uniqueness. Necessity follows by evaluating both words. `descent` bundles both equivalences. |
| [Cancel](../atoms/word-counts/grp.tally.cancel.proof.yaml) and [separate](../atoms/word-counts/grp.tally.same.witness.yaml) | `cancelCommutator` undoes y then x on the right. `cancel` uses r = 1. `swaps` checks the two squares, each move of piece 1 and both second words in permutations of indices 0,1,2. `different` uses the kernel to exclude the changed word from the first normal closure. `lostOrder` pairs this with equality of the changed row. The first word is shared. |
| [Read pairs](../atoms/word-counts/grp.tally.evaluate.proof.yaml) | `axes` and `realise` give the axes and a preimage xⁱyʲ. `evaluate` gathers powers by commutativity. `viaCounts` checks agreement on both generators and concludes by freeness. |
| [Admissibility](../atoms/word-counts/grp.tally.allowed.proof.yaml) and [matrix](../atoms/word-counts/grp.tally.rows.proof.yaml) | `invisible` cancels the middle factors in any commutative target. `allowed` combines `descend`, the product square and `cancel`. `additiveTest` gives both conclusions. `rows` computes (2,2) and (4,4). `sameMatrix` checks all four entries for either list. |
| [Basis changes](../atoms/word-counts/grp.tally.basis.proof.yaml) | The matrix names P,Q in Lean are the left and right multipliers, separate from the list parameter. `reduction` checks the intermediate rows, the diagonal and two-sided integer inverses of both multipliers. `basis` reconstructs (i,j) and forces the unique coefficients (i,j−i). |
| [Encode](../atoms/word-counts/grp.tally.encode.yaml) and [track the image](../atoms/word-counts/grp.tally.image.proof.yaml) | `encode` is an additive map wrapped as a group map. `onto` chooses an integer representative and recovers j. `kernel` tests divisibility by two and equality of coordinates. `kills` checks the rows and invokes normality. `multiples` realises each erased pair by a power of r. `image` proves both directions. |
| [Projection](../atoms/word-counts/grp.tally.projection.proof.yaml) and [universal property](../atoms/word-counts/grp.tally.universal.proof.yaml) | `q` descends the composite. `counter` combines `projection` on all representatives with `coordinates` on both generators and surjectivity. In `respects` the proposed reader kills each image of rᵏ. In `universal` use `MonoidHom.liftOfSurjective` for the quotient property of E. Check the composite on π(w) using `viaCounts`, then use surjectivity of q for uniqueness. |
| [Return to the quotient](../atoms/word-counts/grp.tally.identify.proof.yaml) and [whole task](../atoms/word-counts/x.grp.tally.board.solution.yaml) | `identify` forms the two maps by `Group.Abelianization.lift` and `universal`. Compare after the canonical projection using `Group.Abelianization.hom_ext`, then after q using its surjectivity. `compareQuotient` and `quotient` expose compatibility. `answer` combines the difference, the unchanged row and the isomorphism over the group. |
| [Clock](../atoms/word-counts/x.grp.tally.clock.solution.yaml) and [halving](../atoms/word-counts/grp.tally.halve.witness.yaml) | `clockTest` specialises `allowed`. In `clock` test both settings and both lists, deriving impossibility even of existence from forced uniqueness. `half` checks both sides of the counterexample. Apply `realise` and the counter formula to x⁻¹y³, and evaluate directly in C₆. `viaCounts` covers all additive readings. `messages` checks the commutator and empty programme in both representations. |

## Source and overlap decisions

Aluffi, *Algebra, Chapter 0*, supplied corrected reprint, matches the SHA-256
in the two maps below. The labelled passages and printed pages were checked
against the copy. Original applications are distinguished from the two
printed ingredients. A private copy is optional.

* [II §5.4, Claim 5.4](../sources/A.p096-099.tallies.json), PDF 99,
  printed 76. The coordinate formula with two entries supplies T. We add
  the comparison with e by freeness.
* [II §8.2, Presentations](../sources/A.p120-123.words.json), PDF 122,
  printed 99. Use the paragraph specifying the kernel by a list of words
  and its normal closure. Our change of relator, boards and exercise are
  original. M049 #212 retains the word-extension lesson and the broader
  chapter. Its assignment owns both page ranges. No numbered start is claimed.

The [original revision](../migration/revision.json) is `376511c9`.
The [crosswalk](../migration/crosswalk.json) preserves these IDs.
Line ranges below refer to the archived lessons. The batch keys
use [the original ordering](../../commission/groups.csv) at `ca3c72a9`.

| Return and source | Decision |
| --- | --- |
| G.free.050 · 04-free-group 132–138, 237–255 | Reuse [freeness](../atoms/free/grp.free.universal-property.yaml). The word-evaluation proof remains inherited. This slice uses freeness to pin down two maps. |
| G.free.041 · 07-presentations 146–169, 207–224 | Reuse [presentation](../atoms/free/grp.free.presentation.yaml). The largest-model argument takes a generating pair to get a surjection. Our target need not be generated by the chosen values. |
| G.free.050 · 08-von-dyck 177–185, 238–255 and 256–277 | [Factor through the quotient](../atoms/free/grp.free.von-dyck.proof-factor-through-the-quotient.yaml). For the given free map use surjectivity of π to fix the factor. The separate moves proof and image clause remain outside this check. |
| G.free.035 · 08-von-dyck 218–224 and 376–393 | [Homomorphisms out of a presentation](../atoms/free/grp.free.homs-out-of-a-presentation.yaml), parts 1–2. The inherited proof regroups letters. Here agreement on the generators identifies T ∘ e. Part 3 presents the derived quotient by adjoining commutators. This return constructs a concrete universal counter instead. |
| G.free.010 · 08-von-dyck 458–470 and G.free.019 · 07-presentations 451–459 | The dihedral and quaternion examples have different rows. The [old false claim](../atoms/free/grp.free.false-isomorphic-presentations-have-equal-normal-closures.yaml) starts with isomorphism of presented groups. Our failed test starts with equal ordered rows. |
| G.abelian.025 · 09-free-abelian 122–149, 191–212 | Reuse [integer combinations](../atoms/abelian/grp.abelian.free-abelian-group.yaml) and compare the [coordinate extension](../atoms/abelian/grp.abelian.free-abelian-universal-property.proof-coordinates.yaml). Only two axes are needed here. |
| G.abelian.033–034 · 10-smith-normal-form 137–160 | Keep the [row convention](../atoms/abelian/grp.abelian.relation-matrix.yaml). Compute one pair of invertible moves. The general existence and uniqueness theorems are separate. |
| G.abelian.008 · 10-smith-normal-form 587–595 | The [one-relation example](../atoms/abelian/grp.abelian.eg-one-relation-z-x-c2.yaml) uses (2,4) and j−2i. Reusing its coordinates would give a wrong map here. |
| G.solvable.003 and .002 · 01-commutators 94–102 and 02-derived-subgroup 170–174 | Keep xyx⁻¹y⁻¹ and quote the [usual universal property](../atoms/solvable/grp.solvable.abelianisation-universal-property.yaml) for the final comparison. M087 retains those batches. |

The free [blueprint](../migration/source/blueprint/grp.free.yaml) lines
180, 338, 346, 387, 398 and the [abelian plan](../migration/source/groups/abelian/plan.yaml)
lessons 9–10 cover the inherited ingredients. No pending target matches
the new problem. The [planned](../migration/target-status.json) automorphism
result in #167 at `965f6f91` and #169 at `96bcf7e5` uses exponent **columns**
of generator images to represent free-group automorphisms. Here we write
rows for listed words, with no free-group automorphism assertion.
No changes to those revisions, their owners, the two pending ledgers,
#120, #168 or the pinned dependency graph.

## Reproduce and continue

Use the [browser setup](../study/README.md#reproduce-the-checks) and
the project’s pinned dependencies. From the repository root run

```sh
python3 tools/source.py grp.tally.evaluate
python3 tools/source.py A.p120-123.words
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 tools/validate_atoms.py --report
python3 -m pytest -q tests
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/word-counts.test.cjs
(cd lean && export LEAN_NUM_THREADS=2 && lake exe cache get && lake build && lake env lean ../tests/word_counts.lean && lake env lean ../tests/two_point_action.lean)
python3 tools/work.py coverage --edition A --passage A.p096-099
python3 tools/work.py coverage --edition A --passage A.p120-123
```

At `8a4a40db` on integration tip `ec9c026c`, the pinned Lean 4.37.0-rc1
project built incrementally (18,509 jobs) in a private copy of the
dependency cache. Both project importer checks passed. The 17 printed
axiom lists used only `propext`, `Quot.sound` and, on some declarations,
`Classical.choice`. The two [coordinate](../../commission/coverage/A.p096-099.tallies.json)
and [presentation](../../commission/coverage/A.p120-123.words.json)
records originally bound all ten proof imports to that revision. The two witnesses,
two solutions and counter construction have their own Lean links and
appear in the proof table above. The coverage counter counts proof atoms.
Both private-copy lookups matched the supplied fingerprint.

The catalogue reported 31 drafts, ten proofs with exact targets, 31
prerequisite lists and eight links. All 64 unresolved citation targets
remain unrelated to this slice. The frozen graph and anchor checks
passed. Five Playwright 1.65.2 Chromium journeys passed at 320 pixels
after clarifying that E kills rows and E ∘ e kills words. The rendered
tables were also inspected at 390 pixels. All 226 Python tests passed.

Review of `924fa5f2` found a missing introduction on direct clock entry
and references to the homomorphism definition where preservation of
inverses and powers was used. In `072b4d27` on `a49a7234`, the clock
exercise supplies its own context. All seven narrow-screen journeys
passed, including the return through the lists with scripts on and off.
Two statement prerequisites now require reading the definition. The
signed-count calculation and five proofs apply the
[preservation theorem](../atoms/homomorphisms/grp.homs.hom-preserves-structure.yaml)
at the exact inverse or exponent step, including the two matrix rows.

Only five import fingerprints changed. For those statement and proof
pairs the only changes are in `requires`. The Lean module, type checks,
toolchain, manifest and Lake configuration were compared byte for byte
with the inputs of the earlier run. The updated fingerprints reuse that
run. No new Lean build was performed for this repair. The catalogue,
frozen graph and anchor checks passed. Both passage reports again list
all ten imports within their recorded scopes.

Writer checks and review remain separate. The [public catalogue tests](../../tests/test_word_counts.py)
trace the two printed passages and the independent exercise. The [browser checks](../../tests/word-counts.test.cjs)
exercise the cold, familiar and clock entries. Finite swaps and clock
settings are proved in Lean. No separate Sage replay, exhaustive search
or minimality claim. Independent mathematical and teaching readings of
the actual revision and owner acceptance remain open. Every atom is draft.

* Opening key `M086/M086.q03/two-lists/signed-counts`. This solves the
  concrete free-presentation problem. For arbitrary generator sets the
  free abelianisation and the complete comparison with the inherited
  rank proof remain open.
* Next take `M086/M086.q02/relator-pair/coequaliser`. Start with the two
  maps out of a free group on relation labels, one sending the labels to
  the listed words and one to the identity. Test the coequaliser property
  in groups, contrasting the [Set construction](../study/forks.html).
  Treat the kernel and both universality directions explicitly.
* M086.q01 retains the naturality and adjunction problem. M086.q04 and
  M086.q05 retain the PID comparison and divisibility versus injectivity.
  The 92 free and 76 abelian batches retain the stable ranges
  `M086/G.free.001–092/survey/return` and
  `M086/G.abelian.001–076/survey/return`. The table records bounded
  uses only. No whole batch closes, and no existing ID is renumbered.
