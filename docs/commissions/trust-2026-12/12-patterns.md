# Patterns, their number, and a full turn that cannot be undone

December 2026. Several inquiries took theorems about patterns and turns on trust. This note lists them, what was already proved, and what was written to close the gap. Written by Opus 5.6. The new atoms, the reading and its drills are drafts. All proofs have a Lean certificate. One claim of the reading, `t1`, and one drill, `parts-of-a-stretched-net`, do not have one yet. No independent review has happened.

## Proved elsewhere

| Fact | Where |
|---|---|
| A single full turn of a book on two ribbons cannot be undone, two full turns can | `top.sheets.rotations`; the loops of all rotation groups in `top.fibrations.rotation-groups` |
| Finitely generated groups in which every cube, or every fourth power, is trivial are finite | `grp.geometric.exponent-three`, `grp.geometric.exponent-four` |
| Reflections in the sides of a triangle tile the plane | `geo.tilings.poincare` |
| The translations of a crystallographic group span the space | `grp.crystal.bieberbach` |
| The eight plane groups without rotations and reflections together | `grp.crystal.rotations-and-one-reflection` |

## Written here

| Fact | Atoms |
|---|---|
| The nine plane groups with rotations and reflections | `grp.crystal.rotations-and-mirrors` |
| There are exactly seventeen plane groups; every row of the table is now proved | `grp.crystal.seventeen`, now with a proof |
| Two patterns have the same bill (centres, corners, borders, and the shape of the folded paper) exactly if they are of the same kind | `grp.crystal.folding` |
| Isomorphic groups differ by a change of coordinates (Bieberbach's second theorem) | `grp.crystal.affine` |
| In each dimension there are only finitely many kinds (Bieberbach's third theorem) | `grp.crystal.finitely-many`, with `grp.crystal.round-lattice` and `grp.crystal.finite-matrix-groups` |
| Lattice and point group, up to isomorphism, do not determine the group, even if one point is fixed by a motion for every linear part | `grp.crystal.false-lattice-and-point-group` |
| Problems: thirteen classes of finite matrix groups; which kinds are rigid | `x.grp.crystal.thirteen`, `x.grp.crystal.rigid` |

The reading `dev.grp.crystal.seventeen.footprints`, "How many patterns can fill the plane?", tells the proof for the plane.

## Where the arguments come from

- The proofs are written out from standard ideas; the plane case is worked out from the images of one centre.
- The numbers of kinds in dimensions 3 to 6 are reported, not proved. They are taken from the OEIS, sequences A004029 and A006227, read on 28 December 2026.

## Not written

A reading on the book and the ribbons. The theorem is proved (above), and the inquiry on small groups tells it with its proof. The plan has a place for the reading: `coverings/where-coverings-come-from`.
