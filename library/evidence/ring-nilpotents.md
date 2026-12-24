# Nilpotents and idempotents

Roman, Ring Theory (2022), edition R, PDF pages 24 and 41. The seven source
units for #416 are linked in the [index](../index/R/chapter-1.md).
The Lean file is [Nilpotents.lean](../../lean/Arche/Lessons/Rings/Nilpotents.lean).
Its namespace is `Arche.Nilpotents`.

| Units | Declarations | Coverage |
|---|---|---|
| R.n1.nilpotent | zeroIndex | Least positive exponent for zero |
| R.e1.33.residues | residues | Exhaustive reduction of six squares |
| R.t1.34 | geometric | Both products and the unit, without commuting the ring |
| R.e1.33.triangular, R.x1.27 | level, triangular | Entry induction, vanishing power and transpose |
| R.n1.idempotent, R.x1.28 | two, parameters | Squaring test, full classification and the two cases for the lower left entry |

Run `lake env lean -j2 Arche/Lessons/Rings/Nilpotents.lean` inside `lean`.
The entry induction uses zero-based coordinates, so the possible intermediate
indices satisfy the same inequalities after translation. The two-dimensional
calculation separates the scalar matrices by trace before parametrising the
remaining locus. The index records both repairs to the printed solutions.
