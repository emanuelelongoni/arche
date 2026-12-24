# Units and one-sided inverses

Original exposition for #412, Roman, Ring Theory (2022), physical pages 14–15, 17–18, 21–22, 36 and 39–40. The book index compares the corrected ambient ring on page 21 and the missing nonzero check on page 39.

ColumnFinite.lean uses the action on finitely supported vectors. The basis vector numbered zero is the first column. The row freedom in a right inverse is unrestricted since each column gains at most one entry.

OneSidedUnits.lean uses all real sequences for the shift counterexample and ordinary composition for multiplication. It checks product rules, the three implications for right inverses, the multiplicative group of units and the six residue examples.
