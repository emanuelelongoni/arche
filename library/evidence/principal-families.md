# Ideals and divisibility in principal ideal domains

Original drafts for Roman, Ring Theory (2022), physical pages 104–106 and 110–115. Page 25 fixes the convention for the product of two rings.

PrincipalFamilies.lean uses arbitrary indexed families, with finite support for linear combinations and finite coefficient functions for the Bézout test. The nonzero coefficient test permits repeated entries. The zero counterexample includes the ring hypotheses. The quotient certificate computes images of principal inverse images. Nonempty chains use their directed supremum, with an explicit generator capture argument. The empty chain has a separate bound. Integer pairs use coordinatewise multiplication and the Diophantine equation uses the positive integer gcd.

Proofs and solutions name the complete Lean conclusions in their individual scope records. Some declarations work for more general rings or families than the corresponding statements.
