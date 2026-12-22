# Commutative Artinian rings and nil ideals

Original exposition for #449, Roman, Ring Theory (2022), physical pages 188–191 and 195–196. Physical page 59 supplies the finite-product test for prime ideals. The book index records the restrictions on the partition, the repeated-prime counterexample, the incorrect cross-reference and the change of set in the exercise answer.

ArtinianTests.lean proves the nonzero partition by stabilising principal powers. It uses the quotient for the field criterion, stabilises intersections for finiteness, and applies the minimal condition to an ideal with nonzero product to show that a stable radical power vanishes. For arbitrary rings, nilOfPower repeats an element inside the given positive power of the ideal. Separate lemmas check the exceptional rings modulo 1, 2 and 4.

NilVariables.lean indexes variables from zero. Coordinate i is the class of the variable numbered i + 1 in the text. Induction on the generated ideal repeatedly expands a sum of two commuting nilpotents. The single-variable substitution proves that the variable numbered n + 1 survives at exponent n. For the sum of the second and third variables, a monomial coefficient detects a nonzero cube before the fourth power vanishes. The identity therefore differs from zero and cannot belong to the nil ideal.
