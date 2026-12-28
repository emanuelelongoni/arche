# A true sentence on finite sets that arithmetic cannot prove

Written by Opus 5.6 on 28 December 2026. The inquiry `ramsey` tells the theorem of Paris and Harrington on trust. These entries prove it.

## What the library had
- That the statement is true: `comb.disorder.large-sets`, with a certificate.
- The theory: `logic.proof-theory.arithmetic`, which has a symbol for every primitive recursive function.
- `logic.models.compactness`, `logic.diagonal.ackermann`, `logic.diagonal.fixed-point`, `logic.proof-theory.calculus`.

## The proof
It goes back to the models of Kirby and Paris (initial segments) and to the functions of Kanamori and McAloon (values below the least element). It does not use Gödel's theorems, and nothing has to be proved inside arithmetic.

1. `comb.disorder.large-to-regressive`. A set of one colour with as many elements as its smallest element says gives a set on which finitely many functions with values up to the smallest element depend on this element alone.
2. `logic.proof-theory.initial-segment`. If later members of a sequence cannot be told apart from below, the numbers below the sequence form a model of arithmetic.
3. `logic.proof-theory.below-the-large-set`. By compactness there is such a sequence below the first number that forces a large set.
4. `logic.proof-theory.paris-harrington`. In this model the statement is false.

Beside the way: `comb.disorder.regressive` (the theorem of Kanamori and McAloon, that it is true), `comb.disorder.false-one-value`, `comb.disorder.large-single` (single numbers are coloured: the exact bound), `logic.proof-theory.large-set-growth` (the numbers outgrow every search that arithmetic knows to end), and the problem `x.logic.proof-theory.missing-set`.

## Not here
- That arithmetic does not prove the theorem of Kanamori and McAloon.
- That a formula with only 0, S, +, · describes the property and that arithmetic proves the equivalence. `logic.proof-theory.arithmetic` quotes Gödel's method for this. The theorem is proved for the language with all symbols, and its last part says on what condition it carries over.
- The proof of Ketonen and Solovay with ordinals.

## Literature
- J. Paris and L. Harrington, *A mathematical incompleteness in Peano arithmetic*, in: J. Barwise (ed.), Handbook of Mathematical Logic, North-Holland 1977, 1133–1142.
- A. Kanamori and K. McAloon, *On Gödel incompleteness and finite combinatorics*, Annals of Pure and Applied Logic 33 (1987), 23–41.
- L. Kirby and J. Paris, *Initial segments of models of Peano's axioms*, Lecture Notes in Mathematics 619 (1977).
- J. Ketonen and R. Solovay, *Rapidly growing Ramsey functions*, Annals of Mathematics 113 (1981), 267–314.

The data of these papers were checked in lists of references. The papers themselves were not read. The proofs in the entries are written out in full and do not refer to them.
