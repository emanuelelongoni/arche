# Ideals and simplicity

Original drafts for #423. The R index records physical pages 42–44, 63 and 67. The convention for simplicity includes the zero ring.

Run from the Lean project with the pinned Mathlib packages.

    lake env lean Arche/Lessons/Rings/BasicIdeals.lean

In namespace `Arche.BasicIdeals`, `Absorbs` uses zero, subtraction and both multiplication laws, including over a ring without an identity. `unit` uses just the left inverse. `unitAndSubring` also tests whether the ideal contains the ambient identity. `kernel` tests the target identity. `fieldSimple` and `criterion` express field inversion directly and the latter constructs the set of multiples. `matrixRow` works over the reals.

The exercises use `conventions` (which invokes `forget`), `evaluation`, `annihilator`, `sum`, `rationals`, `gaussian` and `criterion`. In the rational example the bottom subring is the integer image by `Subring.mem_bot`. The Gaussian subring is cut out by zero imaginary coefficient. The field exercise and theorem share one argument.
