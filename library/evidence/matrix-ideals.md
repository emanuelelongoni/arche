# Matrix and product ideals

Original drafts for #444. The R index records physical pages 47–48 and 69–71. In the Lean project run the following command.

    lake env lean Arche/Lessons/Rings/MatrixIdeals.lean

Arche.MatrixIdeals uses TwoSidedIdeal over arbitrary associative unital rings. The product proof constructs the projections and recombines their members using the coordinate identities. The diagonal additive subgroup is tested separately.

The matrix correspondence uses Matrix.single_mul_mul_single for extraction and Matrix.matrix_eq_sum_single for reconstruction. The forward ideal constructor is TwoSidedIdeal.matrix. The proof of bijectivity uses a fixed corner. The quotient map uses RingHom.mapMatrix and RingCon.lift, with an explicit argument for independence, representatives for surjectivity and an entry test for injectivity. The division ring consequence and numerical shear calculation have separate declarations.

The older complementary idempotent exercise retains its existing certificate in SplittingExercise.lean.
