import Mathlib
open Real
example : |exp (sin (2*π/33)) - 1.208349| < 0.001 := by
  norm_num
  bound
example : |cos (2*π/65) - 0.99533| < 0.00001 := by
  norm_num
  bound
