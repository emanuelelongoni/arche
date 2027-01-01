import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Reduced

private lemma cop {a : ℤ} {b : ℕ} (ha : 0 < a) (odd : Odd a) (h : a.natAbs.Coprime b) :
    (a^2 + 2*(b:ℤ)^2).natAbs.Coprime (2*a*b).natAbs := by
  lift a to ℕ using ha.le
  simp only [Int.natAbs_natCast] at h
  have o : Odd a := by exact_mod_cast odd
  have c : (a^2 + 2*b^2).Coprime (2*a*b) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_right
      · exact (o.pow.add_even (even_two_mul _)).coprime_two_right
      · rw [sq, Nat.coprime_mul_left_add_left]
        exact o.coprime_two_left.mul_left (h.symm.pow_left _)
    · rw [sq b, ← mul_assoc, Nat.coprime_add_mul_right_left]
      exact h.pow_left _
  rw [show (a:ℤ)^2 + 2*(b:ℤ)^2 = ((a^2 + 2*b^2 : ℕ) : ℤ) by push_cast; rfl,
      show 2*(a:ℤ)*b = ((2*a*b : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast, Int.natAbs_natCast]
  exact c

theorem update (x : ℚ) (h : 0 < x) (o : Odd x.num) :
    let y := (x+2/x)/2
    Odd y.num ∧ y.num = x.num^2 + 2*(x.den:ℤ)^2 ∧ (y.den:ℤ) = 2*x.num*x.den := by
  have hn := Rat.num_pos.mpr h
  have hd := x.pos
  have hp : 0 < 2*x.num*(x.den:ℤ) := by positivity
  have hc := cop hn o x.reduced
  have e : (x+2/x)/2 =
      ((x.num^2 + 2*(x.den:ℤ)^2 : ℤ) : ℚ) / ((2*x.num*x.den : ℤ) : ℚ) := by
    push_cast
    conv_lhs => rw [← Rat.num_div_den x]
    field_simp
  dsimp only
  rw [e, Rat.num_div_eq_of_coprime hp hc, Rat.den_div_eq_of_coprime hp hc]
  exact ⟨o.pow.add_even (even_two_mul _),rfl,rfl⟩

end Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Reduced
