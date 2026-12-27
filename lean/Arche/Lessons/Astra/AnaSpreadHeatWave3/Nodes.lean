import Mathlib

namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Nodes

open Real

theorem integer (n : ℕ) (a : ℝ) :
    sin (n * π * a) = 0 ↔ ∃ k : ℤ, (n : ℝ) * a = k := by
  rw [sin_eq_zero_iff, mul_right_comm]
  exact exists_congr fun k => (mul_left_inj' pi_ne_zero).trans eq_comm

theorem rational (n p q : ℕ) (hq : 0 < q) (h : p.Coprime q) :
    sin (n * π * (p / (q : ℝ))) = 0 ↔ q ∣ n := by
  rw [integer, ← mul_div_assoc]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have e : (n : ℤ) * p = q * (k : ℤ) := by
      rw [mul_comm (q : ℤ)]
      exact_mod_cast (div_eq_iff hq').mp hk
    have hd : (q : ℤ) ∣ (n : ℤ) * p := ⟨k, e⟩
    have hd' : q ∣ n * p := by exact_mod_cast hd
    exact h.symm.dvd_of_dvd_mul_right hd'
  · rintro ⟨m, rfl⟩
    refine ⟨↑(m * p), (div_eq_iff hq').mpr ?_⟩
    push_cast
    ring

theorem half (n : ℕ) : sin (n * π * (1/2)) = 0 ↔ 2 ∣ n := by
  simpa using rational n 1 2 (by decide) (by decide)

theorem third (n : ℕ) : sin (n * π * (1/3)) = 0 ↔ 3 ∣ n := by
  simpa using rational n 1 3 (by decide) (by decide)

theorem irrational (a : ℝ) : (∀ n : ℕ, 0 < n → sin (n * π * a) ≠ 0) ↔ Irrational a := by
  constructor
  · intro h
    rintro ⟨q, rfl⟩
    apply h q.den q.den_pos
    refine (integer _ _).mpr ⟨q.num, ?_⟩
    rw [Rat.cast_def]
    exact mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)
  · intro ha n hn hz
    obtain ⟨k,hk⟩ := (integer _ _).mp hz
    apply (irrational_iff_ne_rational a).mp ha k n (by omega)
    rw [Int.cast_natCast]
    exact (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr (by rwa [mul_comm])

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Nodes
