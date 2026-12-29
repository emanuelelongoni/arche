import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Nodes
open Real
noncomputable section
def b (a : ℝ) (n : ℤ) := 2 * sin (n*π*a) / (a*(1-a)*π^2*n^2)

lemma zero {a : ℝ} (ha : 0 < a) (hu : a < 1) {n : ℤ} (hn : 1 ≤ n) :
    b a n = 0 ↔ sin (n*π*a) = 0 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h' := sub_pos.mpr hu
  unfold b
  rw [div_eq_zero_iff]
  have nz : a*(1-a)*π^2*n^2 ≠ 0 := by positivity
  simp [nz]

lemma even (n : ℤ) : sin (n*π*(1/2)) = 0 ↔ Even n := by
  rw [sin_eq_zero_iff]
  constructor
  · rintro ⟨m,hm⟩
    have e : (n:ℝ) = m+m := by
      apply mul_right_cancel₀ pi_ne_zero
      linarith
    exact ⟨m,by exact_mod_cast e⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,by push_cast;ring⟩

theorem certificate :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ n : ℤ, 1 ≤ n → (b a n = 0 ↔ sin (n*π*a) = 0) ∧
      ¬ (sin (n*π*a) = 0 ∧ b a n ≠ 0)) ∧
    (∀ n : ℤ, 1 ≤ n → (b (1/2) n ≠ 0 ↔ Odd n)) ∧
    ∀ n : ℤ, sin (n*π/3) = 0 ↔ sin (2*n*π/3) = 0 := by
  refine ⟨fun a ha hu n hn => ⟨zero ha hu hn,fun h => h.2 ((zero ha hu hn).mpr h.1)⟩,?_,?_⟩
  · intro n hn
    rw [ne_eq,zero (by norm_num) (by norm_num) hn,even,Int.not_even_iff_odd]
  intro n
  rw [sin_eq_zero_iff,sin_eq_zero_iff]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨2*m,by push_cast;linarith⟩
  · rintro ⟨m,hm⟩
    exact ⟨n-m,by push_cast;linarith⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Nodes
