import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneInFive.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.det.division.one-in-five`, stated in the problem
"An empty parallelogram". Points with whole coordinates are pairs of integers.
-/

/-- The determinant of two integer vectors in the plane. -/
def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- The integer point `p` is `s v + t w` in the real plane. -/
def IsPoint (v w p : ℤ × ℤ) (s t : ℝ) : Prop :=
  (p.1 : ℝ) = s * v.1 + t * w.1 ∧ (p.2 : ℝ) = s * v.2 + t * w.2

/-- The parallelogram of the points `s v + t w` with `s` and `t` from 0 to 1 contains no integer
points except its corners. -/
def IsEmptyParallelogram (v w : ℤ × ℤ) : Prop :=
  ∀ (p : ℤ × ℤ) (s t : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → IsPoint v w p s t →
    p = 0 ∨ p = v ∨ p = w ∨ p = v + w

/-- `s D = det(p, w)` and `t D = det(v, p)` for a point `p = s v + t w`. -/
theorem IsPoint.coords {v w p : ℤ × ℤ} {s t : ℝ} (h : IsPoint v w p s t) :
    s * (det v w : ℝ) = det p w ∧ t * (det v w : ℝ) = det v p := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [det]
  push_cast
  rw [h₁, h₂]
  constructor <;> ring

/-- Part (a) of the problem. -/
theorem empty_of_det {v w : ℤ × ℤ} (hD : det v w = 1 ∨ det v w = -1) :
    IsEmptyParallelogram v w := by
  intro p s t hs₀ hs₁ ht₀ ht₁ h
  -- `s` and `t` are whole
  have whole : ∀ (x : ℝ) (k : ℤ), x * (det v w : ℝ) = k → 0 ≤ x → x ≤ 1 → x = 0 ∨ x = 1 := by
    intro x k hx h₀ h₁
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, x = m := by
      rcases hD with e | e <;> rw [e] at hx
      · exact ⟨k, by simpa using hx⟩
      · exact ⟨-k, by push_cast at hx ⊢; linarith⟩
    have a₀ : 0 ≤ m := by exact_mod_cast h₀
    have a₁ : m ≤ 1 := by exact_mod_cast h₁
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
  obtain ⟨h₁, h₂⟩ := h.coords
  obtain ⟨e₁, e₂⟩ := h
  rcases whole s _ h₁ hs₀ hs₁ with rfl | rfl <;> rcases whole t _ h₂ ht₀ ht₁ with rfl | rfl <;>
    simp only [zero_mul, one_mul, zero_add, add_zero] at e₁ e₂
  · exact Or.inl (Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂))))
  · exact Or.inr (Or.inl (Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂))))

/-- In an empty parallelogram every integer point is a combination of `v` and `w` with integer
coefficients: subtract the whole parts. -/
theorem combination {v w : ℤ × ℤ} (hD : det v w ≠ 0) (he : IsEmptyParallelogram v w)
    (p : ℤ × ℤ) : ∃ m n : ℤ, p = m • v + n • w := by
  have hD' : (det v w : ℝ) ≠ 0 := by exact_mod_cast hD
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * det v w = det p w := ⟨_, div_mul_cancel₀ _ hD'⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * det v w = det v p := ⟨_, div_mul_cancel₀ _ hD'⟩
  have h₁ : (p.1 : ℝ) = s * v.1 + t * w.1 := by
    refine mul_right_cancel₀ hD' ?_
    rw [add_mul, mul_right_comm, hs, mul_right_comm, ht]
    simp only [det]; push_cast; ring
  have h₂ : (p.2 : ℝ) = s * v.2 + t * w.2 := by
    refine mul_right_cancel₀ hD' ?_
    rw [add_mul, mul_right_comm, hs, mul_right_comm, ht]
    simp only [det]; push_cast; ring
  -- what is left after the whole multiples are subtracted
  have hq : IsPoint v w (p - ⌊s⌋ • v - ⌊t⌋ • w) (Int.fract s) (Int.fract t) := by
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Int.fract] <;> push_cast
    · rw [h₁]; ring
    · rw [h₂]; ring
  rcases he _ _ _ (Int.fract_nonneg s) (Int.fract_lt_one s).le (Int.fract_nonneg t)
    (Int.fract_lt_one t).le hq with h | h | h | h
  · exact ⟨⌊s⌋, ⌊t⌋, by rw [sub_sub] at h; exact sub_eq_zero.1 h⟩
  · exact ⟨⌊s⌋ + 1, ⌊t⌋, by rw [sub_sub, sub_eq_iff_eq_add] at h; rw [h, add_smul, one_smul]; abel⟩
  · exact ⟨⌊s⌋, ⌊t⌋ + 1, by rw [sub_sub, sub_eq_iff_eq_add] at h; rw [h, add_smul, one_smul]; abel⟩
  · exact ⟨⌊s⌋ + 1, ⌊t⌋ + 1, by
      rw [sub_sub, sub_eq_iff_eq_add] at h; rw [h, add_smul, add_smul, one_smul, one_smul]; abel⟩

/-- Part (b) of the problem. -/
theorem det_of_empty {v w : ℤ × ℤ} (hD : det v w ≠ 0) (he : IsEmptyParallelogram v w) :
    det v w = 1 ∨ det v w = -1 := by
  obtain ⟨a, b, h₁⟩ := combination hD he (1, 0)
  obtain ⟨c, d, h₂⟩ := combination hD he (0, 1)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h₁ h₂
  obtain ⟨p, q⟩ := h₁
  obtain ⟨r, s⟩ := h₂
  refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (a * d - b * c) ?_)
  have e : det v w * (a * d - b * c) =
      (a * v.1 + b * w.1) * (c * v.2 + d * w.2) - (a * v.2 + b * w.2) * (c * v.1 + d * w.1) := by
    simp only [det]; ring
  rw [e, ← p, ← q, ← r, ← s]
  norm_num

/-- The claim `m6`. -/
theorem certificate :
    -- parts (a) and (b)
    (∀ v w : ℤ × ℤ, det v w ≠ 0 →
      (IsEmptyParallelogram v w ↔ det v w = 1 ∨ det v w = -1)) ∧
    -- part (c): the determinant is 1, and the first side is longer than 1000
    (det (1000, 1) (999, 1) = 1 ∧ (1000 : ℝ) < √(1000 ^ 2 + 1 ^ 2)) ∧
    -- part (d)
    (∀ a b : ℤ, (∃ c d : ℤ, a * d - b * c = 1 ∨ a * d - b * c = -1) ↔
      ∀ k : ℤ, k ∣ a → k ∣ b → k = 1 ∨ k = -1) := by
  refine ⟨fun v w hD => ⟨det_of_empty hD, empty_of_det⟩,
    ⟨by norm_num [det], Real.lt_sqrt_of_sq_lt (by norm_num)⟩, fun a b => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨c, d, h⟩ k ha hb
    have hk : k ∣ a * d - b * c := dvd_sub (ha.mul_right d) (hb.mul_right c)
    refine Int.isUnit_iff.1 (isUnit_of_dvd_unit hk (Int.isUnit_iff.2 h))
  · have hab : IsCoprime a b := by
      rw [← isRelPrime_iff_isCoprime]
      exact fun k ha hb => Int.isUnit_iff.2 (h k ha hb)
    obtain ⟨x, y, hxy⟩ := hab
    exact ⟨-y, x, Or.inl (by linear_combination hxy)⟩

end Arche.Developments.OneInFive.Claim6
