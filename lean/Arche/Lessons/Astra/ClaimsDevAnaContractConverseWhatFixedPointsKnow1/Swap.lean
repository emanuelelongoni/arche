import Arche.Lessons.Astra.ClaimsDevAnaContractConverseWhatFixedPointsKnow1.Powers

namespace Arche.Lessons.Astra.ClaimsDevAnaContractConverseWhatFixedPointsKnow1.Swap
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 2)
variable (a b : ℝ)
def T (z : E) : E := !₂[a * z 1, b * z 0]

theorem twice (z : E) : (T a b)^[2] z = (a*b) • z := by
  ext i
  fin_cases i <;> simp [Function.iterate_succ_apply, T] <;> ring

theorem fixed (z : E) : T a b z = z ↔ z 0 = a * z 1 ∧ z 1 = b * z 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun w : E => w 0) h.symm, congrArg (fun w : E => w 1) h.symm⟩
  · rintro ⟨h,k⟩
    ext i
    fin_cases i
    · exact h.symm
    · exact k.symm

theorem unit (h : a*b = 1) (z : E) : T a b z = z ↔ z 0 = a * z 1 := by
  rw [fixed]
  exact ⟨And.left, fun k => ⟨k, by rw [k, ← mul_assoc, mul_comm b, h, one_mul]⟩⟩

theorem other (h : a*b ≠ 1) (z : E) : T a b z = z ↔ z = 0 := by
  constructor
  · intro hz
    have e : (a*b - 1) • z = 0 := by
      rw [sub_smul, one_smul, ← twice, Function.iterate_succ_apply, hz,
        Function.iterate_one, hz, sub_self]
    exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h)
  · rintro rfl
    simp [fixed]

theorem fourth (h : a*b = -1) : (T a b)^[4] = id := by
  funext z
  rw [show 4 = 2+2 from rfl, Function.iterate_add_apply, twice, twice, h]
  simp

lemma dsq (x y : E) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem bound :
    (∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (T a b x) (T a b y) ≤ k * dist x y) ↔
      max |a| |b| < 1 := by
  constructor
  · rintro ⟨k,hk,h1,h⟩
    have aux (z : E) := pow_le_pow_left₀ dist_nonneg (h z 0) 2
    have ha := aux !₂[0,1]
    have hb := aux !₂[1,0]
    simp only [mul_pow, dsq] at ha hb
    simp [T] at ha hb
    rw [max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> nlinarith
  · intro h
    let k := max |a| |b|
    have hk : 0 ≤ k := (abs_nonneg a).trans (le_max_left _ _)
    refine ⟨k,hk,h,fun x y => ?_⟩
    have ha : a^2 ≤ k^2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
    have hb : b^2 ≤ k^2 := by
      rw [← sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    apply le_of_sq_le_sq _ (mul_nonneg hk dist_nonneg)
    rw [mul_pow, dsq, dsq]
    change (a*x 1-a*y 1)^2 + (b*x 0-b*y 0)^2 ≤ _
    rw [← mul_sub, ← mul_sub, mul_pow, mul_pow, mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ha (sq_nonneg _))

theorem certificate :
    (Powers.Contracts (T a b) ↔ max |a| |b| < 1) ∧
    (∀ z, (T a b)^[2] z = (a*b) • z) ∧
    ((∃ n : ℕ, 0 < n ∧ Powers.Contracts ((T a b)^[n])) ↔ |a*b| < 1) ∧
    (a*b = 1 → ∀ z, T a b z = z ↔ z 0 = a * z 1) ∧
    (a*b ≠ 1 → ∀ z, T a b z = z ↔ z = 0) ∧
    (a*b = -1 → (T a b)^[4] = id) :=
  ⟨bound a b, twice a b, Powers.powers _ _ (twice a b), unit a b, other a b, fourth a b⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaContractConverseWhatFixedPointsKnow1.Swap
