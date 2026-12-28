import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Plans
open Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

/-- For column combinations, the Pythagorean identity and the strict comparison
of Euclidean lengths (squared) for any distinct competitor. -/
theorem shorter_than_the_shadow (X : Matrix I J ℝ) (a : I → ℝ)
    (ha : ∃ c, X *ᵥ c = a) (a' : I → ℝ) (he : Xᵀ *ᵥ a' = Xᵀ *ᵥ a) :
    Xᵀ *ᵥ (a' - a) = 0 ∧ (a' - a) ⬝ᵥ a = 0 ∧
    a' ⬝ᵥ a' = a ⬝ᵥ a + (a' - a) ⬝ᵥ (a' - a) ∧
    (a' ≠ a → a ⬝ᵥ a < a' ⬝ᵥ a') := by
  have hk : Xᵀ *ᵥ (a' - a) = 0 := by rw [mulVec_sub, he, sub_self]
  have ho : (a' - a) ⬝ᵥ a = 0 := by
    obtain ⟨c, rfl⟩ := ha
    rw [dotProduct_mulVec, ← mulVec_transpose, hk, zero_dotProduct]
  have eq : a' ⬝ᵥ a' = a ⬝ᵥ a + (a' - a) ⬝ᵥ (a' - a) := by
    rw [dotProduct_sub, ho, sub_zero, sub_dotProduct, dotProduct_comm a a']
    rw [sub_dotProduct] at ho
    linarith
  refine ⟨hk, ho, eq, fun hn => ?_⟩
  rw [eq, lt_add_iff_pos_right]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((a' - a) i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hn)))

/-- The variance formula for equal, uncorrelated errors of variance v.
The transpose equation is the linear unbiasedness criterion. -/
def variances (X : Matrix I J ℝ) (l : J → ℝ) (v : ℝ) : Set ℝ :=
  {z | ∃ a : I → ℝ, Xᵀ *ᵥ a = l ∧ v * (a ⬝ᵥ a) = z}

private lemma least_of_column (X : Matrix I J ℝ) (l : J → ℝ) (v : ℝ) (hv : 0 < v)
    (a : I → ℝ) (ha : ∃ c, X *ᵥ c = a) (he : Xᵀ *ᵥ a = l) :
    IsLeast (variances X l v) (v * (a ⬝ᵥ a)) := by
  refine ⟨⟨a, he, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  by_cases h : b = a
  · rw [h]
  exact (mul_lt_mul_of_pos_left
    ((shorter_than_the_shadow X a ha b (hb.trans he.symm)).2.2.2 h) hv).le

private lemma attained (X : Matrix I J ℝ) (l : J → ℝ) (v : ℝ) (hv : 0 < v)
    (hl : ∃ a, Xᵀ *ᵥ a = l) : ∃ z, IsLeast (variances X l v) z := by
  have eq : (Xᵀ * X).mulVecLin.range = Xᵀ.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨c, rfl⟩
      exact ⟨X *ᵥ c, mulVec_mulVec c Xᵀ X⟩
    rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_transpose_mul_self, rank_transpose]
  have hm : l ∈ (Xᵀ * X).mulVecLin.range := eq.symm ▸ (show l ∈ Xᵀ.mulVecLin.range from hl)
  obtain ⟨c, hc⟩ := hm
  exact ⟨_, least_of_column X l v hv (X *ᵥ c) ⟨c, rfl⟩ ((mulVec_mulVec c Xᵀ X).trans hc)⟩

/-- The new observation occupies the row indexed by none. -/
def extend (X : Matrix I J ℝ) (r : J → ℝ) : Matrix (Option I) J ℝ :=
  Matrix.of fun i => i.elim r X

def pad (a : I → ℝ) : Option I → ℝ := fun i => i.elim 0 a

omit [Fintype J] in
private lemma pad_eq (X : Matrix I J ℝ) (r : J → ℝ) (a : I → ℝ) :
    (extend X r)ᵀ *ᵥ pad a = Xᵀ *ᵥ a ∧ pad a ⬝ᵥ pad a = a ⬝ᵥ a := by
  constructor
  · ext j
    simp [mulVec, dotProduct, Fintype.sum_option, extend, pad, Option.elim]
  · simp [dotProduct, Fintype.sum_option, pad]

/-- Any target, any extra row. For equality take the identity design and
measure the second parameter again while estimating the first. -/
theorem one_more_result (v : ℝ) (hv : 0 < v) :
    (∀ (X : Matrix I J ℝ) (r l : J → ℝ), (∃ a, Xᵀ *ᵥ a = l) →
      variances X l v ⊆ variances (extend X r) l v ∧
      ∃ old new, IsLeast (variances X l v) old ∧
        IsLeast (variances (extend X r) l v) new ∧ new ≤ old) ∧
    (let X : Matrix (Fin 2) (Fin 2) ℝ := 1
     let l : Fin 2 → ℝ := ![1, 0]
     let r : Fin 2 → ℝ := ![0, 1]
     IsLeast (variances X l v) v ∧ IsLeast (variances (extend X r) l v) v) := by
  constructor
  · intro X r l hl
    have sub : variances X l v ⊆ variances (extend X r) l v := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨h, e⟩ := pad_eq X r a
      exact ⟨pad a, h.trans ha, by rw [e]⟩
    obtain ⟨z, hz⟩ := attained X l v hv hl
    obtain ⟨a, ha, _⟩ := sub hz.1
    obtain ⟨w, hw⟩ := attained (extend X r) l v hv ⟨a, ha⟩
    exact ⟨sub, z, w, hz, hw, hw.2 (sub hz.1)⟩
  · intro X l r
    have e : Xᵀ *ᵥ l = l := by simp [X]
    have a : X *ᵥ l = l := by simp [X]
    have b : extend X r *ᵥ l = pad l := by
      ext i
      cases i with
      | none => simp [extend, Option.elim, mulVec, dotProduct, l, r, pad, Fin.sum_univ_two]
      | some i => exact congrFun a i
    have norm : l ⬝ᵥ l = 1 := by simp [l, dotProduct, Fin.sum_univ_two]
    obtain ⟨h, h'⟩ := pad_eq X r l
    constructor
    · simpa only [norm, mul_one] using least_of_column X l v hv l ⟨l, a⟩ e
    · simpa only [h', norm, mul_one] using
        least_of_column (extend X r) l v hv (pad l) ⟨l, b⟩ (h.trans e)

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Plans
