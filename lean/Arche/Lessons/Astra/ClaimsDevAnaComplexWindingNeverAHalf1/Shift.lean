import Arche.Lessons.FredholmOperators.ToeplitzProducts

open scoped InnerProductSpace
open Arche.Lessons.FredholmOperators Arche.Lessons.FredholmOperators.ToeplitzProducts
open Arche.Lessons.FourierSeries.Bessel
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Shift

abbrev R := toeplitz (e 1)
abbrev L := toeplitz (e (-1))
def coeff (h : Hardy) (k : ℕ) := ⟪b k, (h : L2)⟫_ℂ
def atPoint (a : ℂ) (h : Hardy) := ∑' k, coeff h k * a ^ k
def times (a : ℂ) : Hardy →L[ℂ] Hardy := R - a • (1 : Hardy →L[ℂ] Hardy)

private lemma cancel (x : Hardy) : L (R x) = x := by
  apply ext_hardy
  intro k hk
  unfold L R
  rw [power_coord _ _ hk, power_coord _ _ (by omega)]
  simp

private lemma invert {a : ℂ} (ha : ‖a‖ < 1) (k : ℤ) :
    Function.Bijective (1 - a • toeplitz (e k) : Hardy →L[ℂ] Hardy) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul]
  have le : ‖toeplitz (e k)‖ ≤ 1 := (toeplitz_norm _).trans_eq (AddCircle.fourier_norm _)
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) le) ha

private lemma conv {a : ℂ} (ha : ‖a‖ < 1) (h : Hardy) :
    Summable (fun k => coeff h k * a ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left ‖h‖) ?_
  intro k
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_inner_le_norm (b k) (h : L2)).trans (by rw [b.orthonormal.1, one_mul]; exact le_rfl)

-- The backward shift makes the evaluation telescope.
private lemma eval {a : ℂ} (ha : ‖a‖ < 1) (h : Hardy) :
    atPoint a ((1 - a • L : Hardy →L[ℂ] Hardy) h) = coeff h 0 := by
  let f := fun k => coeff h k * a ^ k
  have hf : Summable f := conv ha h
  have e' (k : ℕ) : coeff ((1 - a • L : Hardy →L[ℂ] Hardy) h) k * a ^ k =
      f k - f (k+1) := by
    change ⟪b k, (h : L2) - a • (toeplitz (e (-1)) h : L2)⟫_ℂ * a ^ k = _
    rw [inner_sub_right, inner_smul_right, power_coord _ _ (by positivity)]
    simp [f, coeff, pow_succ]
    ring
  unfold atPoint
  simp_rw [e']
  rw [hf.tsum_sub ((summable_nat_add_iff 1).mpr hf), hf.tsum_eq_zero_add]
  simp [f]

private lemma factor (a : ℂ) (h : Hardy) :
    times a h = (1 - a • L : Hardy →L[ℂ] Hardy) (R h) := by
  change R h - a • h = R h - a • L (R h)
  rw [cancel]

theorem certificate :
    (∀ n : ℕ, Fredholm (toeplitz (e n)) ∧ index (toeplitz (e n)) = -(n:ℤ) ∧
      Fredholm (toeplitz (e (-n))) ∧ index (toeplitz (e (-n))) = (n:ℤ)) ∧
    (∀ a : ℂ, ‖a‖ < 1 → Function.Injective (times a) ∧
      ∀ h : Hardy, Summable (fun k => coeff h k * a ^ k) ∧
        (h ∈ (times a).range ↔ atPoint a h = 0)) ∧
    (∀ a : ℂ, 1 < ‖a‖ → Function.Bijective (times a)) := by
  refine ⟨fun n => ⟨(power_index n).1, (power_index n).2, (power_index (-n)).1,
    by simpa using (power_index (-(n:ℤ))).2⟩, ?_, ?_⟩
  · intro a ha
    have u : Function.Bijective (1 - a • L : Hardy →L[ℂ] Hardy) := invert ha _
    constructor
    · intro x y h
      rw [factor, factor] at h
      simpa only [cancel] using congrArg L (u.1 h)
    intro h
    refine ⟨conv ha h, ?_⟩
    obtain ⟨x,rfl⟩ := u.2 h
    rw [eval ha]
    have im : x ∈ R.range ↔ coeff x 0 = 0 := by
      have eq : R.range = (first 1).ker := (up 1).2
      rw [eq, LinearMap.mem_ker]
      constructor
      · intro g
        simpa [first_apply, coeff] using congrFun g 0
      · intro g
        ext i
        fin_cases i
        simpa [first_apply, coeff] using g
    rw [← im]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,u.1 ?_⟩
      exact (factor a y).symm.trans hy
    · rintro ⟨y,rfl⟩
      exact ⟨y,factor a y⟩
  · intro a ha
    have na : a ≠ 0 := norm_pos_iff.mp (by linarith)
    have inv : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ha
    have eq : ⇑(times a) = (fun x : Hardy => (-a) • x) ∘
        ⇑(1 - a⁻¹ • R : Hardy →L[ℂ] Hardy) := by
      funext x
      change R x - a • x = (-a) • (x - a⁻¹ • R x)
      simp only [neg_smul, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ na, one_smul]
      abel
    rw [eq]
    exact (LinearEquiv.smulOfNeZero ℂ Hardy (-a) (neg_ne_zero.mpr na)).bijective.comp
      (invert inv 1)

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Shift
