import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Hill

open Finset Filter
open scoped RealInnerProductSpace
noncomputable section

variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The probability in the statement, with the original statistics. -/
def P (w : X → ℝ) (T : X → E) (β : E) (x : X) : ℝ :=
  w x * Real.exp ⟪β, T x⟫ / ∑ y, w y * Real.exp ⟪β, T y⟫

/-- Centering makes the numerator for the observed outcome constant.
The image of this linear map also removes the irrelevant directions. -/
def U (T : X → E) (x₀ : X) : E →ₗ[ℝ] (X → ℝ) where
  toFun β x := ⟪β, T x - T x₀⟫
  map_add' a b := by ext x; exact inner_add_left _ _ _
  map_smul' c a := by ext x; exact real_inner_smul_left _ _ _

def Z (w y : X → ℝ) := ∑ x, w x * Real.exp (y x)

variable {w : X → ℝ} (hw : ∀ x, 0 < w x) (T : X → E) (x₀ : X)

include hw x₀ in
private lemma positive (y : X → ℝ) : 0 < Z w y :=
  Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) ⟨x₀, mem_univ _⟩

private lemma center (β : E) (x : X) :
    P w T β x = w x * Real.exp (U T x₀ β x) / Z w (U T x₀ β) := by
  have he (y : X) : w y * Real.exp (U T x₀ β y) =
      (w y * Real.exp ⟪β, T y⟫) / Real.exp ⟪β, T x₀⟫ := by
    change w y * Real.exp ⟪β, T y - T x₀⟫ = _
    rw [inner_sub_right, Real.exp_sub, mul_div_assoc]
  unfold P Z
  simp_rw [he]
  rw [← sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

include hw in
private lemma best_iff (β : E) :
    (∀ γ, P w T γ x₀ ≤ P w T β x₀) ↔
    ∀ γ, Z w (U T x₀ β) ≤ Z w (U T x₀ γ) := by
  have hx (γ : E) : P w T γ x₀ = w x₀ / Z w (U T x₀ γ) := by
    rw [center T x₀]
    simp [U]
  apply forall_congr'
  intro γ
  rw [hx, hx, div_le_div_iff_of_pos_left (hw _) (positive hw x₀ _) (positive hw x₀ _)]

private def slope (w y v : X → ℝ) := ∑ i, w i * Real.exp (y i) * v i

private lemma critical (w y v : X → ℝ) (h : ∀ t : ℝ, Z w y ≤ Z w (y + t • v)) :
    slope w y v = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => Z w (y + t • v)) 0 :=
    Eventually.of_forall fun t => by simpa using h t
  apply hmin.hasDerivAt_eq_zero
  unfold Z slope
  apply HasDerivAt.fun_sum
  intro i _
  simpa [mul_assoc] using
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (y i)).exp.const_mul (w i))

include hw in
private lemma supporting (y z : X → ℝ) :
    Z w y + slope w y (z - y) ≤ Z w z := by
  unfold Z slope
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z i - y i))
    (mul_pos (hw i) (Real.exp_pos (y i))).le
  rw [mul_assoc (w i) _ (Real.exp _), ← Real.exp_add, add_sub_cancel] at aux
  simp only [Pi.sub_apply]
  linarith

include hw in
private lemma mean_iff (β : E) :
    (∑ x, P w T β x • T x) = T x₀ ↔
      ∀ h, slope w (U T x₀ β) (U T x₀ h) = 0 := by
  have hp := positive hw x₀ (U T x₀ β)
  have total : ∑ i, P w T β i = 1 := by
    simp_rw [center T x₀]
    rw [← sum_div]
    exact div_self hp.ne'
  have test (h : E) : ⟪h, ∑ x, P w T β x • T x⟫ = ⟪h, T x₀⟫ ↔
      slope w (U T x₀ β) (U T x₀ h) = 0 := by
    have form : ⟪h, ∑ x, P w T β x • T x⟫ - ⟪h, T x₀⟫ =
        slope w (U T x₀ β) (U T x₀ h) / Z w (U T x₀ β) := by
      rw [inner_sum, ← one_mul ⟪h, T x₀⟫, ← total, sum_mul, ← sum_sub_distrib,
        slope, sum_div]
      apply sum_congr rfl
      intro i _
      rw [real_inner_smul_right, ← mul_sub, ← inner_sub_right, center T x₀, div_mul_eq_mul_div]
      rfl
    rw [← sub_eq_zero, form, div_eq_zero_iff, or_iff_left hp.ne']
  constructor
  · intro hm h
    exact (test h).mp (by rw [hm])
  · intro hs
    exact ext_inner_left ℝ fun h => (test h).mpr (hs h)

include hw in
theorem best (β : E) :
    (∀ γ, P w T γ x₀ ≤ P w T β x₀) ↔
      (∑ x, P w T β x • T x) = T x₀ := by
  rw [best_iff hw, mean_iff hw]
  constructor
  · intro hm h
    apply critical
    intro t
    simpa only [map_add, map_smul] using hm (β + t • h)
  · intro hs γ
    have ht := hs (γ - β)
    rw [map_sub] at ht
    simpa only [ht, add_zero] using supporting hw (U T x₀ β) (U T x₀ γ)

include hw in
/-- In a subspace of centered scores with no nonzero nonpositive vector,
the partition sum attains its minimum. The sum of the weighted positive
parts is a homogeneous lower bound, positive on the compact unit sphere. -/
private lemma minimum (V : Submodule ℝ (X → ℝ))
    (hV : ∀ y : V, y ≠ 0 → ∃ i, 0 < (y : X → ℝ) i) :
    ∃ y : V, ∀ z : V, Z w y ≤ Z w z := by
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let B (y : V) := ∑ i, w i * max ((y : X → ℝ) i) 0
  have hc : Continuous B := by
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_apply i).comp continuous_subtypeVal).max continuous_const)
  have hp (y : V) (hy : y ∈ Metric.sphere (0 : V) 1) : 0 < B y := by
    have hn : y ≠ 0 := by
      intro hz
      simp [hz] at hy
    obtain ⟨i, hi⟩ := hV y hn
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (le_max_right _ _))
      ⟨i, mem_univ _, mul_pos (hw i) (lt_max_of_lt_left hi)⟩
  obtain ⟨c, hcpos, hl⟩ :=
    (isCompact_sphere (0 : V) 1).exists_forall_le' hc.continuousOn hp
  have hcZ : Continuous (fun y : V => Z w y) := by
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (Real.continuous_exp.comp ((continuous_apply i).comp continuous_subtypeVal))
  apply hcZ.exists_forall_le' 0
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop (Z w (0 : X → ℝ) / c)),
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with y hy hny
  change 0 < ‖y‖ at hny
  have hunit : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
  change Z w (0 : X → ℝ) / c ≤ ‖y‖ at hy
  calc
    Z w ((0 : V) : X → ℝ) ≤ ‖y‖ * c := (div_le_iff₀ hcpos).mp hy
    _ ≤ ‖y‖ * B (‖y‖⁻¹ • y) := mul_le_mul_of_nonneg_left (hl _ hunit) hny.le
    _ = B y := by
      unfold B
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, mul_max_of_nonneg _ _ hny.le, mul_zero, mul_inv_cancel_left₀ hny.ne']
    _ ≤ Z w y := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      exact max_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        (Real.exp_pos _).le

include hw in
theorem top :
    (∃ β, ∀ γ, P w T γ x₀ ≤ P w T β x₀) ↔
      ¬ ∃ h : E, (∀ x, ⟪h, T x⟫ ≤ ⟪h, T x₀⟫) ∧ ∃ x, ⟪h, T x⟫ < ⟪h, T x₀⟫ := by
  constructor
  · rintro ⟨β, hβ⟩ ⟨h, hle, j, hj⟩
    have hz := (mean_iff hw T x₀ β).mp ((best hw T x₀ β).mp hβ) h
    have hneg : slope w (U T x₀ β) (U T x₀ h) < 0 := by
      apply Finset.sum_neg'
      · intro i _
        apply mul_nonpos_of_nonneg_of_nonpos (mul_pos (hw i) (Real.exp_pos _)).le
        change ⟪h, T i - T x₀⟫ ≤ 0
        rw [inner_sub_right]
        exact sub_nonpos.mpr (hle i)
      · refine ⟨j, mem_univ _, mul_neg_of_pos_of_neg (mul_pos (hw j) (Real.exp_pos _)) ?_⟩
        change ⟪h, T j - T x₀⟫ < 0
        rw [inner_sub_right]
        exact sub_neg.mpr hj
    exact hneg.ne hz
  · intro hn
    let V := LinearMap.range (U T x₀)
    have hV : ∀ y : V, y ≠ 0 → ∃ i, 0 < (y : X → ℝ) i := by
      rintro ⟨y, hy⟩ hne
      obtain ⟨h, rfl⟩ := hy
      by_contra! hle
      change ∀ i, ⟪h, T i - T x₀⟫ ≤ 0 at hle
      simp only [inner_sub_right, sub_nonpos] at hle
      apply hn
      refine ⟨h, hle, ?_⟩
      by_contra! hge
      apply hne
      apply Subtype.ext
      funext i
      change ⟪h, T i - T x₀⟫ = 0
      rw [inner_sub_right, (hle i).antisymm (hge i), sub_self]
    obtain ⟨⟨y, hy⟩, hmin⟩ := minimum hw V hV
    obtain ⟨β, rfl⟩ := hy
    refine ⟨β, (best_iff hw T x₀ β).mpr ?_⟩
    intro γ
    exact hmin ⟨U T x₀ γ, γ, rfl⟩

include hw in
theorem certificate :
    (∀ β, (∀ γ, P w T γ x₀ ≤ P w T β x₀) ↔ (∑ x, P w T β x • T x) = T x₀) ∧
    ((∃ β, ∀ γ, P w T γ x₀ ≤ P w T β x₀) ↔
      ¬ ∃ h : E, (∀ x, ⟪h, T x⟫ ≤ ⟪h, T x₀⟫) ∧ ∃ x, ⟪h, T x⟫ < ⟪h, T x₀⟫) :=
  ⟨best hw T x₀, top hw T x₀⟩

end
end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Hill
