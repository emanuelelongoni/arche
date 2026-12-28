import Mathlib

namespace Arche.Lessons.Astra.ClaimsNearest1.Powers
open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section

abbrev μ := volume.restrict (Icc (0:ℝ) 1)
abbrev H := Lp ℝ 2 μ

lemma mem (n : ℕ) : MemLp (fun t : ℝ => t^n) 2 μ := by
  apply MonotoneOn.memLp_isCompact isCompact_Icc
  exact fun _ hx _ _ h => pow_le_pow_left₀ hx.1 h n

def x (n : ℕ) : H := (mem n).toLp _

lemma gram (m n : ℕ) : ⟪x m, x n⟫ = 1 / ((m:ℝ)+n+1) := by
  rw [L2.inner_def]
  calc
    _ = ∫ t in Icc (0:ℝ) 1, t^(m+n) := by
      apply integral_congr_ae
      filter_upwards [(mem m).coeFn_toLp, (mem n).coeFn_toLp] with t hm hn
      simp only [x, hm, hn, Real.inner_apply, pow_add, mul_comm]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp

def factor (m i : ℕ) : ℝ := ((m:ℝ)-i)/(m+i+1 : ℝ)
def prod (s : Finset ℕ) (m : ℕ) := ∏ i ∈ s, factor m i
def space (s : Finset ℕ) := Submodule.span ℝ (x '' (s : Set ℕ))

lemma nonzero {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) : prod s i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => div_ne_zero (sub_ne_zero.mpr ?_) (by positivity)
  exact_mod_cast (show i ≠ j from fun e => hi (e.symm ▸ hj))

lemma update (m n i : ℕ) (a b d : ℝ) (hd : d ≠ 0) :
    a*b/((m:ℝ)+n+1) - (a*(2*i+1:ℝ)/(d*(m+i+1:ℝ))) * (d*b/(i+n+1:ℝ)) =
      (factor m i * a)*(factor n i * b)/(m+n+1:ℝ) := by
  unfold factor
  field_simp
  ring

/-- Subtract the new direction after removing its components in the old span. -/
lemma residual (s : Finset ℕ) (m : ℕ) :
    ∃ r : H, x m - r ∈ space s ∧ ∀ n : ℕ, ⟪r, x n⟫ = prod s m * prod s n / (m+n+1:ℝ) := by
  induction s using Finset.induction_on generalizing m with
  | empty => exact ⟨x m, by simp, fun n => by simp [gram, prod]⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,er⟩ := ih m
    obtain ⟨q,hq,eq⟩ := ih i
    have hsub : space s ≤ space (insert i s) :=
      Submodule.span_mono (Set.image_mono (by simp))
    have hq' : q ∈ space (insert i s) := by
      have hxi : x i ∈ space (insert i s) := Submodule.subset_span ⟨i,by simp,rfl⟩
      simpa using (space (insert i s)).sub_mem hxi (hsub hq)
    let c := prod s m * (2*i+1:ℝ) / (prod s i * (m+i+1:ℝ))
    refine ⟨r - c • q, ?_, fun n => ?_⟩
    · rw [sub_sub_eq_add_sub, add_sub_right_comm]
      exact (space _).add_mem (hsub hr) ((space _).smul_mem c hq')
    · have hp (j : ℕ) : prod (insert i s) j = factor j i * prod s j :=
        Finset.prod_insert hi
      rw [inner_sub_left, real_inner_smul_left, er, eq, hp, hp]
      exact update m n i _ _ _ (nonzero hi)
