import Arche.Lessons.Duality.KreinMilman
import Arche.Lessons.Duality.Shared

noncomputable section
open Set Filter Topology Metric
open scoped ENNReal
namespace Arche.Lessons.Duality.NoPredual

open KreinMilman Shared

universe u

/-- The unit sequence as an element of `c₀`. -/
def e (n : ℕ) : c0 := ⟨unitSeq ∞ n, by
  rw [mem_c0]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [unit_apply, ite_eq_right hm.ne']⟩

lemma e_apply (n m : ℕ) : (e n : ell ∞) m = if m = n then 1 else 0 := unit_apply _ _ _

/-- A sequence in `c₀` lies in the unit ball if all its terms do. -/
lemma mem_ball {x : c0} : x ∈ closedBall (0 : c0) 1 ↔ ∀ n, |(x : ell ∞) n| ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  exact ⟨fun h n => (lp.norm_apply_le_norm ENNReal.top_ne_zero (x : ell ∞) n).trans h,
    fun h => lp.norm_le_of_forall_le zero_le_one h⟩

/-- Step 1. Changing one small term in both directions stays in the ball. -/
lemma no_extreme (x : c0) : ¬ Extreme (closedBall (0 : c0) 1) x := by
  intro h
  have hx := mem_ball.mp h.1
  obtain ⟨n,hn⟩ := ((mem_c0.mp x.2).eventually (ball_mem_nhds 0 (show (0:ℝ) < 1/2 by norm_num))).exists
  have small : |(x : ell ∞) n| < 1/2 := by simpa [Real.dist_eq] using hn
  have stay (c : ℝ) (hc : |c| = 1/2) : x + c • e n ∈ closedBall (0 : c0) 1 := by
    apply mem_ball.mpr
    intro m
    change |(x : ell ∞) m + c * (e n : ell ∞) m| ≤ 1
    rw [e_apply]
    split_ifs with he
    · subst he
      rw [mul_one]
      exact (abs_add_le _ _).trans (by linarith)
    · simpa using hx m
  have q := (h.2 _ (stay (1/2) (by norm_num)) _ (stay (-(1/2)) (by norm_num)) (by module)).1
  have z : (1/2:ℝ) • e n = 0 := add_eq_left.mp q
  have := congrArg (fun y : c0 => (y : ell ∞) n) z
  change (1/2:ℝ) * (e n : ell ∞) n = 0 at this
  rw [e_apply, ite_eq_left rfl] at this
  norm_num at this

/-- Step 2. The unit ball of a dual space has an extreme point. -/
lemma dual_extreme (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∃ f, Extreme (closedBall (0 : X →L[ℝ] ℝ) 1) f := by
  let B : Set (WeakDual ℝ X) := {f | ‖WeakDual.toStrongDual f‖ ≤ 1}
  have conv : Convex ℝ B := by
    intro f hf g hg a b ha hb s
    have := convex_closedBall (0 : X →L[ℝ] ℝ) 1 (mem_closedBall_zero_iff.mpr hf)
      (mem_closedBall_zero_iff.mpr hg) ha hb s
    exact mem_closedBall_zero_iff.mp this
  have ne : B.Nonempty := ⟨0, by
    change ‖(0 : X →L[ℝ] ℝ)‖ ≤ 1
    simp⟩
  obtain ⟨_,f,hf⟩ := krein_milman_a weakStar_seminorms weakStar_separating ne Alaoglu.compact conv
  -- extreme points are defined by the vector space structure alone
  exact ⟨WeakDual.toStrongDual f, mem_closedBall_zero_iff.mpr hf.1, fun g hg h hh q =>
    hf.2 (StrongDual.toWeakDual g) (mem_closedBall_zero_iff.mp hg)
      (StrongDual.toWeakDual h) (mem_closedBall_zero_iff.mp hh) q⟩

/-- x.ana.duality.no-predual.solution. The unit ball of `c₀` has no extreme points, so `c₀` is
not isometrically isomorphic to a dual space. -/
theorem no_predual :
    {x | Extreme (closedBall (0 : c0) 1) x} = ∅ ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ¬ Nonempty ((X →L[ℝ] ℝ) ≃ₗᵢ[ℝ] c0) := by
  refine ⟨eq_empty_of_forall_notMem no_extreme, ?_⟩
  rintro X _ _ ⟨Φ⟩
  obtain ⟨f,hf⟩ := dual_extreme X
  have ball (x : c0) (hx : x ∈ closedBall (0 : c0) 1) :
      Φ.symm x ∈ closedBall (0 : X →L[ℝ] ℝ) 1 := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [Φ.symm.norm_map]
  apply no_extreme (Φ f)
  refine ⟨?_, fun x hx y hy q => ?_⟩
  · rw [mem_closedBall_zero_iff, Φ.norm_map]
    exact mem_closedBall_zero_iff.mp hf.1
  · have q' : f = (1/2:ℝ) • (Φ.symm x + Φ.symm y) := by
      rw [← map_add, ← map_smul, ← q, Φ.symm_apply_apply]
    obtain ⟨a,b⟩ := hf.2 _ (ball x hx) _ (ball y hy) q'
    exact ⟨by rw [← a, Φ.apply_symm_apply], by rw [← b, Φ.apply_symm_apply]⟩

end Arche.Lessons.Duality.NoPredual
