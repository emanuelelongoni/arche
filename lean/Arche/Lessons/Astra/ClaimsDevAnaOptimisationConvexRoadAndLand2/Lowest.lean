import Mathlib

open Set Filter Topology Metric
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Lowest

abbrev Plane := ℝ × ℝ
def StrictMin {E : Type} [TopologicalSpace E] (f : E → ℝ) (a : E) :=
  ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x

lemma line (f : ℝ → ℝ) (a : ℝ) (c : ContDiff ℝ 1 f) (m : StrictMin f a)
    (only : ∀ x, deriv f x = 0 → x = a) : ∀ x, f a ≤ f x := by
  intro b
  by_contra! hb
  have ne : a ≠ b := fun e => hb.ne (congrArg f e.symm)
  have cl : a ∈ closure (uIoo a b) := by rw [closure_uIoo ne]; exact left_mem_uIcc
  obtain ⟨y,hy,yi⟩ := mem_closure_iff_nhds.mp cl {x | x ≠ a → f a < f x} m
  have hh : f a < f y := hy (fun e => left_notMem_uIoo (e ▸ yi))
  obtain ⟨z,hz,top⟩ := isCompact_uIcc.exists_isMaxOn ⟨a,left_mem_uIcc⟩ c.continuous.continuousOn
  have high := hh.trans_le (top (a := y) (uIoo_subset_uIcc_self yi))
  have za : z ≠ a := fun e => high.ne (congrArg f e.symm)
  have zb : z ≠ b := fun e => (hb.trans high).ne (congrArg f e.symm)
  have zi : z ∈ uIoo a b := by
    rcases le_total a b with l|l
    · rw [uIcc_of_le l] at hz
      exact mem_uIoo_of_lt (hz.1.lt_of_ne za.symm) (hz.2.lt_of_ne zb)
    · rw [uIcc_of_ge l] at hz
      exact mem_uIoo_of_gt (hz.1.lt_of_ne zb.symm) (hz.2.lt_of_ne za)
  exact za (only z (top.isLocalMax (Icc_mem_nhds zi.1 zi.2)).deriv_eq_zero)

def land (p : Plane) := p.1^2 + p.2^2 * (1-p.1)^3

lemma counter :
    ContDiff ℝ 1 land ∧ StrictMin land 0 ∧
    (∀ p, fderiv ℝ land p = 0 ↔ p = 0) ∧ land (2,3) < land 0 := by
  have c : ContDiff ℝ 1 land := by unfold land; fun_prop
  have m : StrictMin land 0 := by
    unfold StrictMin
    filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show ((0:Plane).1) < 1 by norm_num))] with p hp h0
    have h : 0 < 1 - p.1 := sub_pos.mpr hp
    simp only [land,Prod.fst_zero,Prod.snd_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,zero_add]
    by_cases x : p.1 = 0
    · have y : p.2 ≠ 0 := fun e => h0 (Prod.ext x e)
      positivity
    · positivity
  refine ⟨c,m,fun p => ⟨?_,?_⟩,by norm_num [land]⟩
  · intro d
    let X := ContinuousLinearMap.fst ℝ ℝ ℝ
    let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
    have df := (((X.hasFDerivAt (x := p)).pow 2).add
      ((Y.hasFDerivAt.pow 2).mul ((X.hasFDerivAt.const_sub 1).pow 3))).fderiv
    change fderiv ℝ land p = _ at df
    rw [d] at df
    have a := DFunLike.congr_fun df (1,0)
    have b := DFunLike.congr_fun df (0,1)
    simp [X,Y,two_smul] at a b
    have y : p.2 = 0 := by
      by_contra hy
      have x : 1 - p.1 = 0 := by
        by_contra hx
        simp [hx,hy] at b
      rw [show p.1 = 1 by linarith] at a
      norm_num at a
    rw [y] at a
    exact Prod.ext (by norm_num at a ⊢; linarith) y
  · rintro rfl
    have min : IsLocalMin land 0 := by
      filter_upwards [m] with p hp
      by_cases e : p = 0
      · exact le_of_eq (congrArg land e.symm)
      · exact (hp e).le
    exact min.fderiv_eq_zero

lemma convex (f : Plane → ℝ) (a : Plane) (m : StrictMin f a)
    (h : ConvexOn ℝ univ f) : ∀ x, f a ≤ f x := by
  refine IsMinOn.of_isLocalMin_of_convex_univ ?_ h
  filter_upwards [m] with p hp
  rcases eq_or_ne p a with rfl|e
  · exact le_rfl
  · exact (hp e).le

lemma coercive (f : Plane → ℝ) (a : Plane) (c : ContDiff ℝ 1 f)
    (only : ∀ x, fderiv ℝ f x = 0 → x = a)
    (far : ∀ t : ℝ, ∃ r : ℝ, ∀ x, r < ‖x‖ → t < f x) : ∀ x, f a ≤ f x := by
  obtain ⟨r,out⟩ := far (f a)
  have ha : a ∈ closedBall (0:Plane) r := by
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => (lt_irrefl _ (out a h))
  obtain ⟨p,_,min⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨a,ha⟩ c.continuous.continuousOn
  have all (x) : f p ≤ f x := by
    by_cases hx : x ∈ closedBall (0:Plane) r
    · exact min hx
    · simp [mem_closedBall] at hx
      exact (min ha).trans (out x hx).le
  have localmin : IsLocalMin f p := Eventually.of_forall all
  rwa [only p localmin.fderiv_eq_zero] at all

theorem certificate : (type_of% line) ∧ (type_of% counter) ∧ (type_of% convex) ∧
    (type_of% coercive) := ⟨line,counter,convex,coercive⟩

end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Lowest
