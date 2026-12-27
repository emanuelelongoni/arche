import Arche.Lessons.Astra.AnaOptimisationSecondOrder2.Line
open Filter Topology
namespace Arche.Lessons.Astra.AnaOptimisationSecondOrder2.Landscape
open Set
abbrev Plane := ℝ × ℝ
def land (p : Plane) := p.1^2 + p.2^2 * (1-p.1)^3

lemma partials (p : Plane) :
    fderiv ℝ land p (1,0) = 2*p.1 - 3*p.2^2*(1-p.1)^2 ∧
    fderiv ℝ land p (0,1) = 2*p.2*(1-p.1)^3 := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have df := (((X.hasFDerivAt (x := p)).pow 2).add
    ((Y.hasFDerivAt.pow 2).mul ((X.hasFDerivAt.const_sub 1).pow 3))).fderiv
  change fderiv ℝ land p = _ at df
  rw [df]
  constructor <;> simp [X,Y,two_smul] <;> ring

lemma positive (p : Plane) (hp : p.1 < 1) (h0 : p ≠ 0) : 0 < land p := by
  have h : 0 < 1 - p.1 := sub_pos.mpr hp
  unfold land
  by_cases x : p.1 = 0
  · have y : p.2 ≠ 0 := fun e => h0 (Prod.ext x e)
    positivity
  · positivity

lemma minimum : ∀ᶠ p in 𝓝 (0:Plane), p ≠ 0 → land 0 < land p := by
  filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
    (gt_mem_nhds (show ((0:Plane).1) < 1 by norm_num))] with p hp h0
  rw [show land 0 = 0 by norm_num [land]]
  exact positive p hp h0

lemma unique (p : Plane) : fderiv ℝ land p = 0 ↔ p = 0 := by
  constructor
  · intro d
    obtain ⟨a,b⟩ := partials p
    rw [d] at a b
    change (0:ℝ) = _ at a b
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
    have h : IsLocalMin land 0 := by
      filter_upwards [minimum] with x hx
      by_cases e : x = 0
      · exact le_of_eq (congrArg land e.symm)
      · exact (hx e).le
    exact h.fderiv_eq_zero

lemma escape (x : ℝ) (hx : 1 < x) : Tendsto (fun y : ℝ => land (x,y)) atTop atBot := by
  have q := (tendsto_pow_atTop (show 2 ≠ 0 by decide) (α := ℝ)).atTop_mul_const_of_neg
    (show (1-x)^3 < 0 by nlinarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)) (sub_pos.mpr hx)])
  exact tendsto_atBot_add_const_left _ _ q

lemma convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (a : E)
    (m : IsLocalMin f a) (h : ConvexOn ℝ univ f) : ∀ x, f a ≤ f x :=
  IsMinOn.of_isLocalMin_of_convex_univ m h

theorem certificate : ContDiff ℝ 1 land ∧ (type_of% partials) ∧ (type_of% unique) ∧
    land 0 = 0 ∧ (type_of% positive) ∧ (type_of% minimum) ∧ land (5,1) = -39 ∧
    ¬ (∀ p, land 0 ≤ land p) ∧ (type_of% escape) ∧ (type_of% @convex) ∧ (type_of% @Line.line) := by
  refine ⟨by unfold land; fun_prop,partials,unique,by norm_num [land],positive,minimum,
    by norm_num [land],?_,escape,@convex,@Line.line⟩
  intro h
  have bad := h (5,1)
  norm_num [land] at bad
end Arche.Lessons.Astra.AnaOptimisationSecondOrder2.Landscape
