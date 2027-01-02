import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Threshold

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.System
noncomputable section

open Set Filter Topology Real
open Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Boundary Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Threshold

def Run (c g a d : ℝ) (x y : ℝ → ℝ) (I : Set ℝ) : Prop :=
  x 0 = a ∧ y 0 = d ∧ ∀ t ∈ I,
    HasDerivWithinAt x (-x t + c * y t + x t ^ 2) I t ∧
    HasDerivWithinAt y (-g * y t) I t

/-- All solutions, even if supplied only for a finite time, agree with
the given motion throughout their interval. -/
def Unique (c g a d : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ (T : ℝ), 0 ≤ T → ∀ X Y, Run c g a d X Y (Icc 0 T) →
    EqOn X x (Icc 0 T) ∧ EqOn Y y (Icc 0 T)

def Settles (c g a d l : ℝ) : Prop :=
  ∃ x y, Run c g a d x y (Ici 0) ∧ Unique c g a d x y ∧
    Tendsto (fun t => (x t,y t)) atTop (𝓝 (l,0))

def BlowsUp (c g a d : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ (∃ x y, Run c g a d x y (Ico 0 T) ∧ Unique c g a d x y ∧
    Tendsto x (𝓝[<] T) atTop) ∧ ¬ ∃ X Y, Run c g a d X Y (Icc 0 T)

def height (g d t : ℝ) := d * exp (-g * t)
def forcing (c g d t : ℝ) := c * height g d t

lemma dh (g d t : ℝ) : HasDerivAt (height g d) (-g * height g d t) t := by
  apply ((((hasDerivAt_id' t).const_mul (-g)).exp).const_mul d).congr_deriv
  unfold height
  ring

lemma decay {g : ℝ} (hg : 0 < g) (d : ℝ) : Tendsto (height g d) atTop (𝓝 0) := by
  change Tendsto (fun t => d * exp (-g*t)) atTop (𝓝 0)
  simpa [Function.comp_def,neg_mul] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg)).const_mul d

variable {c g a d T : ℝ} {x y : ℝ → ℝ}

lemma height_unique (r : Run c g a d x y (Icc 0 T)) :
    EqOn y (height g d) (Icc 0 T) := by
  let f := fun t => y t * exp (g*t)
  have df : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t := by
    intro t ht
    apply ((r.2.2 t ht).2.mul ((hasDerivAt_id' t).const_mul g).exp.hasDerivWithinAt).congr_deriv
    ring
  have eq := eq_of_has_deriv_right_eq (f := f) (g := fun _ => d) (f' := fun _ => 0)
    (a := 0) (b := T) (fun t ht => (df t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => (hasDerivAt_const t d).hasDerivWithinAt)
    (fun t ht => (df t ht).continuousWithinAt) continuousOn_const (by simp [f,r.2.1])
  intro t ht
  rw [height,neg_mul,exp_neg,← div_eq_mul_inv,eq_div_iff (exp_pos _).ne']
  exact eq t ht

lemma scalar_part (r : Run c g a d x y (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (rhs (forcing c g d) t (x t)) (Icc 0 T) t := by
  intro t ht
  apply (r.2.2 t ht).1.congr_deriv
  rw [height_unique r ht]
  unfold rhs forcing
  ring

variable {u : ℝ → ℝ → ℝ} (h : Shared.Flow (forcing c g d) u)

include h in
lemma unique (a : ℝ) : Unique c g a d (path u a) (height g d) := by
  intro T ht X Y r
  refine ⟨?_,height_unique r⟩
  intro t mem
  have e := h.unique X T ht (scalar_part r) t mem
  rw [r.1] at e
  rw [path,← e,tan_arctan]

include h in
lemma solve (a : ℝ) (I : Set ℝ) (sub : I ⊆ Ici 0)
    (ok : ∀ t ∈ I, u a t < π/2) : Run c g a d (path u a) (height g d) I := by
  refine ⟨path_zero h a,by simp [height],fun t ht =>
    ⟨?_,(dh g d t).hasDerivWithinAt⟩⟩
  apply ((deriv_path h a t (sub ht) (ok t ht)).mono sub).congr_deriv
  unfold rhs forcing
  ring

include h in
lemma finite (bad : a ∉ Good u) : BlowsUp c g a d := by
  obtain ⟨t,pt,atEnd,before,lim⟩ := escapes h a bad
  refine ⟨t,pt,⟨_,_,solve h a _ Ico_subset_Ici_self before,unique h a,lim⟩,?_⟩
  rintro ⟨X,Y,r⟩
  have e := h.unique X t pt.le (scalar_part r) t (right_mem_Icc.mpr pt.le)
  rw [r.1,atEnd] at e
  exact (arctan_lt_pi_div_two _).ne e

include h in
lemma global (hg : 0 < g) (ha : a ∈ Good u) {l : ℝ}
    (lim : Tendsto (path u a) atTop (𝓝 l)) : Settles c g a d l :=
  ⟨_,_,solve h a _ (Subset.refl _) (inside h a ha),unique h a,
    lim.prodMk_nhds (decay hg d)⟩

def Classifies (c g d : ℝ) (p : WithBot ℝ) : Prop :=
  ∀ a : ℝ, ((a : WithBot ℝ) < p → Settles c g a d 0) ∧
    ((a : WithBot ℝ) = p → Settles c g a d 1) ∧
    (p < (a : WithBot ℝ) → BlowsUp c g a d)

lemma for_height (c g d : ℝ) (hg : 0 < g) :
    ∃ p : WithBot ℝ, Classifies c g d p ∧ (d = 0 → p = ↑(1:ℝ)) ∧
      (c = 2 → g = 1/16 → d = 1 → p = ⊥) := by
  have cb : Continuous (forcing c g d) := by unfold forcing height; fun_prop
  have lim : Tendsto (forcing c g d) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (decay hg d).const_mul c
  obtain ⟨v,hv⟩ := Flow.exists_flow _ cb
  obtain ⟨p,hp⟩ := threshold hv cb lim
  refine ⟨p,fun a => ⟨fun lt => global hv hg ((hp.1 a).mpr lt.le) (hp.2.1 a lt),
    fun eq => global hv hg ((hp.1 a).mpr eq.le) (hp.2.2 a eq),
    fun gt => finite hv (fun ha => gt.not_ge ((hp.1 a).mp ha))⟩,?_,?_⟩
  · rintro rfl
    exact at_zero hv (by simp [forcing,height]) p hp
  · rintro rfl rfl rfl
    cases p with
    | bot => rfl
    | coe a =>
      have good := (hp.1 a).mpr le_rfl
      have sc := scalar hv a good
      exfalso
      apply Escape.example_escape (path v a)
      intro t ht
      simpa only [rhs,forcing,height,one_mul] using (sc t ht.1).mono
        (Icc_subset_Ici_self : Icc (0:ℝ) π ⊆ Ici 0)

/-- The order on WithBot treats every finite starting abscissa as larger
than minus infinity. Both implications for the empty ray are made explicit. -/
theorem certificate (c g : ℝ) (_hc : 0 ≤ c) (hg : 0 < g) :
    ∃ p : ℝ → WithBot ℝ, p 0 = ↑(1:ℝ) ∧
      (∀ d l : ℝ, p d = ↑l → ∀ a : ℝ,
        (a < l → Settles c g a d 0) ∧
        (a = l → Settles c g a d 1) ∧
        (l < a → BlowsUp c g a d)) ∧
      (∀ d, p d = ⊥ → ∀ a, BlowsUp c g a d) ∧
      (c = 2 → g = 1/16 → p 1 = ⊥) := by
  choose p classify zero exampleCase using fun d => for_height c g d hg
  refine ⟨p,zero 0 rfl,?_,?_,fun hc he => exampleCase 1 hc he rfl⟩
  · intro d l eq a
    have H := classify d a
    rw [eq] at H
    simpa using H
  · intro d eq a
    exact (classify d a).2.2 (by simp [eq])

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.System
