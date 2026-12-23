-- Chain union adapted from Mathlib.Analysis.Convex.Cone.Extension.
-- Copyright (c) 2020 Yury Kudryashov. Apache License 2.0.
import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.HahnBanach
open Submodule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem enlarge (p : V → ℝ) (add : ∀ x y, p (x+y) ≤ p x + p y)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, p (t • x) = t * p x)
    (f : V →ₗ.[ℝ] ℝ) (hf : ∀ x : f.domain, f x ≤ p x)
    (v : V) (hv : v ∉ f.domain) :
    ∃ g > f, ∀ x : g.domain, g x ≤ p x := by
  let L (x : f.domain) := f x - p (x.val - v)
  let R (x : f.domain) := p (x.val + v) - f x
  have sep (x y : f.domain) : L x ≤ R y := by
    have a := add (x.val - v) (y.val + v)
    rw [show x.val - v + (y.val + v) = (x+y).val by rw [coe_add]; abel] at a
    have b := (hf _).trans a
    rw [f.map_add] at b
    unfold L R
    linarith
  obtain ⟨c,hl,hr⟩ := exists_between_of_forall_le (range_nonempty L) (range_nonempty R)
    (by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact sep x y)
  refine ⟨f.supSpanSingleton v c hv, lt_iff_le_not_ge.mpr ⟨f.left_le_sup _ _, ?_⟩, ?_⟩
  · intro h
    have hd := LinearPMap.domain_mono.monotone h
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, span_le, singleton_subset_iff] at hd
    exact hv hd.2
  rintro ⟨z,hz⟩
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_sup.mp hz
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hw
  rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply, smul_eq_mul]
  change f ⟨x,hx⟩ + t*c ≤ p (x + t • v)
  rcases lt_trichotomy t 0 with ht|ht|ht
  · let s := -t
    have hs : 0 < s := neg_pos.mpr ht
    have a : f (s⁻¹ • (⟨x,hx⟩ : f.domain)) - p (s⁻¹ • x - v) ≤ c :=
      hl (show L (s⁻¹ • ⟨x,hx⟩) ∈ range L from ⟨s⁻¹ • (⟨x,hx⟩ : f.domain),rfl⟩)
    rw [f.map_smul, smul_eq_mul] at a
    have b := mul_le_mul_of_nonneg_left a hs.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, ← hom s hs.le,
      smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      show s • v = -(t • v) from neg_smul t v, sub_neg_eq_add] at b
    unfold s at b
    linarith
  · subst t
    simpa using hf ⟨x,hx⟩
  · have a : c ≤ p (t⁻¹ • x + v) - f (t⁻¹ • (⟨x,hx⟩ : f.domain)) :=
      hr (show R (t⁻¹ • ⟨x,hx⟩) ∈ range R from ⟨t⁻¹ • (⟨x,hx⟩ : f.domain),rfl⟩)
    rw [f.map_smul, smul_eq_mul] at a
    have b := mul_le_mul_of_nonneg_left a ht.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, ← hom t ht.le,
      smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at b
    linarith

/-- ana.measure.hahn-banach.proof, steps 1–2. Zorn on dominated partial maps. -/
theorem extend (p : V → ℝ) (add : ∀ x y, p (x+y) ≤ p x + p y)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, p (t • x) = t * p x)
    (U : Submodule ℝ V) (f : U →ₗ[ℝ] ℝ) (hf : ∀ x : U, f x ≤ p x) :
    ∃ F : V →ₗ[ℝ] ℝ, (∀ x : U, F x = f x) ∧ ∀ x, F x ≤ p x := by
  let S := {g : V →ₗ.[ℝ] ℝ | ∀ x : g.domain, g x ≤ p x}
  have chain : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ b ∈ S, ∀ z ∈ c, z ≤ b := by
    intro c sub hc y hy
    have d := hc.directedOn
    refine ⟨LinearPMap.sSup c d, ?_, fun _ => LinearPMap.le_sSup d⟩
    rintro ⟨x,hx⟩
    have dir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.mpr (d.mono LinearPMap.domain_mono.monotone)
    obtain ⟨_,⟨g,hg,rfl⟩,h⟩ := (mem_sSup_of_directed
      ((show c.Nonempty from ⟨y,hy⟩).image _) dir).mp hx
    have le : g ≤ LinearPMap.sSup c d := LinearPMap.le_sSup d hg
    convert ← sub hg ⟨x,h⟩ using 1
    exact le.2 rfl
  obtain ⟨g,fg,hg,maximal⟩ := zorn_le_nonempty₀ S chain ⟨U,f⟩ hf
  have top : g.domain = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    by_contra hv
    obtain ⟨k,hk,h⟩ := enlarge p add hom g hg v hv
    exact hk.not_ge (maximal h hk.le)
  obtain ⟨D,G⟩ := g
  change D = ⊤ at top
  subst D
  exact ⟨G.comp (LinearMap.id.codRestrict ⊤ fun _ => trivial), fun x => (fg.2 rfl).symm,
    fun x => hg ⟨x,trivial⟩⟩

/-- ana.measure.hahn-banach.proof, step 3. Extend the functional on the line. -/
theorem norming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (hx : x ≠ 0) :
    ∃ F : E →ₗ[ℝ] ℝ, (∀ y, |F y| ≤ ‖y‖) ∧ F x = ‖x‖ := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ E x hx
  let f := ‖x‖ • e.symm.toLinearMap
  have bound (z : ℝ ∙ x) : f z ≤ ‖z.val‖ := by
    obtain ⟨t,rfl⟩ := e.surjective z
    change ‖x‖ * e.symm (e t) ≤ ‖t • x‖
    rw [e.symm_apply_apply, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)
  obtain ⟨F,eq,b⟩ := extend (‖·‖) norm_add_le
    (fun t ht y => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]) _ f bound
  refine ⟨F, fun y => abs_le.mpr ⟨?_, b y⟩, ?_⟩
  · have a := b (-y)
    rw [map_neg, norm_neg] at a
    exact neg_le.mp a
  · have a := eq (e 1)
    change F ((1 : ℝ) • x) = ‖x‖ * e.symm (e 1) at a
    simpa using a

end Arche.Lessons.MeasureTheory.HahnBanach
