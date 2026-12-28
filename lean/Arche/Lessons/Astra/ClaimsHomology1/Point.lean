import Arche.Lessons.Astra.ClaimsHomology1.Shared

namespace Arche.Lessons.Astra.ClaimsHomology1.Point

open Arche.Lessons.Singular
open Chains Pairs Arche.Lessons.Singular.Small
open Arche.Lessons.Astra.ClaimsHomology1.Shared

noncomputable section

abbrev X := Excision.Eu 3
abbrev Away (p : X) := ({p}ᶜ : Set X)
variable {R : Type} [CommRing R]

private def shift (p : X) : Away p ≃ₜ Away 0 where
  toFun x := ⟨x.val - p, sub_ne_zero.mpr x.property⟩
  invFun x := ⟨x.val + p, fun h => x.property (add_right_cancel
    ((show x.val + p = p from h).trans (zero_add p).symm))⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma liftCycle {k : ℕ} (p : X) {z : Chain R X (k+1)}
    (hz : z ∈ region R (Away p) (k+1)) (hc : bd R X k z = 0) :
    ∃ c : Chain R (Away p) (k+1), bd R (Away p) k c = 0 ∧
      psh R (Chains.val (Away p)) (k+1) c = z := by
  obtain ⟨c, _, e⟩ := val_onto (k+1) z hz
  change Chain R (Away p) (k+1) at c
  change psh R (Chains.val (Away p)) (k+1) c = z at e
  refine ⟨c, ?_, e⟩
  have inj : Function.Injective (psh R (Chains.val (Away p)) k) := val_inj _ _
  apply inj
  rw [← psh_bd, e, hc, map_zero]

theorem fill (p : X) {z : Chain R X 2} (hz : z ∈ region R {p}ᶜ 2)
    (hc : bd R X 1 z = 0) : Fills {p}ᶜ z := by
  obtain ⟨c, h, e⟩ := liftCycle p hz hc
  have hs : Subsingleton (HRed R (Excision.Sph 3) 2) :=
    (Excision.sphere 3).2 2 (by decide)
  have ho : Subsingleton (HRed R (Away 0) 2) :=
    (Homotopy.partB_red (R := R) (Excision.radial 3) 2).1.subsingleton
  have hp : Subsingleton (HRed R (Away p) 2) :=
    (Homotopy.partB_red (R := R) (shift p).toHomotopyEquiv 2).1.subsingleton
  have cycle : c ∈ Z (Pairs.all (Sing R (Away p))) (Pairs.none _) 2 :=
    ⟨trivial, mem_none.mpr h⟩
  have zero : cls cycle = 0 := Subsingleton.elim _ _
  obtain ⟨a, _, q, hq, ha⟩ := mem_B.mp ((cls_zero _).mp zero)
  rw [mem_none.mp hq, add_zero] at ha
  change Chain R (Away p) 3 at a
  change bd R (Away p) 2 a = c at ha
  refine ⟨psh R (Chains.val (Away p)) 3 a, val_into _ _ a trivial, ?_⟩
  rw [psh_bd, ha, e]

/-- Add a nonnegative amount to the radial coordinate. -/
private def outward (p : X) (r : ℝ) (hr : 0 ≤ r) (x : Away p) : Away p :=
  ⟨(1 + r / ‖x.val - p‖) • (x.val - p) + p, by
    have ne : x.val - p ≠ 0 := sub_ne_zero.mpr x.property
    have pos : 0 < 1 + r / ‖x.val - p‖ := by positivity
    intro eq
    exact smul_ne_zero pos.ne' ne (add_right_cancel
      ((show _ + p = p from eq).trans (zero_add p).symm))⟩

private lemma cont (p : X) {Y : Type} [TopologicalSpace Y] (r : Y → ℝ)
    (hr : ∀ y, 0 ≤ r y) (x : Y → Away p) (cr : Continuous r) (cx : Continuous x) :
    Continuous (fun y => outward p (r y) (hr y) (x y)) := by
  have nz (y : Y) : ‖(x y).val - p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (x y).property)
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.add
    (cr.div ((continuous_subtypeVal.comp cx).sub continuous_const).norm nz)).smul
      ((continuous_subtypeVal.comp cx).sub continuous_const) |>.add continuous_const

private def spread (p : X) (r : ℝ) (hr : 0 ≤ r) : C(Away p, Away p) :=
  ⟨outward p r hr, cont p (fun _ => r) (fun _ => hr) id continuous_const continuous_id⟩

private def motion (p : X) (r : ℝ) (hr : 0 ≤ r) :
    (spread p r hr).Homotopy (ContinuousMap.id (Away p)) where
  toFun u := outward p ((1 - u.1.val) * r) (mul_nonneg (sub_nonneg.mpr u.1.property.2) hr) u.2
  continuous_toFun := cont p _ _ Prod.snd (by fun_prop) continuous_snd
  map_zero_left x := by apply Subtype.ext; simp [outward, spread]
  map_one_left x := by apply Subtype.ext; simp [outward]

theorem move (p : X) {B : Set X} (hb : Bornology.IsBounded B)
    {z : Chain R X 3} (hz : z ∈ region R {p}ᶜ 3) (hc : bd R X 2 z = 0) :
    ∃ w ∈ region R Bᶜ 3, bd R X 2 w = 0 ∧ Fills {p}ᶜ (z-w) := by
  obtain ⟨r, hr, hB⟩ := hb.subset_ball_lt 0 p
  let f := spread p r hr.le
  let i := Chains.val (Away p)
  have escapes (x : Away p) : i (f x) ∈ Bᶜ := by
    intro h
    have d := Metric.mem_ball.mp (hB h)
    change dist ((1 + r / ‖x.val - p‖) • (x.val - p) + p) p < r at d
    have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show x.val ≠ p from x.property))
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ ne] at d
    linarith [norm_nonneg (x.val - p)]
  obtain ⟨c, h, e⟩ := liftCycle p hz hc
  change psh R i 3 c = z at e
  refine ⟨psh R i 3 (psh R f 3 c), ?_, ?_, ?_⟩
  · have eq : psh R i 3 (psh R f 3 c) = psh R (i.comp f) 3 c := push_comp i f _ _
    rw [eq]
    refine supported_into (T := Set.univ) (f := psh R (i.comp f) 3) (fun σ _ => ?_) c
      (by rw [Finsupp.supported_univ]; trivial)
    rw [psh_single]
    exact Finsupp.single_mem_supported R _ fun t => escapes (σ t)
  · rw [psh_bd, psh_bd, h, map_zero, map_zero]
  · have a := Homotopy.P_bd (motion p r hr.le) c
    have idc : psh R (ContinuousMap.id (Away p)) 3 c = c := push_id _ _
    rw [h, map_zero, add_zero, idc] at a
    refine ⟨psh R i 4 (Homotopy.P R (motion p r hr.le).toContinuousMap 3 c),
      val_into _ _ _ trivial, ?_⟩
    rw [psh_bd, a, map_sub, e]

end

end Arche.Lessons.Astra.ClaimsHomology1.Point
