import Mathlib
import Arche.Developments.SameSpace.Claim2
import Arche.Developments.SameSpace.Claim4

set_option autoImplicit false

namespace Arche.Developments.SameSpace.Claim5

/-!
Certificate for the claim `m5` of `dev.top.nearness.homeomorphism-tests.the-same-space`, stated in
the three problems.

`MovingPoints.bend p q x` is `(q / p) x` for `x ≤ p` and `1 - ((1 - q) / (1 - p)) (1 - x)` for
greater `x`.
-/

open Set Function MulAction Topology Filter
open Arche.Developments.OpenSetsOnly.Claim1 (IsMetric IsOpenFor ConvergesFor)
open Arche.Lessons.First.W4Topology
open Claim1 (circle turn)
open Claim2 (CauchyFor CompleteFor)
open Claim3 (Gate IsWalk)

/-! ### One orbit and two orbits -/

section bend
variable {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)

include hp in
/-- At `x = p` both formulas give `q`. -/
theorem bend_ge {x : ℝ} (hx : p ≤ x) :
    MovingPoints.bend p q x = 1 - (1 - q) / (1 - p) * (1 - x) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [MovingPoints.bend_self hp, div_mul_cancel₀ _ (sub_pos.2 hp.2).ne']
    ring
  · rw [MovingPoints.bend, ite_eq_right h.not_ge]

theorem bend_le {x : ℝ} (hx : x ≤ p) : MovingPoints.bend p q x = q / p * x := by
  rw [MovingPoints.bend, ite_eq_left hx]

include hp hq in
/-- The formulas lead from `[0, 1)` to `[0, 1)`. -/
theorem bend_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : MovingPoints.bend p q x ∈ Ico (0 : ℝ) 1 := by
  refine ⟨(MovingPoints.bend_mem hp hq (Ico_subset_Icc_self hx)).1, ?_⟩
  rcases le_total x p with h | h
  · exact (MovingPoints.bend_left hp hq hx.1 h).2.trans_lt hq.2
  · rw [bend_ge hp h]
    have := mul_pos (div_pos (sub_pos.2 hq.2) (sub_pos.2 hp.2)) (sub_pos.2 hx.2)
    linarith

/-- The homeomorphism of `[0, 1)` with these formulas. -/
noncomputable def bendHalf : Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1 where
  toFun x := ⟨MovingPoints.bend p q x, bend_mem hp hq x.2⟩
  invFun x := ⟨MovingPoints.bend q p x, bend_mem hq hp x.2⟩
  left_inv x := Subtype.ext (MovingPoints.bend_bend hp hq (Ico_subset_Icc_self x.2))
  right_inv x := Subtype.ext (MovingPoints.bend_bend hq hp (Ico_subset_Icc_self x.2))
  continuous_toFun :=
    ((MovingPoints.continuous_bend hp).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((MovingPoints.continuous_bend hq).comp continuous_subtypeVal).subtype_mk _

end bend

/-- In `[0, 1)` the point `0` is the only one that is no gate, so it stays where it is. -/
theorem fixes_zero (e : Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) (x : Ico (0 : ℝ) 1) :
    (e x : ℝ) = 0 ↔ (x : ℝ) = 0 := by
  rw [← Claim3.gate_halfopen, ← Claim3.gate_halfopen, Claim3.gate_homeo]

theorem orbit_zero {p : Ico (0 : ℝ) 1} (hp : (p : ℝ) = 0) :
    orbit (Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) p = {x : Ico (0 : ℝ) 1 | (x : ℝ) = 0} := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact (fixes_zero e p).2 hp
  · intro hx
    exact (Subtype.ext (hp.trans hx.symm) : p = x) ▸ mem_orbit_self p

theorem orbit_pos {p : Ico (0 : ℝ) 1} (hp : 0 < (p : ℝ)) :
    orbit (Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) p = {x : Ico (0 : ℝ) 1 | 0 < (x : ℝ)} := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact lt_of_le_of_ne (e p).2.1 fun h => hp.ne' ((fixes_zero e p).1 h.symm)
  · intro hx
    exact ⟨bendHalf ⟨hp, p.2.2⟩ ⟨hx, x.2.2⟩, Subtype.ext (MovingPoints.bend_self ⟨hp, p.2.2⟩)⟩

/-! ### Two points at once -/

/-- The points `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(0, -1)` of the circle. -/
def east : circle := ⟨(1, 0), by simp [circle]⟩
@[inherit_doc east] def north : circle := ⟨(0, 1), by simp [circle]⟩
@[inherit_doc east] def west : circle := ⟨(-1, 0), by simp [circle]⟩
@[inherit_doc east] def south : circle := ⟨(0, -1), by simp [circle]⟩

theorem north_south {w : Icc (0 : ℝ) 1 → circle} (hw : IsWalk w north south) :
    ∃ t, w t = east ∨ w t = west := by
  obtain ⟨t, ht⟩ := Claim3.walk_value (f := fun z : circle => -z.1.2) (by fun_prop) (c := 0)
    (by simp [north]) (by simp [south]) hw
  have h2 : (w t).1.2 = 0 := neg_eq_zero.1 ht
  have h : (w t).1.1 ^ 2 + (w t).1.2 ^ 2 = 1 := (w t).2
  rw [h2] at h
  have h1 : (w t).1.1 = 1 ∨ (w t).1.1 = -1 := sq_eq_one_iff.1 (by linarith)
  exact ⟨t, h1.imp (fun h => Subtype.ext (Prod.ext h h2)) fun h => Subtype.ext (Prod.ext h h2)⟩

theorem circle_plane : IsEmpty (circle ≃ₜ ℝ × ℝ) := by
  refine ⟨fun e => ?_⟩
  have ne : ∀ {a b : circle}, a.1 ≠ b.1 → e a ≠ e b := fun h h' =>
    h (congrArg Subtype.val (e.injective h'))
  obtain ⟨w, hw, hn⟩ := Claim3.walk_avoiding (q := e north) (r := e south) (p := e east)
    (p' := e west) (ne (by simp [north, south]; norm_num)) (ne (by simp [north, east]))
    (ne (by simp [south, east])) (ne (by simp [north, west])) (ne (by simp [south, west]))
  have hw' := Claim3.walk_map e.symm.continuous hw
  rw [e.symm_apply_apply, e.symm_apply_apply] at hw'
  obtain ⟨t, ht⟩ := north_south hw'
  rcases ht with h | h
  · exact (hn t).1 (by rw [← h, comp_apply, e.apply_symm_apply])
  · exact (hn t).2 (by rw [← h, comp_apply, e.apply_symm_apply])

theorem circle_no_injection (f : circle → ℝ) (hf : Continuous f) : ¬ Injective f :=
  Claim4.no_injection Claim3.not_gate_circle (a := east) (b := north) (c := west)
    (fun h => by simpa [east, north] using congrArg Subtype.val h)
    (fun h => by
      have := congrArg (fun z : circle => z.1.1) h
      norm_num [east, west] at this)
    (fun h => by simpa [west, north] using congrArg Subtype.val h) f hf

/-! ### Making an interval complete -/

/-- `g = k / (1 - |k|)` with `k = 2x - 1`, on `(0, 1)`. -/
noncomputable def g (x : Ioo (0 : ℝ) 1) : ℝ := (2 * (x : ℝ) - 1) / (1 - |2 * (x : ℝ) - 1|)

/-- `x ↦ 2x - 1` as a homeomorphism from `(0, 1)` to `(-1, 1)`. -/
noncomputable def k : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
  Squeeze.ofFormulas (fun x => 2 * x - 1) (fun y => (y + 1) / 2) (by fun_prop) (by fun_prop)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) (fun x _ => by ring)
    (fun y _ => by ring)

/-- `g` as a homeomorphism from `(0, 1)` to the line. -/
noncomputable def gHomeo : Ioo (0 : ℝ) 1 ≃ₜ ℝ := k.trans Squeeze.hHomeo.symm

theorem gHomeo_eq : ⇑gHomeo = g := rfl

/-- `m5`. -/
theorem certificate :
    -- (1) the two formulas on `[0, 1]` and on `[0, 1)`
    ((∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
        ∃ (e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) (e' : Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1),
          (∀ x : Icc (0 : ℝ) 1, (x : ℝ) ≤ p → (e x : ℝ) = q / p * x) ∧
          (∀ x : Icc (0 : ℝ) 1, p ≤ (x : ℝ) → (e x : ℝ) = 1 - (1 - q) / (1 - p) * (1 - x)) ∧
          (∀ (x : ℝ) (h : x ∈ Ico (0 : ℝ) 1), (e' ⟨x, h⟩ : ℝ) = e ⟨x, Ico_subset_Icc_self h⟩) ∧
          -- the inverse has the same formulas with `p` and `q` exchanged
          (∀ y : Icc (0 : ℝ) 1, (y : ℝ) ≤ q → (e.symm y : ℝ) = p / q * y) ∧
          (∀ y : Icc (0 : ℝ) 1, q ≤ (y : ℝ) → (e.symm y : ℝ) = 1 - (1 - p) / (1 - q) * (1 - y)) ∧
          (∀ x : Icc (0 : ℝ) 1, (x : ℝ) = p → (e x : ℝ) = q) ∧
          (∀ x : Ico (0 : ℝ) 1, (x : ℝ) = p → (e' x : ℝ) = q)) ∧
      -- no homeomorphism of `[0, 1]` carries `0` to an inner point
      (∀ (e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1), (e 0 : ℝ) = 0 ∨ (e 0 : ℝ) = 1) ∧
      -- the orbits of `[0, 1)`
      (∀ p : Ico (0 : ℝ) 1, (p : ℝ) = 0 →
        orbit (Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) p = {x : Ico (0 : ℝ) 1 | (x : ℝ) = 0}) ∧
      (∀ p : Ico (0 : ℝ) 1, 0 < (p : ℝ) →
        orbit (Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1) p = {x : Ico (0 : ℝ) 1 | 0 < (x : ℝ)})) ∧
    -- (2) two points at once
    (((east : ℝ × ℝ) = (1, 0) ∧ (north : ℝ × ℝ) = (0, 1) ∧ (west : ℝ × ℝ) = (-1, 0) ∧
        (south : ℝ × ℝ) = (0, -1)) ∧
      (∀ w, IsWalk w north south → ∃ t, w t = east ∨ w t = west) ∧
      (∀ q r p p' : ℝ × ℝ, q ≠ r → q ≠ p → q ≠ p' → r ≠ p → r ≠ p' → p ≠ p' →
        ∃ w, IsWalk w q r ∧ ∀ t, w t ≠ p ∧ w t ≠ p') ∧
      IsEmpty (circle ≃ₜ ℝ × ℝ) ∧ (∀ S : Set ℝ, IsEmpty (circle ≃ₜ S))) ∧
    -- (3) a distance on `(0, 1)` with the usual open sets, for which it is complete
    (∃ e : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 → ℝ,
      (∀ x y, e x y = |(2 * (x : ℝ) - 1) / (1 - |2 * (x : ℝ) - 1|) -
        (2 * (y : ℝ) - 1) / (1 - |2 * (y : ℝ) - 1|)|) ∧
      IsMetric e ∧ (∀ U : Set (Ioo (0 : ℝ) 1), IsOpen U ↔ IsOpenFor e U) ∧ CompleteFor e) := by
  refine ⟨⟨fun p q h0 h1 h0' h1' => ?_, fun e => ?_, fun p => orbit_zero, fun p => orbit_pos⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => north_south, fun q r p p' h1 h2 h3 h4 h5 _ =>
      Claim3.walk_avoiding h1 h2 h4 h3 h5, circle_plane, fun S => ⟨fun e => ?_⟩⟩,
    ⟨fun x y => |g x - g y|, fun _ _ => rfl, Claim2.borrowed_metric gHomeo.injective,
      Claim2.borrowed_open gHomeo.isInducing, Claim2.borrowed_complete gHomeo.surjective⟩⟩
  · have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨h0', h1'⟩
    refine ⟨MovingPoints.bendHomeo hp hq, bendHalf hp hq, fun x => bend_le, fun x => bend_ge hp,
      fun _ _ => rfl, fun y => bend_le, fun y => bend_ge hq, fun x hx => ?_, fun x hx => ?_⟩
    · change MovingPoints.bend p q x = q
      rw [hx, MovingPoints.bend_self hp]
    · change MovingPoints.bend p q x = q
      rw [hx, MovingPoints.bend_self hp]
  · exact (Claim3.gate_closed _).1 fun h => Claim3.not_gate_zero ((Claim3.gate_homeo e 0).1 h)
  · exact circle_no_injection _ (continuous_subtypeVal.comp e.continuous)
      (Subtype.val_injective.comp e.injective)

end Arche.Developments.SameSpace.Claim5
