import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

namespace Arche.Lessons.Astra.TopCircle1.FiniteOrder

open Function Finset

private lemma descend (H : ℝ → ℝ) (hc : Continuous H) (hm : StrictMono H)
    (hu : ∀ x, H (x+1) = H x + 1) :
    ∃ φ : UnitAddCircle ≃ₜ UnitAddCircle, ∀ x : ℝ, φ x = (H x : UnitAddCircle) := by
  let L : CircleDeg1Lift := ⟨⟨H, hm.monotone⟩, hu⟩
  have sur : Surjective H := L.continuous_iff_surjective.mp hc
  let g : ℝ → UnitAddCircle := fun x => H x
  have hp : Periodic g 1 := by
    intro x
    simp only [g, hu, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let ψ := AddCircle.liftIco 1 0 g
  have he (x : ℝ) : ψ x = (H x : UnitAddCircle) :=
    AddCircle.liftIco_coe_apply_of_periodic hp 0 x
  have cont : Continuous ψ :=
    AddCircle.liftIco_continuous (hp 0).symm
      (((AddCircle.continuous_mk' (1 : ℝ)).comp hc).continuousOn)
  have bij : Bijective ψ := by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
      intro h
      rw [he, he, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨m, hm'⟩ := h
      simp only [zsmul_eq_mul, mul_one] at hm'
      have e : H (y+m) = H y + m := L.map_add_int y m
      have ex : x = y + m := hm.injective (by rw [e, hm']; ring)
      change (x : UnitAddCircle) = (y : UnitAddCircle)
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨m, by rw [ex]; simp [zsmul_eq_mul]⟩
    · intro a
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := sur x
      exact ⟨y, he y⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ bij) cont, he⟩

noncomputable def average (F : ℝ → ℝ) (p : ℤ) (q : ℕ) (x : ℝ) :=
  (∑ k ∈ range q, (F^[k] x - k * (p : ℝ) / q)) / q

/-- The iterate differs from the identity by one integer, and averaging the
shifted iterates gives a conjugacy with the corresponding rotation. -/
theorem finite_order (F : ℝ → ℝ) (hc : Continuous F) (hm : StrictMono F)
    (hu : ∀ x, F (x+1) = F x + 1) (f : UnitAddCircle ≃ₜ UnitAddCircle)
    (lift : ∀ x : ℝ, (F x : UnitAddCircle) = f x)
    (q : ℕ) (hq : 1 ≤ q) (ret : ∀ z, f^[q] z = z) :
    ∃ p : ℤ, (∀ x, F^[q] x = x + p) ∧
      ∃ φ : UnitAddCircle ≃ₜ UnitAddCircle,
        (∀ x : ℝ, φ x = (average F p q x : UnitAddCircle)) ∧
        ∀ z, φ (f z) = φ z + (↑((p : ℝ) / q) : UnitAddCircle) := by
  have semi : Semiconj (fun x : ℝ => (x : UnitAddCircle)) F f := lift
  have zero (x : ℝ) : ((F^[q] x - x : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact (semi.iterate_right q x).trans (ret _)
  obtain ⟨p, hp⟩ := (AddCircle.coe_eq_zero_iff 1).mp (zero 0)
  simp only [zsmul_eq_mul, mul_one] at hp
  have shift (x : ℝ) : F^[q] x = x + p := by
    have e := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
      ((hc.iterate q).sub continuous_id) (fun u v => (zero u).trans (zero v).symm) x 0
    change F^[q] x - x = F^[q] 0 - 0 at e
    linarith
  have pos : 0 < (q : ℝ) := by exact_mod_cast hq
  have con : Continuous (average F p q) := by
    unfold average
    exact (continuous_finsetSum _ (fun k _ => (hc.iterate k).sub continuous_const)).div_const _
  have inc : StrictMono (average F p q) := by
    intro x y hxy
    exact div_lt_div_of_pos_right (sum_lt_sum_of_nonempty
      (nonempty_range_iff.mpr (by omega)) (fun k _ => by gcongr; exact hm.iterate k hxy)) pos
  have period (x : ℝ) : average F p q (x+1) = average F p q x + 1 := by
    have it (k : ℕ) : F^[k] (x+1) = F^[k] x + 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hu]
    unfold average
    simp_rw [it, add_sub_right_comm _ (1 : ℝ) _, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    rw [add_div, div_self pos.ne']
  obtain ⟨φ, hφ⟩ := descend _ con inc period
  refine ⟨p, shift, φ, hφ, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change φ (f (x : UnitAddCircle)) = φ (x : UnitAddCircle) + _
  rw [← lift, hφ, hφ, ← AddCircle.coe_add]
  congr 1
  unfold average
  rw [← add_div]
  congr 1
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  simp_rw [sub_sub_sub_cancel_right, ← iterate_succ_apply]
  rw [sum_range_sub (fun k => F^[k] x), shift, iterate_zero_apply]
  ring

end Arche.Lessons.Astra.TopCircle1.FiniteOrder
