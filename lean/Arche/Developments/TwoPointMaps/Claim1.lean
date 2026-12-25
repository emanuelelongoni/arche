import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

open Set

namespace Arche.Developments.TwoPointMaps

/-!
Certificate for the claim `m1` of `dev.top.sierpinski.restore.two-point-maps`, stated in the opening,
in "A space with one voice" and in its note.
-/

/-- The property of lying in `U` can be confirmed: for each `x` in `U` there is a length `r > 0` such
that all numbers nearer to `x` than `r` are in `U`. -/
def Confirmable (U : Set ℝ) : Prop := ∀ x ∈ U, ∃ r > 0, ∀ y, |y - x| < r → y ∈ U

theorem confirmable_iff (U : Set ℝ) : Confirmable U ↔ IsOpen U := by
  simp only [Confirmable, Metric.isOpen_iff, subset_def, Metric.mem_ball, Real.dist_eq]

/-- The same in terms of measurements: whenever `x` is in `U`, every sufficiently short open interval
in which `x` lies is contained in `U`. -/
def ShortIntervalsConfirm (U : Set ℝ) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ∀ a b : ℝ, x ∈ Ioo a b → b - a < r → Ioo a b ⊆ U

theorem shortIntervalsConfirm_iff (U : Set ℝ) : ShortIntervalsConfirm U ↔ Confirmable U := by
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r / 3, by linarith, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    exact h (x - r / 3) (x + r / 3) ⟨by linarith, by linarith⟩ (by linarith)
      ⟨by linarith, by linarith⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun a b hx hab y hy => h y (abs_lt.2 ⟨?_, ?_⟩)⟩
    · linarith [hx.2, hy.1]
    · linarith [hx.1, hy.2]

theorem singleton_not_confirmable : ¬ Confirmable {0} := fun h => by
  obtain ⟨r, hr, k⟩ := h 0 rfl
  have : r / 2 = 0 := k (r / 2) (by rw [sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  linarith

theorem Claim1.certificate :
    -- `x > 0` can be confirmed, `x = 0` cannot, `x ≠ 0` can
    (Confirmable {x | 0 < x} ∧ ¬ Confirmable {0} ∧ Confirmable {0}ᶜ) ∧
    -- the measurements of the opening
    ((∀ x a b : ℝ, 0 < x → x ∈ Ioo a b → b - a < x → 0 ∉ Ioo a b ∧ ∀ y ∈ Ioo a b, 0 < y) ∧
      ∀ a b : ℝ, 0 ∈ Ioo a b → ∃ y ∈ Ioo a b, 0 < y) ∧
    -- confirmable, by short intervals, and open are the same
    (∀ U : Set ℝ, (Confirmable U ↔ IsOpen U) ∧ (Confirmable U ↔ ShortIntervalsConfirm U)) ∧
    -- unions, and intersections of two
    (∀ F : Set (Set ℝ), (∀ U ∈ F, Confirmable U) → Confirmable (⋃₀ F)) ∧
    (∀ U V : Set ℝ, Confirmable U → Confirmable V → Confirmable (U ∩ V)) ∧
    -- an infinite intersection
    ((∀ n : ℕ, 1 ≤ n → Confirmable {x | |x| < 1 / (n : ℝ)}) ∧
      ⋂ (n : ℕ) (_ : 1 ≤ n), {x : ℝ | |x| < 1 / (n : ℝ)} = {0}) := by
  refine ⟨⟨(confirmable_iff _).2 isOpen_Ioi, singleton_not_confirmable,
      (confirmable_iff _).2 isOpen_compl_singleton⟩, ⟨fun x a b _ hx hab => ?_, fun a b h =>
      ⟨b / 2, ⟨by linarith [h.1, h.2], by linarith [h.2]⟩, by linarith [h.2]⟩⟩,
    fun U => ⟨confirmable_iff U, (shortIntervalsConfirm_iff U).symm⟩,
    fun F hF => (confirmable_iff _).2 (isOpen_sUnion fun U hU => (confirmable_iff U).1 (hF U hU)),
    fun U V hU hV => (confirmable_iff _).2
      (((confirmable_iff U).1 hU).inter ((confirmable_iff V).1 hV)),
    fun n _ => (confirmable_iff _).2 (isOpen_lt continuous_abs continuous_const), ?_⟩
  · have ha : 0 < a := by linarith [hx.2]
    exact ⟨fun h => lt_asymm ha h.1, fun y hy => ha.trans hy.1⟩
  · ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      have := h (n + 1) (by omega)
      push_cast at this
      linarith
    · rintro rfl n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_zero]
      positivity

end Arche.Developments.TwoPointMaps
