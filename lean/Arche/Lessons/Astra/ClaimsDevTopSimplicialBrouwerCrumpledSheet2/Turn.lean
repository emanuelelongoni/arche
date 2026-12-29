import Mathlib

open Filter Function Topology Complex
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Turn

abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}
def center : Disc := ⟨0,by simp⟩
def turn (x : Disc) : Disc := ⟨I*x.val, by simpa using x.property⟩

lemma iterate_val (x : Disc) (n : ℕ) : (turn^[n] x).val = Complex.I ^ n*x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    rfl

lemma first (x : Disc) (hx : x ≠ center) (k : ℕ) (h : 0 < k) (l : k < 4) :
    turn^[k] x ≠ x := by
  intro e
  have nz : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have u : Complex.I ^ k = 1 := mul_right_cancel₀ nz (by
    rw [← iterate_val, e, one_mul])
  have a := congrArg Complex.re u
  interval_cases k <;> norm_num [pow_succ] at a

lemma fixed (x : Disc) : turn x = x ↔ x = center := by
  refine ⟨fun h => by_contra fun hx => first x hx 1 (by decide) (by decide) h, ?_⟩
  rintro rfl
  exact Subtype.ext (mul_zero I)

lemma four (x : Disc) : turn^[4] x = x := by
  apply Subtype.ext
  rw [iterate_val, show (4:ℕ) = 2*2 by decide, pow_mul, I_sq]
  norm_num

lemma no_limit (x : Disc) (hx : x ≠ center) (z : Disc) :
    ¬ Tendsto (fun n : ℕ => turn^[n] x) atTop (𝓝 z) := by
  intro h
  have sub : Tendsto (fun n : ℕ => 4*n) atTop atTop :=
    (show StrictMono (fun n : ℕ => 4*n) from fun _ _ e => Nat.mul_lt_mul_of_pos_left e (by decide)).tendsto_atTop
  have eq (n : ℕ) : turn^[4*n] x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,iterate_add_apply,four,ih]
  have a : Tendsto (fun _ : ℕ => x) atTop (𝓝 z) := by
    simpa only [Function.comp_def,eq] using h.comp sub
  have b : Tendsto (fun _ : ℕ => turn x) atTop (𝓝 z) := by
    simpa only [Function.comp_def,iterate_succ_apply',eq] using
      h.comp ((tendsto_add_atTop_nat 1).comp sub)
  apply hx
  apply (fixed x).mp
  exact (tendsto_nhds_unique tendsto_const_nhds b).trans
    (tendsto_nhds_unique a tendsto_const_nhds)

theorem certificate : Continuous turn ∧ (∀ x, turn x = x ↔ x = center) ∧
    ∀ x : Disc, x ≠ center →
      (∀ n : ℕ, ‖(turn^[n] x).val‖ = ‖x.val‖) ∧
      Periodic (fun n : ℕ => turn^[n] x) 4 ∧
      (∀ k : ℕ, 0 < k → k < 4 → turn^[k] x ≠ x) ∧
      ¬ ∃ z : Disc, Tendsto (fun n : ℕ => turn^[n] x) atTop (𝓝 z) := by
  refine ⟨by unfold turn; fun_prop, fixed, fun x hx =>
    ⟨fun n => ?_, fun n => ?_, first x hx, not_exists.mpr (no_limit x hx)⟩⟩
  · simp [iterate_val]
  · simp only [iterate_add_apply, four]

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Turn
