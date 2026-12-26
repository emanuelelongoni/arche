import Mathlib
import Arche.Lessons.Next.N4Turns.CircleIntegers
import Arche.Lessons.Next.N4Turns.TwoNails

/-!
`top.turns.false-zero-winding.witness`: the loop `γ = a · b · ā · b̄` of `TwoNails.lean` has the
degree `0` around each of the two missing points and is not homotopic to a constant loop.
-/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Turns.FalseZeroWinding
open Arche.Lessons.Loops Lifting FollowRoots TwoNails CircleIntegers

/-- The map `w ↦ (w - p) / |w - p|` from the plane without `p` to the circle. -/
def direction (p : ℂ) : C(Without p, Circle) where
  toFun w := ⟨(w.1 - p) / (‖w.1 - p‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr w.2)))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun w => ?_) _
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr w.2))

lemma direction_apply {p : ℂ} (w : Without p) :
    (direction p w : ℂ) = (w.1 - p) / (‖w.1 - p‖ : ℂ) := rfl

/-- The degree of `s ↦ (α(s) - p) / |α(s) - p|`, for a loop `α` in the plane without `p`. -/
def turns {p : ℂ} {o : Without p} (α : Path o o) : ℤ := deg (α.map (direction p).continuous)

section
variable {p : ℂ} {o : Without p}

lemma turns_homotopic {α β : Path o o} (h : α.Homotopic β) : turns α = turns β :=
  step1 _ _ (h.map (direction p))

/-- Products go to products, so the degrees are added. -/
lemma turns_trans (α β : Path o o) : turns (α.trans β) = turns α + turns β := by
  unfold turns
  rw [Path.map_trans, step2]

lemma turns_refl : turns (Path.refl o) = 0 := by
  have h := turns_trans (Path.refl o) (Path.refl o)
  rw [Path.refl_trans_refl] at h
  omega

/-- The degree of a reversed loop is the negative. -/
lemma turns_symm (α : Path o o) : turns α.symm = -turns α := by
  have h := turns_homotopic (GroupLaws.retrace α)
  rw [turns_trans, turns_refl] at h
  omega

/-- The contributions of a loop and of its reverse cancel. -/
lemma turns_commutator (α β : Path o o) :
    turns (((α.trans β).trans α.symm).trans β.symm) = 0 := by
  rw [turns_trans, turns_trans, turns_trans, turns_symm, turns_symm]
  ring

/-- What is true: with one missing point the degree decides. With `α(s) - p = ρ(s) e(θ(s))` and the
degree `0` we have `θ(1) = θ(0)`, and `ρ` and `θ` are averaged with their first values. -/
theorem one_point (α : Path o o) (h : turns α = 0) : α.Homotopic (Path.refl o) := by
  let θ := lift (α.map (direction p).continuous)
  have hθ (s) : e (θ s) = direction p (α s) := e_lift _ s
  have θ1 : θ 1 = θ 0 := by
    have h1 := lift_one (α.map (direction p).continuous)
    rw [show deg (α.map (direction p).continuous) = 0 from h, Int.cast_zero, add_zero] at h1
    exact h1.trans (lift_zero _).symm
  have pos (w : Without p) : 0 < ‖w.1 - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr w.2)
  have polar (w : Without p) : p + (‖w.1 - p‖ : ℂ) * (direction p w : ℂ) = w.1 := by
    rw [direction_apply, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pos w).ne')]; ring
  let ρ (x : I × I) : ℝ := (1 - x.1.val) * ‖(α x.2).1 - p‖ + x.1.val * ‖o.1 - p‖
  let A (x : I × I) : ℝ := (1 - x.1.val) * θ x.2 + x.1.val * θ 0
  have cA : Continuous A := by unfold A; fun_prop
  have cρ : Continuous ρ := by unfold ρ; fun_prop
  have hρ (x) : 0 < ρ x := by
    unfold ρ
    rcases eq_or_lt_of_le x.1.2.1 with h0 | h0
    · rw [← h0]; simpa using pos (α x.2)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr x.1.2.2) (norm_nonneg _)) (mul_pos h0 (pos o))
  refine ⟨{ toFun := fun x => ⟨p + (ρ x : ℂ) * (e (A x) : ℂ), fun h => ?_⟩
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hρ x).ne') (e (A x)).coe_ne_zero
      (by linear_combination h)
  · intro s
    apply Subtype.ext
    simpa [ρ, A, hθ] using polar (α s)
  · intro s
    apply Subtype.ext
    simpa [ρ, A, hθ] using polar o
  · intro t s hs
    have both : α s = o ∧ θ s = θ 0 := by
      rcases hs with hs | hs
      · rw [hs]; exact ⟨α.source, rfl⟩
      · rw [Set.mem_singleton_iff.mp hs]; exact ⟨α.target, θ1⟩
    apply Subtype.ext
    change p + (ρ (t, s) : ℂ) * (e (A (t, s)) : ℂ) = (α s).1
    rw [show A (t, s) = θ s by simp only [A]; rw [both.2]; ring, hθ,
      show ρ (t, s) = ‖(α s).1 - p‖ by simp only [ρ]; rw [both.1]; ring, polar]
end

/-- The refuted claim: for a finite set `P` of points of the plane and a loop in the complement, if
the loop has the degree `0` around each point of `P`, it is homotopic to a constant loop. -/
def Claim : Prop :=
  ∀ (P : Set ℂ), P.Finite → ∀ (o : {w : ℂ // w ∉ P}) (α : Path o o),
    (∀ (p : ℂ) (hp : p ∈ P), turns (p := p) (α.map (f := fun w => ⟨w.1, fun h => w.2 (h ▸ hp)⟩)
      (by fun_prop)) = 0) → α.Homotopic (Path.refl o)

/-- `top.turns.false-zero-winding.witness`. The loop `γ` has the degree `0` around `2` and around
`-2`, and it is not homotopic to a constant loop in `X`. So the claim is false. For one missing
point it is true. -/
theorem false_zero_winding :
    (turns (γ.map intoA.continuous) = 0 ∧ turns (γ.map intoB.continuous) = 0 ∧
      ¬ γ.Homotopic (Path.refl O)) ∧
    ¬ Claim ∧
    ∀ (p : ℂ) (o : Without p) (α : Path o o), turns α = 0 → α.Homotopic (Path.refl o) := by
  have hA : turns (γ.map intoA.continuous) = 0 := by
    unfold γ
    simp only [Path.map_trans, ← Path.map_symm]
    exact turns_commutator _ _
  have hB : turns (γ.map intoB.continuous) = 0 := by
    unfold γ
    simp only [Path.map_trans, ← Path.map_symm]
    exact turns_commutator _ _
  refine ⟨⟨hA, hB, γ_not_trivial⟩, fun claim => γ_not_trivial ?_, fun p o α => one_point α⟩
  -- `X` is the complement of `P = {2, -2}`
  let i : C(X, {w : ℂ // w ∉ ({2, -2} : Set ℂ)}) :=
    ⟨fun w => ⟨w.1, by simpa using w.2⟩, by fun_prop⟩
  let j : C({w : ℂ // w ∉ ({2, -2} : Set ℂ)}, X) :=
    ⟨fun w => ⟨w.1, by simpa using w.2⟩, by fun_prop⟩
  have := claim {2, -2} (Set.toFinite _) (i O) (γ.map i.continuous) (by
    rintro p (rfl | hp)
    · exact hA
    · obtain rfl := Set.mem_singleton_iff.mp hp
      exact hB)
  exact this.map j

end Arche.Lessons.Next.N4Turns.FalseZeroWinding
