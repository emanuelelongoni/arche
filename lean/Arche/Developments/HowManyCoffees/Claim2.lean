import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false

namespace Arche.Developments.HowManyCoffees.Claim2

/-!
Certificate for the claim `m2` of `dev.alg.closure.adjoint-exists.how-many-coffees`, stated in the section
"What a map must respect".

`IsLUB S s` says that `s` is a supremum of `S`: an upper bound that lies below all upper bounds. In a
complete lattice `sSup S` is the supremum of `S`.
-/

/-- A map with a best answer turns suprema into suprema: the elements above `f(s)` are exactly the
upper bounds of the `f(x)`. -/
theorem suprema_of_adjoint {L Q : Type*} [PartialOrder L] [PartialOrder Q] {f : L → Q} {g : Q → L}
    (h : ∀ x y, f x ≤ y ↔ x ≤ g y) {S : Set L} {s : L} (hs : IsLUB S s) : IsLUB (f '' S) (f s) := by
  have key : ∀ y, f s ≤ y ↔ y ∈ upperBounds (f '' S) := fun y => by
    rw [h, isLUB_le_iff hs]
    simp only [mem_upperBounds, Set.forall_mem_image, h]
  exact ⟨(key _).1 le_rfl, fun y hy => (key y).2 hy⟩

/-- A map that turns suprema into suprema respects the order. -/
theorem order_of_suprema {L Q : Type*} [CompleteLattice L] [PartialOrder Q] {f : L → Q}
    (h : ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) {x x' : L} (hx : x ≤ x') : f x ≤ f x' := by
  have h1 := h {x, x'}
  rw [sSup_pair, sup_eq_right.2 hx] at h1
  exact h1.1 ⟨x, by simp, rfl⟩

/-- Every supremum that exists among the fractions is also the supremum among the real numbers. -/
theorem cast_supremum {S : Set ℚ} {s : ℚ} (hs : IsLUB S s) :
    IsLUB ((fun x : ℚ => (x : ℝ)) '' S) (s : ℝ) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Rat.cast_le.2 (hs.1 hx)
  · by_contra hlt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hlt)
    have hq : q ∈ upperBounds S := fun x hx => by
      have hxb : (x : ℝ) ≤ b := hb ⟨x, hx, rfl⟩
      exact Rat.cast_le.1 (hxb.trans h1.le)
    exact absurd (hs.2 hq) (not_le.2 (Rat.cast_lt.1 h2))

/-- There is no greatest fraction that is at most `√2`: between it and `√2` there is another one. -/
theorem no_greatest : ¬ ∃ x : ℚ, IsGreatest {x : ℚ | (x : ℝ) ≤ √2} x := by
  rintro ⟨x, hx, hmax⟩
  have hlt : (x : ℝ) < √2 := lt_of_le_of_ne hx fun e => irrational_sqrt_two ⟨x, e⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
  exact absurd (hmax h2.le) (not_le.2 (Rat.cast_lt.1 h1))

/-- The claim `m2`. -/
theorem certificate :
    (∀ (L Q : Type*) [CompleteLattice L] [PartialOrder Q] (f : L → Q),
      -- there is a best answer `g` exactly when `f` turns each supremum into a supremum
      ((∃ g : Q → L, ∀ x y, f x ≤ y ↔ x ≤ g y) ↔ ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) ∧
      -- then `g(y)` is the supremum of all `x` with `f(x) ≤ y`, and it is one of them
      ∀ g : Q → L, (∀ x y, f x ≤ y ↔ x ≤ g y) →
        ∀ y, g y = sSup {x | f x ≤ y} ∧ f (g y) ≤ y) ∧
    -- the inclusion of `ℚ` in `ℝ` sends every supremum that exists in `ℚ` to the supremum in `ℝ`
    (∀ (S : Set ℚ) (s : ℚ), IsLUB S s → IsLUB ((fun x : ℚ => (x : ℝ)) '' S) (s : ℝ)) ∧
    -- there is no greatest rational `x` with `x ≤ √2`
    (¬ ∃ x : ℚ, IsGreatest {x : ℚ | (x : ℝ) ≤ √2} x) ∧
    -- and these rational numbers have no supremum in `ℚ`
    ¬ ∃ s : ℚ, IsLUB {x : ℚ | (x : ℝ) ≤ √2} s := by
  refine ⟨fun L Q _ _ f => ⟨⟨?_, fun h => ?_⟩, fun g hg y => ?_⟩, fun S s => cast_supremum,
    no_greatest, ?_⟩
  · rintro ⟨g, hg⟩ S
    exact suprema_of_adjoint hg (isLUB_sSup S)
  · refine ⟨fun y => sSup {x | f x ≤ y}, fun x y => ⟨fun hx => le_sSup hx, fun hx => ?_⟩⟩
    refine (order_of_suprema h hx).trans ((h {x | f x ≤ y}).2 ?_)
    rintro _ ⟨x', hx', rfl⟩
    exact hx'
  · have hy : f (g y) ≤ y := (hg _ _).2 le_rfl
    exact ⟨le_antisymm (le_sSup hy) (sSup_le fun x hx => (hg _ _).1 hx), hy⟩
  · rintro ⟨s, hs⟩
    refine no_greatest ⟨s, (cast_supremum hs).2 ?_, hs.1⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx

end Arche.Developments.HowManyCoffees.Claim2
