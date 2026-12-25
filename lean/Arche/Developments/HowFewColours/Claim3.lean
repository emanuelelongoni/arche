import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowFewColours.Claim3

/-!
Certificate for the claim `m3` of `dev.comb.graphs.colouring.how-few-colours`, the problem "Colour the
plane". The plane is `EuclideanSpace ℝ (Fin 2)`, with the usual distance.
-/

/-- The point with the coordinates `x` and `y`. -/
noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

theorem dist_pt {x y x' y' : ℝ} (h : (x - x') ^ 2 + (y - y') ^ 2 = 1) :
    dist (pt x y) (pt x' y') = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Real.dist_eq, sq_abs, h]

/-- If points with the distance `1` have different colours, then points with the distance `√3` have
the same colour: they are the outer corners of two triangles with a common side. -/
theorem same {c : EuclideanSpace ℝ (Fin 2) → Fin 3} (h : ∀ p q, dist p q = 1 → c p ≠ c q)
    {x y x' y' : ℝ} (d : (x - x') ^ 2 + (y - y') ^ 2 = 3) : c (pt x y) = c (pt x' y') := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = 1 / 12 := ⟨√(1 / 12), Real.sq_sqrt (by norm_num)⟩
  -- the corners of the common side
  let a := pt ((x + x') / 2 - t * (y' - y)) ((y + y') / 2 + t * (x' - x))
  let b := pt ((x + x') / 2 + t * (y' - y)) ((y + y') / 2 - t * (x' - x))
  have pa : c (pt x y) ≠ c a :=
    h _ _ (dist_pt (by linear_combination (1 / 4 + t ^ 2) * d + 3 * ht))
  have pb : c (pt x y) ≠ c b :=
    h _ _ (dist_pt (by linear_combination (1 / 4 + t ^ 2) * d + 3 * ht))
  have qa : c (pt x' y') ≠ c a :=
    h _ _ (dist_pt (by linear_combination (1 / 4 + t ^ 2) * d + 3 * ht))
  have qb : c (pt x' y') ≠ c b :=
    h _ _ (dist_pt (by linear_combination (1 / 4 + t ^ 2) * d + 3 * ht))
  have ab : c a ≠ c b :=
    h _ _ (dist_pt (by linear_combination (4 * t ^ 2) * d + 12 * ht))
  have three : ∀ p q a b : Fin 3, p ≠ a → p ≠ b → q ≠ a → q ≠ b → a ≠ b → p = q := by decide
  exact three _ _ _ _ pa pb qa qb ab

/-- The claim `m3`. -/
theorem certificate :
    ∀ (A : Type*) (_ : Nat.card A = 3) (c : EuclideanSpace ℝ (Fin 2) → A),
      ∃ p q, dist p q = 1 ∧ c p = c q := by
  intro A hA c
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let e : A ≃ Fin 3 := Finite.equivFinOfCardEq hA
  by_contra no
  push Not at no
  have h : ∀ p q, dist p q = 1 → (e ∘ c) p ≠ (e ∘ c) q := fun p q d => e.injective.ne (no p q d)
  -- two points on the circle with the radius `√3` around `0` that have the distance `1`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = 3 := ⟨√3, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 11 / 12 := ⟨√(11 / 12), Real.sq_sqrt (by norm_num)⟩
  have h1 := same h (x := 0) (y := 0) (x' := r) (y' := 0) (by linear_combination hr)
  have h2 := same h (x := 0) (y := 0) (x' := 5 / 6 * r) (y' := s)
    (by linear_combination 25 / 36 * hr + hs)
  exact h _ _ (dist_pt (x := r) (y := 0) (x' := 5 / 6 * r) (y' := s)
    (by linear_combination 1 / 36 * hr + hs)) (h1.symm.trans h2)

end Arche.Developments.HowFewColours.Claim3
