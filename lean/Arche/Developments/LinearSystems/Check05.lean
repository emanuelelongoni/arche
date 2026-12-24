import Arche.Developments.LinearSystems.Shared

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check05
open Matrix Module Arche.Pivots Arche.Lessons.LinearSystems.Reduction
  Arche.Lessons.LinearSystems.Rank

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-05`.

Let `A` be a matrix over a field, with `m` rows, `n` columns and rank `r`. Then `dim N = n - r`, and
if `PA` is reduced for an invertible `P`, then `PA` has `m - r` zero rows, whatever `P` is. For the
sizes and ranks of the check this gives the keyed numbers, for every field and every such matrix.
Also certified: such matrices exist, each of them can be made reduced, the image has dimension `r`,
and the remarks of the explanation on how many solutions there are.
-/

variable {K : Type*} [Field K] {m n : ℕ}

/-- However `A` is made reduced, there are `m - r` zero rows. -/
theorem zero_rows (A : Matrix (Fin m) (Fin n) K) (P : (Matrix (Fin m) (Fin m) K)ˣ)
    (h : Reduced (P.val * A)) : {i | ∀ j, (P.val * A) i j = 0}.ncard = m - A.rank := by
  classical
  have count : (rows (P.val * A)).card = A.rank := (rankSteps A P h).1.trans (Shared.rank_eq A)
  have e : {i | ∀ j, (P.val * A) i j = 0} = ((rows (P.val * A))ᶜ : Finset (Fin m)) := by
    ext i
    simp [rows]
  rw [e, Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin, count]

/-- The two keyed numbers in general, with the dimension of the image. -/
theorem numbers (A : Matrix (Fin m) (Fin n) K) :
    finrank K (LinearMap.ker A.mulVecLin) = n - A.rank ∧
    (∃ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A)) ∧
    (∀ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A) →
      {i | ∀ j, (P.val * A) i j = 0}.ncard = m - A.rank) ∧
    finrank K (LinearMap.range A.mulVecLin) = A.rank :=
  ⟨Shared.nullity A, eliminate A, zero_rows A, Shared.rank_eq A⟩

/-- The whole check. -/
theorem certificate (K : Type*) [Field K] :
    -- 3 equations, 5 unknowns, rank 3
    (∀ A : Matrix (Fin 3) (Fin 5) K, A.rank = 3 →
      finrank K (LinearMap.ker A.mulVecLin) = 2 ∧
      (∃ P : (Matrix (Fin 3) (Fin 3) K)ˣ, Reduced (P.val * A)) ∧
      (∀ P : (Matrix (Fin 3) (Fin 3) K)ˣ, Reduced (P.val * A) →
        {i | ∀ j, (P.val * A) i j = 0}.ncard = 0) ∧
      finrank K (LinearMap.range A.mulVecLin) = 3 ∧
      -- every right side has more than one solution
      ∀ b, ∃ u v, u ≠ v ∧ A *ᵥ u = b ∧ A *ᵥ v = b) ∧
    -- 5 equations, 3 unknowns, rank 3
    (∀ A : Matrix (Fin 5) (Fin 3) K, A.rank = 3 →
      finrank K (LinearMap.ker A.mulVecLin) = 0 ∧
      (∃ P : (Matrix (Fin 5) (Fin 5) K)ˣ, Reduced (P.val * A)) ∧
      (∀ P : (Matrix (Fin 5) (Fin 5) K)ˣ, Reduced (P.val * A) →
        {i | ∀ j, (P.val * A) i j = 0}.ncard = 2) ∧
      finrank K (LinearMap.range A.mulVecLin) = 3 ∧
      -- no right side has two solutions, and some have none
      (∀ b u v, A *ᵥ u = b → A *ᵥ v = b → u = v) ∧ ∃ b, ¬ ∃ v, A *ᵥ v = b) ∧
    -- 3 equations, 3 unknowns, rank 2
    (∀ A : Matrix (Fin 3) (Fin 3) K, A.rank = 2 →
      finrank K (LinearMap.ker A.mulVecLin) = 1 ∧
      (∃ P : (Matrix (Fin 3) (Fin 3) K)ˣ, Reduced (P.val * A)) ∧
      (∀ P : (Matrix (Fin 3) (Fin 3) K)ˣ, Reduced (P.val * A) →
        {i | ∀ j, (P.val * A) i j = 0}.ncard = 1) ∧
      finrank K (LinearMap.range A.mulVecLin) = 2 ∧
      -- some right sides have no solution, and the others have more than one
      (∃ b, ¬ ∃ v, A *ᵥ v = b) ∧
      ∀ b, (∃ v, A *ᵥ v = b) → ∃ u v, u ≠ v ∧ A *ᵥ u = b ∧ A *ᵥ v = b) ∧
    -- there are such matrices
    (∃ A : Matrix (Fin 3) (Fin 5) K, A.rank = 3) ∧
    (∃ A : Matrix (Fin 5) (Fin 3) K, A.rank = 3) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) K, A.rank = 2) := by
  refine ⟨fun A h => ?_, fun A h => ?_, fun A h => ?_,
    ⟨_, Shared.ones_rank 3 (by decide) (by decide)⟩,
    ⟨_, Shared.ones_rank 3 (by decide) (by decide)⟩,
    ⟨_, Shared.ones_rank 2 (by decide) (by decide)⟩⟩
  · have num := numbers A
    rw [h] at num
    refine ⟨num.1, num.2.1, num.2.2.1, num.2.2.2, fun b => ?_⟩
    obtain ⟨u, hu⟩ := Shared.reached A h b
    obtain ⟨v, ne, hv⟩ := Shared.another A (by rw [h]; decide) u
    exact ⟨u, v, ne.symm, hu, hv.trans hu⟩
  · have num := numbers A
    rw [h] at num
    exact ⟨num.1, num.2.1, num.2.2.1, num.2.2.2,
      fun b u v hu hv => Shared.unique A h u v (hu.trans hv.symm),
      Shared.missed A (by rw [h]; decide)⟩
  · have num := numbers A
    rw [h] at num
    refine ⟨num.1, num.2.1, num.2.2.1, num.2.2.2, Shared.missed A (by rw [h]; decide), ?_⟩
    rintro b ⟨u, hu⟩
    obtain ⟨v, ne, hv⟩ := Shared.another A (by rw [h]; decide) u
    exact ⟨u, v, ne.symm, hu, hv.trans hu⟩

end Arche.Developments.LinearSystems.Check05
