import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
The rank criterion for a system `Av = b`. As in `Rank.lean`, the rank of a matrix is the dimension of
its image, the set of all `Av`.
-/

open Matrix Module

namespace Arche.Lessons.LinearSystems.RankCriterion

variable {K : Type*} [Field K] {m n : ℕ}

/-- The image of a matrix: the subspace of all `Av`. -/
abbrev image (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin m → K) :=
  LinearMap.range A.mulVecLin

/-- The rank of a matrix: the dimension of its image. -/
noncomputable abbrev rk (A : Matrix (Fin m) (Fin n) K) : ℕ := finrank K (image A)

/-- `(A ∣ b)`: the columns of `A` and then the column `b`. -/
def augment (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) : Matrix (Fin m) (Fin (n + 1)) K :=
  Matrix.of fun i => Fin.snoc (α := fun _ => K) (A i) (b i)

variable (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)

omit [Field K] in
/-- The first `n` columns of `(A ∣ b)` are those of `A`. -/
lemma augment_castSucc (i : Fin m) (j : Fin n) : augment A b i j.castSucc = A i j := by
  simp [augment]

omit [Field K] in
/-- The last column of `(A ∣ b)` is `b`. -/
lemma augment_last (i : Fin m) : augment A b i (Fin.last n) = b i := by
  simp [augment]

/-- `(A ∣ b)` sends the column with first part `v` and last entry `t` to `Av + tb`. -/
lemma augment_mulVec (v : Fin n → K) (t : K) :
    augment A b *ᵥ Fin.snoc (α := fun _ => K) v t = A *ᵥ v + t • b := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, augment_castSucc, augment_last,
    Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (b i) t]

/-- Step 1: the image of `(A ∣ b)` is the set of all `u + tb` with `u` in the image of `A`. -/
lemma newImage (w : Fin m → K) :
    w ∈ image (augment A b) ↔ ∃ u ∈ image A, ∃ t : K, w = u + t • b := by
  constructor
  · rintro ⟨x, rfl⟩
    -- A column of length `n + 1` consists of a column `v` and a last entry `t`.
    refine ⟨A *ᵥ Fin.init x, ⟨Fin.init x, rfl⟩, x (Fin.last n), ?_⟩
    rw [← augment_mulVec, Fin.snoc_init_self]
    rfl
  · rintro ⟨_, ⟨v, rfl⟩, t, rfl⟩
    exact ⟨Fin.snoc (α := fun _ => K) v t, augment_mulVec A b v t⟩

/-- Step 2: if `Av = b` has a solution, the two images are the same space, so the ranks agree. -/
lemma reached (h : ∃ v, A *ᵥ v = b) : rk (augment A b) = rk A := by
  have hb : b ∈ image A := h
  have same : image (augment A b) = image A := by
    ext w
    rw [newImage]
    constructor
    · rintro ⟨u, hu, t, rfl⟩
      exact add_mem hu (Submodule.smul_mem _ t hb)
    · intro hw
      exact ⟨w, hw, 0, by simp⟩
  rw [rk, same]

/-- Step 3: if `Av = b` has no solution, a basis of the old image together with `b` is a basis of
the new one, so the rank grows by one. -/
lemma notReached (h : ¬ ∃ v, A *ᵥ v = b) : rk (augment A b) = rk A + 1 := by
  have hb : b ∉ image A := h
  -- A basis `u₁, …, u_r` of the image `U` of `A`.
  let u := finBasis K (image A)
  let f : Fin (rk A + 1) → (Fin m → K) :=
    Fin.snoc (α := fun _ => Fin m → K) (fun i => (u i : Fin m → K)) b
  have expand (c : Fin (rk A + 1) → K) :
      ∑ i, c i • f i = ((∑ i, c i.castSucc • u i : image A) : Fin m → K) + c (Fin.last _) • b := by
    rw [Fin.sum_univ_castSucc]
    simp [f]
  -- The vectors `u₁, …, u_r, b` span the new image, by step 1.
  have spans : Submodule.span K (Set.range f) = image (augment A b) := by
    ext w
    rw [Submodule.mem_span_range_iff_exists_fun, newImage]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, Subtype.property _, _, expand c⟩
    · rintro ⟨w, hw, t, rfl⟩
      refine ⟨Fin.snoc (α := fun _ => K) (u.repr ⟨w, hw⟩) t, ?_⟩
      rw [expand]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, u.sum_repr]
  -- They are independent.
  have independent : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [expand] at hc
    -- Otherwise dividing by `t` would put `b` into `U`.
    have t0 : c (Fin.last _) = 0 := by
      by_contra ht
      apply hb
      have e : b = (-(c (Fin.last _))⁻¹) •
          ((∑ i, c i.castSucc • u i : image A) : Fin m → K) := by
        rw [eq_neg_of_add_eq_zero_left hc, smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ ht, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Subtype.property _)
    -- Then the other coefficients vanish, since the `u_i` are independent.
    have rest : ∑ i, c i.castSucc • u i = 0 := by
      apply Subtype.ext
      rw [t0, zero_smul, add_zero] at hc
      exact hc
    intro i
    refine Fin.lastCases t0 (fun j => ?_) i
    exact Fintype.linearIndependent_iff.mp u.linearIndependent (fun j => c j.castSucc) rest j
  rw [rk, ← spans, finrank_span_eq_card independent, Fintype.card_fin]

/-- lin.systems.rank-criterion.proof -/
theorem rankCriterion :
    (rk (augment A b) = rk A ∨ rk (augment A b) = rk A + 1) ∧
    ((∃ v, A *ᵥ v = b) ↔ rk A = rk (augment A b)) := by
  by_cases h : ∃ v, A *ᵥ v = b
  · have e := reached A b h
    exact ⟨Or.inl e, fun _ => e.symm, fun _ => h⟩
  · have e := notReached A b h
    exact ⟨Or.inr e, fun h' => absurd h' h, fun e' => by omega⟩

end Arche.Lessons.LinearSystems.RankCriterion
