import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.FallingRanks.Claim2

open Module

/-!
Certificate for the claim `m2` of `dev.lin.rank.products.falling-ranks`, stated in the section
"The ranks of the powers".

The standard vector with the number `i + 1` is `Pi.single i 1`, since `Fin 5` counts from 0.
-/

/-- A linear map loses on a subspace `U` of finite dimension the dimension of `U ⊓ ker f`. -/
theorem finrank_map_add {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U] :
    finrank K (U.map f) + finrank K (U ⊓ LinearMap.ker f : Submodule K V) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  have hk : (LinearMap.ker (f.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker f := by
    ext x
    simp [and_comm]
  rw [LinearMap.range_domRestrict] at h
  rw [← hk, Submodule.finrank_map_subtype_eq]
  exact h

/-- What `A` kills in the image of `B`: `rank (A * B)` and `dim (im B ⊓ ker A)` add up to
`rank B`. -/
theorem rank_mul_add {K m n p : Type*} [Field K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K) :
    (A * B).rank + finrank K
      (LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule K (n → K)) =
      B.rank := by
  rw [← Matrix.finrank_range_mulVecLin B, ← Matrix.finrank_range_mulVecLin (A * B),
    ← finrank_map_add A.mulVecLin (LinearMap.range B.mulVecLin), ← LinearMap.range_comp,
    ← Matrix.mulVecLin_mul]

/-- Frobenius's inequality for the rank of a product. -/
theorem frobenius {K m n p q : Type*} [Field K] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix n p K) (C : Matrix p q K) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * (B * C)).rank := by
  have h1 := rank_mul_add A B
  have h2 := rank_mul_add A (B * C)
  have h3 : finrank K (LinearMap.range (B * C).mulVecLin ⊓ LinearMap.ker A.mulVecLin :
      Submodule K (n → K)) ≤ finrank K
      (LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule K (n → K)) := by
    refine Submodule.finrank_mono (inf_le_inf_right _ ?_)
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  omega

/-- A test for the rank `r` of a matrix with entries that are whole numbers, over every field: it
factors through `r` columns and rows, and some product `L * M * R` is the identity matrix with `r`
rows. -/
theorem rank_cast {K : Type*} [Field K] {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (P R : Matrix (Fin n) (Fin r) ℤ) (Q L : Matrix (Fin r) (Fin n) ℤ)
    (h1 : M = P * Q) (h2 : L * M * R = 1) : (M.map (Int.castRingHom K)).rank = r := by
  apply le_antisymm
  · rw [h1, Matrix.map_mul]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    simp
  · have h3 := congrArg (fun X => (X.map (Int.castRingHom K)).rank) h2
    simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one, Matrix.rank_one,
      Fintype.card_fin] at h3
    calc r = _ := h3.symm
      _ ≤ _ := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- The drops of the ranks of the powers never grow. -/
theorem drops {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K) (k : ℕ) :
    (A ^ (k + 1)).rank + (A ^ (k + 1)).rank ≤ (A ^ k).rank + (A ^ (k + 2)).rank := by
  have h := frobenius A (A ^ k) A
  rwa [← pow_succ', ← pow_succ, ← pow_succ'] at h

/-- The ranks of the powers never increase. -/
theorem rank_succ_le {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (k : ℕ) : (A ^ (k + 1)).rank ≤ (A ^ k).rank := by
  rw [pow_succ]
  exact Matrix.rank_mul_le_left _ _

/-- The matrix that sends `e₁ ↦ e₂ ↦ e₃ ↦ 0` and `e₄ ↦ e₅ ↦ 0`. -/
def twoChains (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0]

/-- The matrix that sends `e₁ ↦ e₂ ↦ e₃ ↦ e₄ ↦ 0` and `e₅ ↦ 0`. -/
def oneChain (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0]

/-- The ranks of the powers of `twoChains`, over every field. -/
theorem twoChains_ranks (K : Type*) [Field K] :
    (twoChains K).rank = 3 ∧ (twoChains K ^ 2).rank = 1 ∧ twoChains K ^ 3 = 0 := by
  have h : twoChains K = (!![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoChains]
  rw [h, ← Matrix.map_pow, ← Matrix.map_pow]
  refine ⟨rank_cast _ !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1]
      !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1; 0, 0, 0]
      !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0]
      !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1] (by decide) (by decide),
    rank_cast _ !![0; 0; 1; 0; 0] !![1; 0; 0; 0; 0] !![1, 0, 0, 0, 0] !![0, 0, 1, 0, 0]
      (by decide) (by decide), ?_⟩
  rw [show (!![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) ℤ) ^ 3 = 0 by decide]
  exact Matrix.map_zero _ (map_zero _)

/-- The ranks of the powers of `oneChain`, over every field. -/
theorem oneChain_ranks (K : Type*) [Field K] :
    (oneChain K).rank = 3 ∧ (oneChain K ^ 2).rank = 2 ∧ (oneChain K ^ 3).rank = 1 ∧
      oneChain K ^ 4 = 0 := by
  have h : oneChain K = (!![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oneChain]
  rw [h, ← Matrix.map_pow, ← Matrix.map_pow, ← Matrix.map_pow]
  refine ⟨rank_cast _ !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]
      !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0]
      !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0]
      !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0] (by decide) (by decide),
    rank_cast _ !![0, 0; 0, 0; 1, 0; 0, 1; 0, 0] !![1, 0; 0, 1; 0, 0; 0, 0; 0, 0]
      !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0] !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0] (by decide) (by decide),
    rank_cast _ !![0; 0; 0; 1; 0] !![1; 0; 0; 0; 0] !![1, 0, 0, 0, 0] !![0, 0, 0, 1, 0]
      (by decide) (by decide), ?_⟩
  rw [show (!![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ) ^ 4 = 0 by decide]
  exact Matrix.map_zero _ (map_zero _)

/-- The claim `m2`, over every field `K`. -/
theorem certificate {K : Type*} [Field K] :
    -- the drops never grow
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (k : ℕ),
      ((A ^ (k + 1)).rank : ℤ) - (A ^ (k + 2)).rank ≤ (A ^ k).rank - (A ^ (k + 1)).rank) ∧
    -- after two equal neighbours the list is constant
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (k : ℕ),
      (A ^ k).rank = (A ^ (k + 1)).rank → ∀ l, k ≤ l → (A ^ l).rank = (A ^ k).rank) ∧
    -- the ranks 5, 3, 2, 0, 0 are impossible
    (¬ ∃ A : Matrix (Fin 5) (Fin 5) K, (A ^ 0).rank = 5 ∧ (A ^ 1).rank = 3 ∧
      (A ^ 2).rank = 2 ∧ (A ^ 3).rank = 0 ∧ (A ^ 4).rank = 0) ∧
    -- the map `e₁ ↦ e₂ ↦ e₃ ↦ 0`, `e₄ ↦ e₅ ↦ 0` has the ranks 5, 3, 1, 0, 0
    (∀ A : Matrix (Fin 5) (Fin 5) K,
      A.mulVec (Pi.single 0 1) = Pi.single 1 1 → A.mulVec (Pi.single 1 1) = Pi.single 2 1 →
      A.mulVec (Pi.single 2 1) = 0 → A.mulVec (Pi.single 3 1) = Pi.single 4 1 →
      A.mulVec (Pi.single 4 1) = 0 →
      (A ^ 0).rank = 5 ∧ (A ^ 1).rank = 3 ∧ (A ^ 2).rank = 1 ∧ (A ^ 3).rank = 0 ∧
        (A ^ 4).rank = 0) ∧
    -- the ranks 5, 3, 2, 1 occur, and then 0
    (∃ A : Matrix (Fin 5) (Fin 5) K, (A ^ 0).rank = 5 ∧ (A ^ 1).rank = 3 ∧
      (A ^ 2).rank = 2 ∧ (A ^ 3).rank = 1 ∧ (A ^ 4).rank = 0) := by
  refine ⟨fun n A k => ?_, fun n A k h l hl => ?_, ?_, fun A h0 h1 h2 h3 h4 => ?_, ?_⟩
  · have h := drops A k
    omega
  · have key : ∀ j, (A ^ (k + j)).rank = (A ^ k).rank ∧
        (A ^ (k + j + 1)).rank = (A ^ k).rank := by
      intro j
      induction j with
      | zero => exact ⟨rfl, h.symm⟩
      | succ j ih =>
        have h5 := drops A (k + j)
        have h6 := rank_succ_le A (k + j + 1)
        refine ⟨ih.2, ?_⟩
        change (A ^ (k + j + 2)).rank = _
        change (A ^ (k + j + 2)).rank ≤ _ at h6
        omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (key j).1
  · rintro ⟨A, -, h1, h2, h3, -⟩
    have h : (A ^ 2).rank + (A ^ 2).rank ≤ (A ^ 1).rank + (A ^ 3).rank := drops A 1
    omega
  · have hA : A = twoChains K := by
      simp only [Matrix.mulVec_single_one] at h0 h1 h2 h3 h4
      ext i j
      fin_cases j
      · exact (congrFun h0 i).trans (by fin_cases i <;> simp [twoChains])
      · exact (congrFun h1 i).trans (by fin_cases i <;> simp [twoChains])
      · exact (congrFun h2 i).trans (by fin_cases i <;> simp [twoChains])
      · exact (congrFun h3 i).trans (by fin_cases i <;> simp [twoChains])
      · exact (congrFun h4 i).trans (by fin_cases i <;> simp [twoChains])
    obtain ⟨r1, r2, r3⟩ := twoChains_ranks K
    rw [hA]
    refine ⟨by simp, by rwa [pow_one], r2, by simp [r3], ?_⟩
    rw [pow_succ, r3, zero_mul, Matrix.rank_zero]
  · obtain ⟨r1, r2, r3, r4⟩ := oneChain_ranks K
    exact ⟨oneChain K, by simp, by rwa [pow_one], r2, r3, by simp [r4]⟩

end Arche.Developments.FallingRanks.Claim2
