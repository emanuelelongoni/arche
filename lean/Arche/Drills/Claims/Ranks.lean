import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the notes of the assignments in `library/inquiries/rank.yaml` assert. -/

namespace Arche.Drills.Claims.Ranks

/-! ### Other rules for the clubs -/

/-- Assignment `clubs`, its note. Among `7` inhabitants there can be `7` clubs with `3` members each, such
that any two different clubs have exactly one common member. -/
theorem seven_clubs : ∃ C : Finset (Finset (Fin 7)), C.card = 7 ∧ (∀ c ∈ C, c.card = 3) ∧
    ∀ c ∈ C, ∀ d ∈ C, c ≠ d → (c ∩ d).card = 1 :=
  ⟨{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}, by decide +kernel⟩

/-! ### Which patterns are simple? -/

section Patterns

variable {K : Type*} [Field K] {m n r : ℕ}

/-- A matrix that is a product through `r` places, and from which the identity matrix with `r` rows can be
made by multiplying on both sides, has rank `r`. -/
theorem rank_eq_of_factors {M : Matrix (Fin m) (Fin n) K} (B : Matrix (Fin m) (Fin r) K)
    (C : Matrix (Fin r) (Fin n) K) (P : Matrix (Fin r) (Fin m) K) (Q : Matrix (Fin n) (Fin r) K)
    (h : M = B * C) (h1 : P * M * Q = 1) : M.rank = r := by
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left B C).trans (by simpa using Matrix.rank_le_card_width B)
  · calc r = (P * M * Q).rank := by rw [h1, Matrix.rank_one, Fintype.card_fin]
      _ ≤ (P * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _

/-- The chessboard with eight rows and columns: `1` where `i + j` is even, and `0` elsewhere. -/
def chessboard : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => if Even ((i : ℕ) + j) then 1 else 0

/-- The pattern with three rows and columns that is white only on the diagonal: `0` on the diagonal and `1`
elsewhere. -/
def offDiagonal (K : Type*) [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Assignment `patterns`, its note, first check. The chessboard has rank `2` over the rational numbers. -/
theorem chessboard_rank : chessboard.rank = 2 := by
  refine rank_eq_of_factors
    (Matrix.of fun i k => if (i : ℕ) % 2 = k then 1 else 0)
    (Matrix.of fun k j => if (j : ℕ) % 2 = k then 1 else 0)
    (Matrix.of fun k i => if (i : ℕ) = k then 1 else 0)
    (Matrix.of fun j k => if (j : ℕ) = k then 1 else 0) ?_ ?_ <;>
  decide +kernel

/-- Assignment `patterns`, its note, second check. The pattern that is white only on the diagonal has rank
`3` over the rational numbers and rank `2` over the field with two elements. -/
theorem offDiagonal_rank :
    (offDiagonal ℚ).rank = 3 ∧ (offDiagonal (ZMod 2)).rank = 2 := by
  constructor
  · have h : (offDiagonal ℚ).det ≠ 0 := by
      simp [offDiagonal, Matrix.det_fin_three]
    simpa using Matrix.rank_of_det_ne_zero h
  · refine rank_eq_of_factors !![1, 0; 0, 1; 1, 1] !![0, 1, 1; 1, 0, 1]
      !![0, 1, 0; 1, 0, 0] !![1, 0; 0, 1; 0, 0] ?_ ?_ <;>
    decide +kernel

end Patterns

/-! ### Which lists of ranks occur? -/

section Chains

variable {K : Type*} [Field K]

/-- In the list of the ranks of `I, A, A ^ 2, …` the drops never grow, for a matrix of any size over any
field. -/
theorem drops_never_grow {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (A ^ (k + 1)).rank + (A ^ (k + 1)).rank ≤ (A ^ k).rank + (A ^ (k + 2)).rank := by
  let f := A.mulVecLin
  let U : ℕ → Submodule K (Fin n → K) := fun k => (A ^ k).mulVecLin.range
  have hmap : ∀ k, (U k).map f = U (k + 1) := fun k => by
    simp only [U, f, pow_succ' A k, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hle : U (k + 1) ≤ U k := by
    simp only [U, pow_succ, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hd : ∀ k, Module.finrank K (U (k + 1)) + Module.finrank K (f.domRestrict (U k)).ker =
      Module.finrank K (U k) := fun k => by
    rw [← hmap, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hk : Module.finrank K (f.domRestrict (U (k + 1))).ker ≤
      Module.finrank K (f.domRestrict (U k)).ker := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (Submodule.inclusion hle).restrict (fun x hx => hx)) ?_
    intro x y h
    ext1
    exact Submodule.inclusion_injective hle (congrArg Subtype.val h)
  have h1 := hd k
  have h2 := hd (k + 1)
  simp only [← Matrix.finrank_range_mulVecLin]
  change Module.finrank K (U (k + 1)) + Module.finrank K (U (k + 1)) ≤
    Module.finrank K (U k) + Module.finrank K (U (k + 2))
  change Module.finrank K (U (k + 2)) + _ = _ at h2
  omega

/-- The matrix that has in row `i` a single `1`, in the column `σ i`, if `s i` is true, and zeros
otherwise. -/
def arrows (K : Type*) [Field K] (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => if σ i = j ∧ s i = true then 1 else 0

/-- Such matrices are multiplied by following the arrows. -/
theorem arrows_mul (σ τ : Equiv.Perm (Fin 4)) (s t : Fin 4 → Bool) :
    arrows K σ s * arrows K τ t = arrows K (τ * σ) fun i => s i && t (σ i) := by
  ext i j
  simp only [arrows, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h1 : s i = true <;> simp [h1]
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The rank of such a matrix is the number of its arrows. -/
theorem arrows_rank (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
    (arrows K σ s).rank = Fintype.card {i // s i = true} := by
  classical
  have h : (arrows K σ s).submatrix (Equiv.refl _) σ =
      Matrix.diagonal fun i => if s i = true then (1 : K) else 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [arrows]
    · simp [arrows, hij]
  rw [← Matrix.rank_submatrix (arrows K σ s) (Equiv.refl _) σ, h, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

/-- The ranks of `I, A, A ^ 2, A ^ 3, A ^ 4`. -/
noncomputable def ranks (A : Matrix (Fin 4) (Fin 4) K) : List ℕ :=
  [(A ^ 0).rank, (A ^ 1).rank, (A ^ 2).rank, (A ^ 3).rank, (A ^ 4).rank]

/-- The five lists. -/
def fiveLists : Finset (List ℕ) :=
  {[4, 0, 0, 0, 0], [4, 1, 0, 0, 0], [4, 2, 0, 0, 0], [4, 2, 1, 0, 0], [4, 3, 2, 1, 0]}

/-- The arrows from `i` to `i + 1` where `s i` is true, and none from the last place: the fourth power is
zero, and the ranks of the powers count the paths of each length. -/
theorem arrows_ranks (s : Fin 4 → Bool) (h3 : s 3 = false) :
    arrows K (finRotate 4) s ^ 4 = 0 ∧ ranks (arrows K (finRotate 4) s) =
      [4, Fintype.card {i // s i = true},
        Fintype.card {i // (s i && s (finRotate 4 i)) = true},
        Fintype.card {i // (s i && (s (finRotate 4 i) && s (finRotate 4 (finRotate 4 i)))) = true},
        0] := by
  set A := arrows K (finRotate 4) s with hA
  have p2 : A ^ 2 = _ := (pow_two A).trans (arrows_mul _ _ _ _)
  have p3 : A ^ 3 = _ := (pow_succ' A 2).trans ((congrArg (A * ·) p2).trans (arrows_mul _ _ _ _))
  have p4 : A ^ 4 = _ := (pow_succ' A 3).trans ((congrArg (A * ·) p3).trans (arrows_mul _ _ _ _))
  have h4 : A ^ 4 = 0 := by
    rw [p4]
    ext i j
    fin_cases i <;> simp [arrows, h3]
  refine ⟨h4, ?_⟩
  rw [ranks, h4, p2, p3, pow_zero, pow_one, hA, arrows_rank, arrows_rank, arrows_rank,
    Matrix.rank_one, Matrix.rank_zero, Fintype.card_fin]

/-- Assignment `chains`, its note. Over every field, the lists of the ranks of `I, A, A ^ 2, A ^ 3, A ^ 4`
for the matrices `A` with four rows and columns and `A ^ 4 = 0` are exactly the lists in `fiveLists`, and
these are `5` different lists. -/
theorem four_rows (K : Type*) [Field K] :
    {l | ∃ A : Matrix (Fin 4) (Fin 4) K, A ^ 4 = 0 ∧ ranks A = l} = (fiveLists : Set (List ℕ)) ∧
      {l | ∃ A : Matrix (Fin 4) (Fin 4) K, A ^ 4 = 0 ∧ ranks A = l}.ncard = 5 := by
  have h : {l | ∃ A : Matrix (Fin 4) (Fin 4) K, A ^ 4 = 0 ∧ ranks A = l} =
      (fiveLists : Set (List ℕ)) := by
    ext l
    constructor
    · rintro ⟨A, h4, rfl⟩
      have r0 : (A ^ 0).rank = 4 := by simp
      have r4 : (A ^ 4).rank = 0 := by rw [h4, Matrix.rank_zero]
      have d0 := drops_never_grow A 0
      have d1 := drops_never_grow A 1
      have d2 := drops_never_grow A 2
      simp only [Nat.reduceAdd] at d0 d1 d2
      simp only [fiveLists, ranks, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, List.cons.injEq, and_true]
      omega
    · intro hl
      have key : ∀ l ∈ fiveLists, ∃ s : Fin 4 → Bool, s 3 = false ∧
          [4, Fintype.card {i // s i = true},
            Fintype.card {i // (s i && s (finRotate 4 i)) = true},
            Fintype.card {i // (s i && (s (finRotate 4 i) &&
              s (finRotate 4 (finRotate 4 i)))) = true}, 0] = l := by
        decide +kernel
      obtain ⟨s, h3, hs⟩ := key l hl
      obtain ⟨h4, hr⟩ := arrows_ranks (K := K) s h3
      exact ⟨_, h4, hr.trans hs⟩
  refine ⟨h, ?_⟩
  rw [h, Set.ncard_coe_finset]
  decide

end Chains

end Arche.Drills.Claims.Ranks
