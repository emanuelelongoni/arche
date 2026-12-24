import Arche.Lessons.Control.Gramian
/-! # Kalman's rank condition (`ana.control.kalman.proof`) -/
open Matrix NormedSpace MeasureTheory Set Polynomial
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.Kalman
open Shared Gramian
variable {n m : ℕ} {T : ℝ}

/-- The matrix `[A | B]` with the blocks `B, AB, …, Aⁿ⁻¹B`; its columns have the indices `(k, j)`. -/
def K {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin n) (Fin n × Fin m) R := Matrix.of fun i p => (A ^ (p.1 : ℕ) * B) i p.2

/-- The pair `(A,B)` is controllable: `[A | B]` has the rank `n`. By `kalman` this is
controllability in the time `T`, for one or for all `T > 0`. -/
def Controllable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (K A B).rank = n

section field
variable {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin m) F)

/-- `y` is orthogonal to the columns of `[A | B]` exactly if `yᵀAᵏB = 0` for `k < n`. -/
lemma vecMul_K (y : Fin n → F) : y ᵥ* K A B = 0 ↔ ∀ k < n, y ᵥ* (A ^ k * B) = 0 := by
  constructor
  · intro h k hk
    funext j
    exact congrFun h (⟨k, hk⟩, j)
  · intro h
    funext p
    exact congrFun (h p.1 p.1.isLt) p.2

/-- By the theorem of Cayley and Hamilton the higher powers of `A` give nothing new. -/
lemma allPowers {y : Fin n → F} (h : ∀ k < n, y ᵥ* (A ^ k * B) = 0) (k : ℕ) :
    y ᵥ* (A ^ k * B) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim y 0, zero_vecMul]
  · have dl : (X ^ k %ₘ A.charpoly).natDegree < n := by
      have := natDegree_modByMonic_lt (X ^ k) A.charpoly_monic (fun e => by
        have := A.charpoly_natDegree_eq_dim
        rw [e] at this; simp at this; omega)
      simpa [A.charpoly_natDegree_eq_dim] using this
    rw [A.pow_eq_aeval_mod_charpoly k, aeval_eq_sum_range' dl, Matrix.sum_mul, vecMul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Matrix.smul_mul, vecMul_smul, h i (Finset.mem_range.mp hi), smul_zero]

/-- A matrix has the rank `n` exactly if no row vector but `0` is orthogonal to its columns. -/
lemma rank_iff {κ : Type*} [Fintype κ] (M : Matrix (Fin n) κ F) :
    M.rank = n ↔ ∀ y : Fin n → F, y ᵥ* M = 0 → y = 0 := by
  have h : M.rank = n ↔ LinearIndependent F M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.finrank_span_range_row,
      Fintype.card_fin, eq_comm]
  rw [h, ← Matrix.vecMul_injective_iff]
  constructor
  · exact fun inj y hy => inj (by simpa using hy)
  · intro H a b hab
    have := H (a - b) (by simpa [sub_vecMul, sub_eq_zero] using hab)
    exact sub_eq_zero.mp this
end field

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- The linear map `M ↦ yᵀMB`. -/
def row (y : V n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] V m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => y ᵥ* (M * B)
      map_add' := fun M N => by rw [Matrix.add_mul, vecMul_add]
      map_smul' := fun c M => by rw [Matrix.smul_mul, vecMul_smul]; rfl }

/-- If `s ↦ yᵀe^{sA}B` is zero on `[0,T]`, so are all its derivatives at `0`. -/
lemma derivatives (hT : 0 < T) {y : V n} (h : ∀ s ∈ Icc 0 T, y ᵥ* (exp (s • A) * B) = 0) (k : ℕ) :
    y ᵥ* (A ^ k * B) = 0 := by
  have all : ∀ k : ℕ, ∀ s ∈ Icc 0 T, row B y (A ^ k * exp (s • A)) = 0 := by
    intro k
    induction k with
    | zero => intro s hs; rw [pow_zero, one_mul]; exact h s hs
    | succ k ih =>
      intro s hs
      have d : HasDerivWithinAt (fun s : ℝ => row B y (A ^ k * exp (s • A)))
          (row B y (A ^ k * (A * exp (s • A)))) (Icc 0 T) s :=
        ((row B y).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_exp_smul_const' A s).const_mul (A ^ k))).hasDerivWithinAt
      have z : HasDerivWithinAt (fun s : ℝ => row B y (A ^ k * exp (s • A))) 0 (Icc 0 T) s :=
        (hasDerivWithinAt_const s (Icc 0 T) (0 : V m)).congr ih (ih s hs)
      rw [pow_succ, mul_assoc]
      exact (uniqueDiffOn_Icc hT s hs).eq_deriv _ d z
  have := all k 0 (left_mem_Icc.mpr hT.le)
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

/-- Conversely `yᵀe^{sA}B` is the sum of the `sᵏ/k! yᵀAᵏB`. -/
lemma series {y : V n} (h : ∀ k : ℕ, y ᵥ* (A ^ k * B) = 0) (s : ℝ) : y ᵥ* (exp (s • A) * B) = 0 := by
  have e := (row B y).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (s • A))
  have z : ∀ k : ℕ, row B y ((k.factorial : ℝ)⁻¹ • (s • A) ^ k) = 0 := fun k => by
    rw [map_smul, smul_pow, map_smul, show row B y (A ^ k) = 0 from h k, smul_zero, smul_zero]
  simp only [z] at e
  exact e.unique hasSum_zero

lemma v_eq (y : V n) (s : ℝ) : v A B T y s = y ᵥ* (exp ((T - s) • A) * B) := by
  rw [v, ← expT, mulVec_transpose, mulVec_transpose, vecMul_vecMul]

/-- The two spaces have the same orthogonal complement. -/
lemma perp_iff (hT : 0 < T) (y : V n) :
    (∀ c, y ⬝ᵥ W A B T *ᵥ c = 0) ↔ ∀ c, y ⬝ᵥ K A B *ᵥ c = 0 := by
  have toRow : (∀ c, y ⬝ᵥ K A B *ᵥ c = 0) ↔ y ᵥ* K A B = 0 := by
    simp only [dotProduct_mulVec]
    exact ⟨fun h => dotProduct_eq_zero _ h, fun h c => by rw [h, zero_dotProduct]⟩
  rw [toRow, vecMul_K]
  constructor
  · intro h k _
    refine derivatives A B hT (fun s hs => ?_) k
    have := v_zero A B hT (h y) (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    rwa [v_eq, sub_sub_cancel] at this
  · intro h c
    have z := series A B (allPowers A B h)
    -- `W_T y = 0`, and `W_T` is symmetric
    have w : W A B T *ᵥ y = 0 := by
      rw [← L_v A B hT.le]
      simp only [L, v_eq, z, mulVec_zero, intervalIntegral.integral_zero]
    rw [dotProduct_mulVec, ← mulVec_transpose, W_symm, w, zero_dotProduct]

/-- Step 1: the image of `W_T` is the column space of `[A | B]`. -/
lemma sameImage (hT : 0 < T) (b : V n) : (∃ y, W A B T *ᵥ y = b) ↔ ∃ c, K A B *ᵥ c = b := by
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_range_of_perp _ _ fun x hx => (perp_iff A B hT x).mpr hx y
  · rintro ⟨c, rfl⟩
    exact mem_range_of_perp _ _ fun x hx => (perp_iff A B hT x).mp hx c

lemma rank_iff_surjective : (K A B).rank = n ↔ ∀ b, ∃ c, K A B *ᵥ c = b := by
  have h : (K A B).rank = n ↔ LinearMap.range (K A B).mulVecLin = ⊤ := by
    rw [← Matrix.finrank_range_mulVecLin]
    constructor
    · exact fun h => Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℝ).symm)
    · intro h
      rw [h, finrank_top]; simp
  rw [h, LinearMap.range_eq_top]; rfl

/-- `ana.control.kalman.proof`: for every `T > 0` the states that can be reached from `0` form the
column space of `[A | B]`, and the three conditions are equivalent. -/
theorem kalman :
    (∀ T : ℝ, 0 < T → ∀ x₁, (∃ u, Steers A B T u 0 x₁) ↔ ∃ c, K A B *ᵥ c = x₁) ∧
    List.TFAE [∃ T : ℝ, 0 < T ∧ ControllableIn A B T, ∀ T : ℝ, 0 < T → ControllableIn A B T,
      (K A B).rank = n] := by
  -- Step 2
  have key : ∀ T : ℝ, 0 < T → (ControllableIn A B T ↔ (K A B).rank = n) := fun T hT => by
    rw [rank_iff_surjective, controllable_iff_range A B hT]
    exact forall_congr' (sameImage A B hT)
  refine ⟨fun T hT x₁ => ((gramian A B hT).2.2.1 x₁).trans (sameImage A B hT x₁), ?_⟩
  tfae_have 1 → 3 := fun ⟨T, hT, h⟩ => (key T hT).mp h
  tfae_have 3 → 2 := fun h T hT => (key T hT).mpr h
  tfae_have 2 → 1 := fun h => ⟨1, one_pos, h 1 one_pos⟩
  tfae_finish

/-- The form used later: no row vector but `0` is orthogonal to all blocks. -/
lemma controllable_iff_rows :
    Controllable A B ↔ ∀ y : V n, (∀ k < n, y ᵥ* (A ^ k * B) = 0) → y = 0 := by
  rw [Controllable, rank_iff]
  simp only [vecMul_K]

end Arche.Lessons.Control.Kalman
