import Arche.Lessons.Exterior.Exchange
import Arche.Lessons.First.L2Invariant.Multiplicity

/-! Eigenvalues and eigenspaces of three matrices and operators. -/

open Module Polynomial Matrix
namespace Arche.Lessons.First.L2Invariant.Matrices
open Multiplicity

/-! ### lin.invariant.eg-two-lines -/

section TwoLines
variable {K : Type*} [Field K]

/-- The matrix with the rows `(4,1)` and `(2,3)`. -/
def A (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![4, 1; 2, 3]

theorem charpoly_A : (A K).charpoly = X ^ 2 - 7 * X + 10 := by
  rw [Matrix.charpoly_fin_two, A, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  rw [show (4 + 3 : K) = 7 by norm_num, show (4 * 3 - 1 * 2 : K) = 10 by norm_num]
  rfl

theorem apply_u : A K *ᵥ ![1, 1] = (5 : K) • ![1, 1] := by
  ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]

theorem apply_w : A K *ᵥ ![1, -2] = (2 : K) • ![1, -2] := by
  ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]

/-- `L` is a line that the matrix `M` maps into itself. -/
def InvariantLine (M : Matrix (Fin 2) (Fin 2) K) (L : Submodule K (Fin 2 → K)) : Prop :=
  finrank K L = 1 ∧ ∀ v ∈ L, M *ᵥ v ∈ L

/-- A line is invariant exactly when it is spanned by an eigenvector. -/
theorem line_iff (M : Matrix (Fin 2) (Fin 2) K) (L : Submodule K (Fin 2 → K)) :
    InvariantLine M L ↔ ∃ v ≠ 0, (∃ c : K, M *ᵥ v = c • v) ∧ L = K ∙ v := by
  constructor
  · rintro ⟨one, keep⟩
    obtain ⟨⟨v, hv⟩, ne, all⟩ := finrank_eq_one_iff'.mp one
    have span : L = K ∙ v := by
      refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      obtain ⟨c, hc⟩ := all ⟨x, hx⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    obtain ⟨c, hc⟩ := all ⟨M *ᵥ v, keep v hv⟩
    exact ⟨v, fun h => ne (Subtype.ext h), ⟨c, (congrArg Subtype.val hc).symm⟩, span⟩
  · rintro ⟨v, ne, ⟨c, hc⟩, rfl⟩
    refine ⟨finrank_span_singleton ne, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mulVec_smul, hc, smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem coordinates {v : Fin 2 → K} {c : K} (h : A K *ᵥ v = c • v) :
    4 * v 0 + v 1 = c * v 0 ∧ 2 * v 0 + 3 * v 1 = c * v 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [A, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, of_apply,
    cons_val_zero, cons_val_one, one_mul] at h0 h1
  exact ⟨h0, h1⟩

/-- The roots `5` and `2` are the only possible eigenvalues. -/
theorem five_or_two {v : Fin 2 → K} (ne : v ≠ 0) {c : K} (h : A K *ᵥ v = c • v) :
    c = 5 ∨ c = 2 := by
  obtain ⟨h0, h1⟩ := coordinates h
  have a : (c - 5) * (c - 2) * v 0 = 0 := by linear_combination (3 - c) * h0 - h1
  have b : (c - 5) * (c - 2) * v 1 = 0 := by linear_combination (4 - c) * h1 - 2 * h0
  have zero : (c - 5) * (c - 2) = 0 := by
    by_contra hc
    refine ne (funext fun i => ?_)
    fin_cases i
    · exact (mul_eq_zero.mp a).resolve_left hc
    · exact (mul_eq_zero.mp b).resolve_left hc
  exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp sub_eq_zero.mp

theorem u_ne : (![1, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
theorem w_ne : (![1, -2] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

theorem span_eq {v x : Fin 2 → K} (ne : v ≠ 0) (c : K) (h : v = c • x) : K ∙ v = K ∙ x := by
  have hc : c ≠ 0 := by rintro rfl; exact ne (by simpa using h)
  rw [h, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- The invariant lines, over any field: those of `(1,1)` and `(1,-2)`. -/
theorem lines (L : Submodule K (Fin 2 → K)) :
    InvariantLine (A K) L ↔ L = K ∙ ![1, 1] ∨ L = K ∙ ![1, -2] := by
  rw [line_iff]
  constructor
  · rintro ⟨v, ne, ⟨c, hc⟩, rfl⟩
    obtain ⟨h0, h1⟩ := coordinates hc
    rcases five_or_two ne hc with rfl | rfl
    · refine Or.inl (span_eq ne (v 0) (funext fun i => ?_))
      fin_cases i
      · simp
      · simpa using (by linear_combination h0 : v 1 = v 0)
    · refine Or.inr (span_eq ne (v 0) (funext fun i => ?_))
      fin_cases i
      · simp
      · simpa using (by linear_combination h0 : v 1 = -(v 0 * 2))
  · rintro (rfl | rfl)
    · exact ⟨_, u_ne, ⟨5, apply_u⟩, rfl⟩
    · exact ⟨_, w_ne, ⟨2, apply_w⟩, rfl⟩

theorem pow_apply {v : Fin 2 → K} {c : K} (h : A K *ᵥ v = c • v) (k : ℕ) :
    A K ^ k *ᵥ v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

theorem split_first : (![1, 0] : Fin 2 → ℚ) = (2 / 3 : ℚ) • ![1, 1] + (1 / 3 : ℚ) • ![1, -2] := by
  ext i; fin_cases i <;> norm_num

theorem split_second : (![0, 1] : Fin 2 → ℚ) = (1 / 3 : ℚ) • ![1, 1] - (1 / 3 : ℚ) • ![1, -2] := by
  ext i; fin_cases i <;> norm_num

/-- All powers: the columns are the images of `(1,0)` and `(0,1)`, split along the eigenvectors. -/
theorem powers (k : ℕ) : A ℚ ^ k =
    (1 / 3 : ℚ) • !![2 * 5 ^ k + 2 ^ k, 5 ^ k - 2 ^ k; 2 * 5 ^ k - 2 * 2 ^ k, 5 ^ k + 2 * 2 ^ k] := by
  have first : A ℚ ^ k *ᵥ ![1, 0] =
      (2 / 3 : ℚ) • (5 : ℚ) ^ k • ![1, 1] + (1 / 3 : ℚ) • (2 : ℚ) ^ k • ![1, -2] := by
    rw [split_first, mulVec_add, mulVec_smul, mulVec_smul, pow_apply apply_u, pow_apply apply_w]
  have second : A ℚ ^ k *ᵥ ![0, 1] =
      (1 / 3 : ℚ) • (5 : ℚ) ^ k • ![1, 1] - (1 / 3 : ℚ) • (2 : ℚ) ^ k • ![1, -2] := by
    rw [split_second, mulVec_sub, mulVec_smul, mulVec_smul, pow_apply apply_u, pow_apply apply_w]
  ext i j
  have f := congrFun first i
  have s := congrFun second i
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at f s
  fin_cases j
  · fin_cases i <;> simp at f ⊢ <;> rw [f] <;> ring
  · fin_cases i <;> simp at s ⊢ <;> rw [s] <;> ring

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem charpoly_three : (A (ZMod 3)).charpoly = (X - C 2) ^ 2 := by
  rw [charpoly_A]
  have three : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 3 →+* (ZMod 3)[X])]
    exact (congrArg C (by decide : (OfNat.ofNat 3 : ZMod 3) = 0)).trans C_0
  rw [show (C 2 : (ZMod 3)[X]) = 2 from map_ofNat C 2]
  linear_combination (2 - X) * three

theorem kernel_three : LinearMap.ker (A (ZMod 3) - (2 : ZMod 3) • 1).mulVecLin =
    (ZMod 3) ∙ ![1, 1] := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
  have : ∀ v : Fin 2 → ZMod 3, (A (ZMod 3) - (2 : ZMod 3) • 1) *ᵥ v = 0 ↔
      ∃ a : ZMod 3, a • ![1, 1] = v := by decide
  exact this v

theorem eigenspace_three : End.eigenspace (A (ZMod 3)).mulVecLin 2 = (ZMod 3) ∙ ![1, 1] := by
  rw [← kernel_three]
  ext v
  rw [End.mem_eigenspace_iff, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, sub_mulVec,
    smul_mulVec, one_mulVec, sub_eq_zero]

theorem lists_three : Lists (A (ZMod 3)).mulVecLin ![(2 : ZMod 3)] where
  injective := Function.injective_of_subsingleton _
  all μ := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, charpoly_three]
    simp [IsRoot, sub_eq_zero, eq_comm (a := (2 : ZMod 3))]

/-- lin.invariant.eg-two-lines. -/
theorem twoLines :
    -- the polynomial
    ((A ℚ).trace = 7 ∧ (A ℚ).det = 10 ∧ (A ℚ).charpoly = X ^ 2 - 7 * X + 10 ∧
      (A ℚ).charpoly = (X - 5) * (X - 2)) ∧
    -- the two lines
    (A ℚ *ᵥ ![1, 1] = ![5, 5] ∧ A ℚ *ᵥ ![1, -2] = ![2, -4] ∧
      End.HasEigenvector (A ℚ).mulVecLin 5 ![1, 1] ∧ End.HasEigenvector (A ℚ).mulVecLin 2 ![1, -2] ∧
      (∃ b : Basis (Fin 2) ℚ (Fin 2 → ℚ), b 0 = ![1, 1] ∧ b 1 = ![1, -2]) ∧
      (∀ L, InvariantLine (A ℚ) L ↔ L = ℚ ∙ ![1, 1] ∨ L = ℚ ∙ ![1, -2]) ∧
      (ℚ ∙ (![1, 1] : Fin 2 → ℚ)) ≠ ℚ ∙ ![1, -2]) ∧
    -- all powers
    ((![1, 0] : Fin 2 → ℚ) = (2 / 3 : ℚ) • ![1, 1] + (1 / 3 : ℚ) • ![1, -2] ∧
      (![0, 1] : Fin 2 → ℚ) = (1 / 3 : ℚ) • ![1, 1] - (1 / 3 : ℚ) • ![1, -2] ∧
      (∀ k : ℕ, A ℚ ^ k *ᵥ ![1, 1] = (5 : ℚ) ^ k • ![1, 1] ∧
        A ℚ ^ k *ᵥ ![1, -2] = (2 : ℚ) ^ k • ![1, -2]) ∧
      (∀ k : ℕ, A ℚ ^ k = (1 / 3 : ℚ) •
        !![2 * 5 ^ k + 2 ^ k, 5 ^ k - 2 ^ k; 2 * 5 ^ k - 2 * 2 ^ k, 5 ^ k + 2 * 2 ^ k]) ∧
      (1 / 3 : ℚ) • !![2 * 5 ^ 1 + 2 ^ 1, 5 ^ 1 - 2 ^ 1; 2 * 5 ^ 1 - 2 * 2 ^ 1, 5 ^ 1 + 2 * 2 ^ 1] =
        A ℚ) ∧
    -- modulo 3
    ((5 : ZMod 3) = 2 ∧ (A (ZMod 3)).charpoly = (X - 2) ^ 2 ∧
      A (ZMod 3) - (2 : ZMod 3) • 1 = !![2, 1; 2, 1] ∧ A (ZMod 3) - (2 : ZMod 3) • 1 ≠ 0 ∧
      LinearMap.ker (A (ZMod 3) - (2 : ZMod 3) • 1).mulVecLin = (ZMod 3) ∙ ![1, 1] ∧
      (![1, 1] : Fin 2 → ZMod 3) = ![1, -2] ∧
      (∀ L, InvariantLine (A (ZMod 3)) L ↔ L = (ZMod 3) ∙ ![1, 1]) ∧
      (A (ZMod 3)).charpoly.rootMultiplicity 2 = 2 ∧
      finrank (ZMod 3) (End.eigenspace (A (ZMod 3)).mulVecLin 2) = 1 ∧
      ¬ HasEigenbasis (A (ZMod 3)).mulVecLin ∧ (3 : ZMod 3) = 0) := by
  have uw : (![1, 1] : Fin 2 → ZMod 3) = ![1, -2] := by decide
  have one : finrank (ZMod 3) (End.eigenspace (A (ZMod 3)).mulVecLin 2) = 1 := by
    rw [eigenspace_three]; exact finrank_span_singleton u_ne
  have eu : End.HasEigenvector (A ℚ).mulVecLin 5 ![1, 1] :=
    ⟨End.mem_eigenspace_iff.mpr (by rw [mulVecLin_apply]; exact apply_u), u_ne⟩
  have ew : End.HasEigenvector (A ℚ).mulVecLin 2 ![1, -2] :=
    ⟨End.mem_eigenspace_iff.mpr (by rw [mulVecLin_apply]; exact apply_w), w_ne⟩
  refine ⟨⟨?_, ?_, charpoly_A, ?_⟩, ⟨?_, ?_, eu, ew, ?_, lines, ?_⟩,
    ⟨split_first, split_second, fun k => ⟨pow_apply apply_u k, pow_apply apply_w k⟩, powers, ?_⟩,
    ⟨by decide, ?_, by decide, by decide, kernel_three, uw, fun L => ?_, ?_, one, ?_, by decide⟩⟩
  · norm_num [A, trace_fin_two_of]
  · norm_num [A, det_fin_two_of]
  · rw [charpoly_A]; ring
  · rw [apply_u]; ext i; fin_cases i <;> norm_num
  · rw [apply_w]; ext i; fin_cases i <;> norm_num
  · have independent : LinearIndependent ℚ ![(![1, 1] : Fin 2 → ℚ), ![1, -2]] :=
      End.eigenvectors_linearIndependent' (A ℚ).mulVecLin ![5, 2]
        (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) _
        (by intro i; fin_cases i; exacts [eu, ew])
    exact ⟨basisOfLinearIndependentOfCardEqFinrank independent (by simp), by simp, by simp⟩
  · intro same
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (same ▸ Submodule.mem_span_singleton_self (![1, 1] : Fin 2 → ℚ))
    have h0 : c * 1 = 1 := congrFun hc 0
    have h1 : c * -2 = 1 := congrFun hc 1
    linarith
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [charpoly_three]; rfl
  · rw [lines, ← uw, or_self]
  · rw [charpoly_three, rootMultiplicity_X_sub_C_pow]
  · rw [basis_iff _ lists_three]
    rw [Fin.sum_univ_one]
    change finrank (ZMod 3) (End.eigenspace (A (ZMod 3)).mulVecLin 2) ≠ _
    rw [one, finrank_fin_fun]
    decide

end TwoLines

/-! ### x.lin.invariant.all-ones.solution -/

section AllOnes
variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix in which every entry is one. -/
def J (n : ℕ) (K : Type*) [Field K] : Matrix (Fin n) (Fin n) K := Matrix.of fun _ _ => 1

/-- The sum of the entries, as a linear map. -/
def s (n : ℕ) (K : Type*) [Field K] : (Fin n → K) →ₗ[K] K := ∑ i, LinearMap.proj i

theorem s_apply (x : Fin n → K) : s n K x = ∑ i, x i := by simp [s]

/-- `Jx = s(x) u`. -/
theorem J_apply (x : Fin n → K) : J n K *ᵥ x = s n K x • 1 := by
  ext i
  simp [J, mulVec, dotProduct, s_apply]

theorem mem_eigenspace {μ : K} {x : Fin n → K} :
    x ∈ End.eigenspace (J n K).mulVecLin μ ↔ s n K x • 1 = μ • x := by
  rw [End.mem_eigenspace_iff, mulVecLin_apply, J_apply]

/-- Step 1: the solutions of `s(x) = 0`. -/
theorem finrank_zero (hn : 2 ≤ n) : finrank K (End.eigenspace (J n K).mulVecLin 0) = n - 1 := by
  have kernel : End.eigenspace (J n K).mulVecLin 0 = LinearMap.ker (s n K) := by
    ext x
    rw [mem_eigenspace, zero_smul, LinearMap.mem_ker]
    constructor
    · intro h
      simpa using congrFun h ⟨0, by omega⟩
    · intro h
      rw [h, zero_smul]
  have onto : LinearMap.range (s n K) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun a => ⟨Pi.single ⟨0, by omega⟩ a, ?_⟩
    simp [s_apply]
  have sum := (s n K).finrank_range_add_finrank_ker
  rw [onto, finrank_top, finrank_self, finrank_fin_fun] at sum
  rw [kernel]
  omega

theorem ones_ne (hn : 2 ≤ n) : (1 : Fin n → K) ≠ 0 :=
  fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)

/-- Step 1: an eigenvector for `μ ≠ 0` is a multiple of `u`, and `μ = n`. -/
theorem nonzero {μ : K} (hμ : μ ≠ 0) {x : Fin n → K} (hx : x ≠ 0)
    (h : x ∈ End.eigenspace (J n K).mulVecLin μ) : x = (μ⁻¹ * s n K x) • 1 ∧ μ = n := by
  rw [mem_eigenspace] at h
  have multiple : x = (μ⁻¹ * s n K x) • 1 := by rw [mul_smul, h, inv_smul_smul₀ hμ]
  have value : s n K x ≠ 0 := fun zero => hx (by rw [multiple, zero, mul_zero, zero_smul])
  refine ⟨multiple, ?_⟩
  -- apply `J` to the multiple of `u`
  have sum : s n K x = μ⁻¹ * s n K x * n := by
    conv_lhs => rw [multiple]
    rw [map_smul, s_apply (1 : Fin n → K)]
    simp
  field_simp at sum
  exact sum

theorem eigenspace_n (hK : (n : K) ≠ 0) : End.eigenspace (J n K).mulVecLin (n : K) = K ∙ 1 := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, zero_smul]⟩
    · exact ⟨_, (nonzero hK hx h).1.symm⟩
  · rintro ⟨a, rfl⟩
    refine Submodule.smul_mem _ _ (mem_eigenspace.mpr ?_)
    simp [s_apply]

theorem eigenvalue_zero (hn : 2 ≤ n) : End.HasEigenvalue (J n K).mulVecLin 0 :=
  Submodule.one_le_finrank_iff.mp (by rw [finrank_zero hn]; omega)

theorem eigenvalue_n (hn : 2 ≤ n) (hK : (n : K) ≠ 0) : End.HasEigenvalue (J n K).mulVecLin (n : K) :=
  End.hasEigenvalue_of_hasEigenvector
    ⟨(eigenspace_n hK).ge (Submodule.mem_span_singleton_self 1), ones_ne hn⟩

theorem eigenvalues (hn : 2 ≤ n) (μ : K) :
    End.HasEigenvalue (J n K).mulVecLin μ ↔ μ = 0 ∨ (n : K) ≠ 0 ∧ μ = n := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    by_cases hμ : μ = 0
    · exact Or.inl hμ
    · have value := (nonzero hμ hx.2 hx.1).2
      exact Or.inr ⟨value ▸ hμ, value⟩
  · rintro (rfl | ⟨hK, rfl⟩)
    exacts [eigenvalue_zero hn, eigenvalue_n hn hK]

/-- Step 2: the dimensions add up to `n` exactly when `n ≠ 0` in `K`. -/
theorem eigenbasis_J (hn : 2 ≤ n) : HasEigenbasis (J n K).mulVecLin ↔ (n : K) ≠ 0 := by
  by_cases hK : (n : K) = 0
  · have lists : Lists (J n K).mulVecLin ![(0 : K)] :=
      ⟨Function.injective_of_subsingleton _, fun μ => by simp [eigenvalues hn, hK, eq_comm]⟩
    rw [basis_iff _ lists]
    rw [Fin.sum_univ_one]
    change finrank K (End.eigenspace (J n K).mulVecLin 0) = _ ↔ _
    simp only [finrank_zero hn, finrank_fin_fun, hK, ne_eq, not_true, iff_false]
    omega
  · have lists : Lists (J n K).mulVecLin ![(0 : K), n] := by
      refine ⟨?_, fun μ => by simp [eigenvalues hn, hK, eq_comm, Fin.exists_fin_two]⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hK, eq_comm]
    rw [basis_iff _ lists]
    rw [Fin.sum_univ_two]
    change finrank K (End.eigenspace (J n K).mulVecLin 0) +
      finrank K (End.eigenspace (J n K).mulVecLin (n : K)) = _ ↔ _
    rw [finrank_zero hn, eigenspace_n hK, finrank_span_singleton (ones_ne hn), finrank_fin_fun,
      iff_true_right hK]
    omega

/-- Step 3, by the change of rank one. -/
theorem det_J (hn : 2 ≤ n) (a b : K) :
    (a • (1 : Matrix (Fin n) (Fin n) K) + b • J n K).det = a ^ (n - 1) * (a + n * b) := by
  have product : b • J n K = vecMulVec (b • 1) 1 := by
    ext i j
    simp [J, vecMulVec]
  have adj : (a • (1 : Matrix (Fin n) (Fin n) K)).adjugate = a ^ (n - 1) • 1 := by
    rw [adjugate_smul, adjugate_one, Fintype.card_fin]
  rw [product, Exterior.Exchange.rankOne, adj, det_smul, det_one, Fintype.card_fin]
  have expand : (1 : Fin n → K) ⬝ᵥ ((a ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ (b • 1)) =
      n * a ^ (n - 1) * b := by
    rw [smul_mulVec, one_mulVec]
    simp [dotProduct, mul_assoc]
  rw [expand]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- x.lin.invariant.all-ones.solution. Parts (a), (b) and (c) in this order. -/
theorem allOnes (hn : 2 ≤ n) :
    ((∀ μ : K, End.HasEigenvalue (J n K).mulVecLin μ ↔ μ = 0 ∨ (n : K) ≠ 0 ∧ μ = n) ∧
      finrank K (End.eigenspace (J n K).mulVecLin 0) = n - 1 ∧
      ((n : K) ≠ 0 → End.eigenspace (J n K).mulVecLin (n : K) = K ∙ 1 ∧
        finrank K (End.eigenspace (J n K).mulVecLin (n : K)) = 1)) ∧
    ((HasEigenbasis (J n K).mulVecLin ↔ (n : K) ≠ 0) ∧
      (HasEigenbasis (J n K).mulVecLin ↔ ¬ ringChar K ∣ n)) ∧
    (∀ a b : K, (a • (1 : Matrix (Fin n) (Fin n) K) + b • J n K).det =
      a ^ (n - 1) * (a + n * b)) := by
  refine ⟨⟨eigenvalues hn, finrank_zero hn, fun hK => ⟨eigenspace_n hK, ?_⟩⟩,
    ⟨eigenbasis_J hn, ?_⟩, det_J hn⟩
  · rw [eigenspace_n hK, finrank_span_singleton (ones_ne hn)]
  · rw [eigenbasis_J hn, ne_eq, ringChar.spec]

end AllOnes

/-! ### x.lin.invariant.transpose.solution -/

section Transpose
variable {K : Type*} [Field K] {n : ℕ}

/-- Transposing, as an operator on the square matrices. -/
def T (n : ℕ) (K : Type*) [Field K] : End K (Matrix (Fin n) (Fin n) K) where
  toFun X := Xᵀ
  map_add' := transpose_add
  map_smul' := transpose_smul

theorem mem_T {μ : K} {X : Matrix (Fin n) (Fin n) K} :
    X ∈ End.eigenspace (T n K) μ ↔ Xᵀ = μ • X := End.mem_eigenspace_iff

/-- Step 1. -/
theorem one_or_neg {μ : K} (h : End.HasEigenvalue (T n K) μ) : μ = 1 ∨ μ = -1 := by
  obtain ⟨X, hX, ne⟩ := h.exists_hasEigenvector
  have once := mem_T.mp hX
  have twice : X = (μ * μ) • X := by
    conv_lhs => rw [← transpose_transpose X, once, transpose_smul, once, smul_smul]
  have square : (μ - 1) * (μ + 1) = 0 := by
    have : (μ * μ - 1) • X = 0 := by rw [sub_smul, one_smul, ← twice, sub_self]
    linear_combination (smul_eq_zero.mp this).resolve_right ne
  exact (mul_eq_zero.mp square).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

/-- Step 2, `μ = 1`: the entries on and above the diagonal can be chosen. -/
def symmetric (n : ℕ) (K : Type*) [Field K] :
    End.eigenspace (T n K) 1 ≃ₗ[K] ({p : Fin n × Fin n // p.1 ≤ p.2} → K) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i ≤ j then f ⟨(i, j), h⟩ else
      f ⟨(j, i), (not_le.mp h).le⟩, by
    rw [mem_T, one_smul]
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, not_le.mpr h]
    · simp
    · simp [h.le, not_le.mpr h]⟩
  left_inv X := by
    ext i j
    have sym : X.1 j i = X.1 i j := by
      simpa using congrFun (congrFun (mem_T.mp X.2) i) j
    by_cases h : i ≤ j <;> simp [h, sym]
  right_inv f := by
    ext p
    simp [p.2]

/-- Step 2, `μ = -1`: the diagonal is zero, and the entries above it can be chosen. -/
def antisymmetric (n : ℕ) (K : Type*) [Field K] (two : (1 + 1 : K) ≠ 0) :
    End.eigenspace (T n K) (-1) ≃ₗ[K] ({p : Fin n × Fin n // p.1 < p.2} → K) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
      if h : j < i then -f ⟨(j, i), h⟩ else 0, by
    rw [mem_T]
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]⟩
  left_inv X := by
    have anti (i j) : X.1 j i = -X.1 i j := by
      simpa using congrFun (congrFun (mem_T.mp X.2) i) j
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · have zero : (1 + 1) * X.1 i i = 0 := by linear_combination anti i i
      simp [(mul_eq_zero.mp zero).resolve_left two]
    · simp [h, h.not_gt, anti i j]
  right_inv f := by
    ext p
    simp [p.2]

/-- The number of places above the diagonal. -/
theorem card_above (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have rows : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = ∑ j : Fin n, (j : ℕ) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, ← Fin.card_Iio j]
    congr 1
    ext i; simp
  rw [rows, Fin.sum_univ_eq_sum_range fun j => j, Finset.sum_range_id]

theorem double (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

theorem halves (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have h := double n
  have : n * (n + 1) = n * (n - 1) + 2 * n := by cases n <;> simp; ring
  omega

theorem square (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
  have h := double n
  have : n * n = n * (n - 1) + n := by cases n <;> simp; ring
  rw [halves]
  omega

theorem card_on (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  have split : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} =
      ∑ j : Fin n, ((j : ℕ) + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, ← Fin.card_Iic j]
    congr 1
    ext i; simp
  rw [split, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range fun j => j, Finset.sum_range_id,
    halves]
  simp

theorem finrank_symmetric : finrank K (End.eigenspace (T n K) 1) = n * (n + 1) / 2 := by
  rw [(symmetric n K).finrank_eq, finrank_fintype_fun_eq_card, card_on]

theorem finrank_antisymmetric (two : (1 + 1 : K) ≠ 0) :
    finrank K (End.eigenspace (T n K) (-1)) = n * (n - 1) / 2 := by
  rw [(antisymmetric n K two).finrank_eq, finrank_fintype_fun_eq_card, card_above]

/-- Both numbers are positive. -/
theorem positive (hn : 2 ≤ n) : 1 ≤ n * (n - 1) / 2 ∧ 1 ≤ n * (n + 1) / 2 := by
  have h := double n
  have : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  rw [halves]
  omega

theorem eigenvalue_one (hn : 2 ≤ n) : End.HasEigenvalue (T n K) 1 :=
  Submodule.one_le_finrank_iff.mp ((positive hn).2.trans_eq finrank_symmetric.symm)

theorem finrank_all : finrank K (Matrix (Fin n) (Fin n) K) = n * n := by
  rw [finrank_matrix]; simp

/-- Step 2. -/
theorem differ (hn : 2 ≤ n) (two : (1 + 1 : K) ≠ 0) :
    (∀ μ, End.HasEigenvalue (T n K) μ ↔ μ = 1 ∨ μ = -1) ∧ HasEigenbasis (T n K) := by
  have values : ∀ μ, End.HasEigenvalue (T n K) μ ↔ μ = 1 ∨ μ = -1 := by
    refine fun μ => ⟨one_or_neg, ?_⟩
    rintro (rfl | rfl)
    · exact eigenvalue_one hn
    · exact Submodule.one_le_finrank_iff.mp ((positive hn).1.trans_eq (finrank_antisymmetric two).symm)
  have ne : (1 : K) ≠ -1 := fun h => two (by linear_combination h)
  have lists : Lists (T n K) ![1, -1] := by
    refine ⟨?_, fun μ => by simp [values, eq_comm, Fin.exists_fin_two]⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne, ne.symm]
  refine ⟨values, (basis_iff _ lists).mpr ?_⟩
  rw [Fin.sum_univ_two]
  change finrank K (End.eigenspace (T n K) 1) + finrank K (End.eigenspace (T n K) (-1)) = _
  rw [finrank_symmetric, finrank_antisymmetric two, finrank_all, square]

/-- Step 3. -/
theorem agree (hn : 2 ≤ n) (two : (1 + 1 : K) = 0) :
    (∀ μ, End.HasEigenvalue (T n K) μ ↔ μ = 1) ∧ ¬ HasEigenbasis (T n K) := by
  have same : (-1 : K) = 1 := by linear_combination -two
  have values : ∀ μ, End.HasEigenvalue (T n K) μ ↔ μ = 1 :=
    fun μ => ⟨fun h => (one_or_neg h).elim id fun h => h.trans same, fun h => h ▸ eigenvalue_one hn⟩
  have lists : Lists (T n K) ![1] :=
    ⟨Function.injective_of_subsingleton _, fun μ => by simp [values, eq_comm]⟩
  refine ⟨values, fun h => ?_⟩
  have sum := (basis_iff _ lists).mp h
  rw [Fin.sum_univ_one] at sum
  change finrank K (End.eigenspace (T n K) 1) = _ at sum
  rw [finrank_symmetric, finrank_all] at sum
  have := square n
  have := (positive hn).1
  omega

/-- Step 4: exchange `(i,j)` with `(j,i)` for the pairs in `S`. -/
def exchange (S : List (Fin n × Fin n)) : Equiv.Perm (Fin n × Fin n) :=
  (S.map fun p => Equiv.swap p p.swap).prod

theorem exchange_apply (S : List (Fin n × Fin n)) (distinct : S.Nodup) (above : ∀ p ∈ S, p.1 < p.2)
    (q : Fin n × Fin n) : exchange S q = if q ∈ S ∨ q.swap ∈ S then q.swap else q := by
  induction S with
  | nil => simp [exchange]
  | cons p S ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.mp distinct
    have hp := above p List.mem_cons_self
    have rest := fun r hr => above r (List.mem_cons_of_mem p hr)
    have new' : p.swap ∉ S := fun h => (rest _ h).not_gt hp
    have step : exchange (p :: S) q = Equiv.swap p p.swap (exchange S q) := by simp [exchange]
    rw [step, ih distinct rest]
    by_cases h1 : q = p
    · subst h1; simp [new, new']
    by_cases h2 : q = p.swap
    · subst h2; simp [new, new']
    have h2' : q.swap ≠ p := fun h => h2 (by rw [← h, Prod.swap_swap])
    have h1' : q.swap ≠ p.swap := fun h => h1 (Prod.swap_injective h)
    simp only [List.mem_cons, h1, h2', false_or]
    split_ifs
    · exact Equiv.swap_apply_of_ne_of_ne h2' h1'
    · exact Equiv.swap_apply_of_ne_of_ne h1 h2

/-- The places above the diagonal, as a list. -/
noncomputable def places (n : ℕ) : List (Fin n × Fin n) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).toList

theorem mem_places {p : Fin n × Fin n} : p ∈ places n ↔ p.1 < p.2 := by simp [places]

theorem length_places : (places n).length = n * (n - 1) / 2 := by
  rw [places, Finset.length_toList, ← Fintype.card_subtype, card_above]

theorem exchange_places : exchange (places n) = Equiv.prodComm (Fin n) (Fin n) := by
  ext1 q
  rw [exchange_apply (places n) (Finset.nodup_toList _) fun p => mem_places.mp]
  simp only [mem_places, Prod.fst_swap, Prod.snd_swap, Equiv.prodComm_apply]
  split_ifs with h
  · rfl
  · push Not at h
    exact Prod.ext (le_antisymm h.2 h.1) (le_antisymm h.1 h.2)

/-- The matrix whose column `q` is the unit column with number `σ q`. -/
def columns (K : Type*) [Field K] (σ : Equiv.Perm (Fin n × Fin n)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K := (1 : Matrix _ _ K).submatrix id σ

/-- Every exchange of two columns changes the sign. -/
theorem det_exchange (S : List (Fin n × Fin n)) (above : ∀ p ∈ S, p.1 < p.2) :
    (columns K (exchange S)).det = (-1) ^ S.length := by
  suffices h : ∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) K,
      (M.submatrix id (exchange S)).det = (-1) ^ S.length * M.det by
    rw [columns, h, det_one, mul_one]
  induction S with
  | nil => intro M; simp [exchange]
  | cons p S ih =>
    intro M
    have step : M.submatrix id (exchange (p :: S)) =
        (M.submatrix id (Equiv.swap p p.swap)).submatrix id (exchange S) := by
      ext i j; simp [exchange]
    have ne : p ≠ p.swap := fun h =>
      (above p List.mem_cons_self).ne (congrArg Prod.fst h)
    rw [step, ih fun r hr => above r (List.mem_cons_of_mem p hr), det_permute',
      Equiv.Perm.sign_swap ne, List.length_cons, pow_succ]
    simp

/-- Step 4: the matrix of `T` in the basis of the matrices `E i j`. -/
theorem matrix_T : LinearMap.toMatrix (stdBasis K (Fin n) (Fin n)) (stdBasis K (Fin n) (Fin n))
    (T n K) = columns K (Equiv.prodComm (Fin n) (Fin n)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [LinearMap.toMatrix_apply, stdBasis_eq_single]
  have image : T n K (single k l 1) = single l k 1 := transpose_single _ _ _
  rw [image, ← stdBasis_eq_single, Basis.repr_self]
  simp [columns, Matrix.one_apply, Finsupp.single_apply]

theorem trace_T : LinearMap.trace K _ (T n K) = n := by
  rw [LinearMap.trace_eq_matrix_trace K (stdBasis K (Fin n) (Fin n)), matrix_T, Matrix.trace,
    Fintype.sum_prod_type]
  simp [columns, Matrix.one_apply, eq_comm]

theorem det_T : LinearMap.det (T n K) = (-1) ^ (n * (n - 1) / 2) := by
  rw [← LinearMap.det_toMatrix (stdBasis K (Fin n) (Fin n)), matrix_T, ← exchange_places,
    det_exchange _ fun p => mem_places.mp, length_places]

/-- x.lin.invariant.transpose.solution. -/
theorem transposing (hn : 2 ≤ n) :
    ((1 + 1 : K) ≠ 0 → (∀ μ, End.HasEigenvalue (T n K) μ ↔ μ = 1 ∨ μ = -1) ∧ (1 : K) ≠ -1 ∧
      finrank K (End.eigenspace (T n K) 1) = n * (n + 1) / 2 ∧
      finrank K (End.eigenspace (T n K) (-1)) = n * (n - 1) / 2 ∧ HasEigenbasis (T n K)) ∧
    ((1 + 1 : K) = 0 → (∀ μ, End.HasEigenvalue (T n K) μ ↔ μ = 1) ∧
      finrank K (End.eigenspace (T n K) 1) = n * (n + 1) / 2 ∧ ¬ HasEigenbasis (T n K)) ∧
    LinearMap.trace K _ (T n K) = n ∧
    LinearMap.det (T n K) = (-1) ^ (n * (n - 1) / 2) :=
  ⟨fun two => ⟨(differ hn two).1, fun h => two (by linear_combination h), finrank_symmetric,
      finrank_antisymmetric two, (differ hn two).2⟩,
    fun two => ⟨(agree hn two).1, finrank_symmetric, (agree hn two).2⟩, trace_T, det_T⟩

end Transpose

end Arche.Lessons.First.L2Invariant.Matrices
