import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.EquationsOfASubspace.Claim5

open Module

/-!
Certificate for the claim `m5` of `dev.lin.dual.annihilator.equations-of-a-subspace`, stated in
the problem "What the sums of a table know".
-/

variable {K : Type*} [Field K] {m n : ℕ}

/-- The functional with the weights `w`: the sum of all entries, each multiplied by its weight. -/
def weighted (w : Fin m → Fin n → K) : Matrix (Fin m) (Fin n) K →ₗ[K] K where
  toFun A := ∑ i, ∑ j, w i j * A i j
  map_add' A B := by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The sum of the row `i`, as a functional. -/
def rowSum (K : Type*) [Field K] {m : ℕ} (n : ℕ) (i : Fin m) :
    Matrix (Fin m) (Fin n) K →ₗ[K] K where
  toFun A := ∑ j, A i j
  map_add' A B := by simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- The sum of the column `j`, as a functional. -/
def colSum (K : Type*) [Field K] (m : ℕ) {n : ℕ} (j : Fin n) :
    Matrix (Fin m) (Fin n) K →ₗ[K] K where
  toFun A := ∑ i, A i j
  map_add' A B := by simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- The combination `a_1 r_1 + ... + a_m r_m + b_1 c_1 + ... + b_n c_n`. -/
def combination (a : Fin m → K) (b : Fin n → K) : Matrix (Fin m) (Fin n) K →ₗ[K] K :=
  ∑ i, a i • rowSum K n i + ∑ j, b j • colSum K m j

/-- The space of the tables whose row sums and column sums are all 0. -/
def zeroSums (K : Type*) [Field K] (m n : ℕ) : Submodule K (Matrix (Fin m) (Fin n) K) where
  carrier := {A | (∀ i, rowSum K n i A = 0) ∧ ∀ j, colSum K m j A = 0}
  zero_mem' := ⟨fun _ => map_zero _, fun _ => map_zero _⟩
  add_mem' := fun {A B} hA hB => ⟨fun i => by rw [map_add, hA.1, hB.1, add_zero],
    fun j => by rw [map_add, hA.2, hB.2, add_zero]⟩
  smul_mem' := fun c A hA => ⟨fun i => by rw [map_smul, hA.1, smul_zero],
    fun j => by rw [map_smul, hA.2, smul_zero]⟩

/-- A combination of row sums and column sums has the weights `a_i + b_j`. -/
theorem combination_eq (a : Fin m → K) (b : Fin n → K) :
    combination a b = weighted fun i j => a i + b j := by
  ext1 A
  simp only [combination, weighted, rowSum, colSum, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- The functional gives the weight `w i j` at the table with 1 at one place and 0 elsewhere. -/
theorem weighted_single (w : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    weighted w (Matrix.single i j 1) = w i j := by
  change ∑ k, ∑ l, w k l * Matrix.single i j (1 : K) k l = w i j
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- Different weights give different functionals. -/
theorem weighted_injective {w w' : Fin m → Fin n → K} (h : weighted w = weighted w') :
    w = w' := by
  funext i j
  rw [← weighted_single w i j, h, weighted_single]

/-- The relations are the multiples of "all `a_i = 1`, all `b_j = -1`". -/
theorem relation_iff (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin m → K) (b : Fin n → K) :
    combination a b = 0 ↔ ∃ t : K, (∀ i, a i = t * 1) ∧ ∀ j, b j = t * (-1) := by
  have h0 : (0 : Matrix (Fin m) (Fin n) K →ₗ[K] K) = weighted fun _ _ => 0 := by
    ext1 A
    simp [weighted]
  rw [combination_eq, h0]
  constructor
  · intro h
    have h' : ∀ i j, a i + b j = 0 := fun i j => congrFun (congrFun (weighted_injective h) i) j
    refine ⟨a ⟨0, hm⟩, fun i => ?_, fun j => ?_⟩
    · linear_combination h' i ⟨0, hn⟩ - h' ⟨0, hm⟩ ⟨0, hn⟩
    · linear_combination h' ⟨0, hm⟩ j
  · rintro ⟨t, ha, hb⟩
    congr 1
    funext i j
    rw [ha, hb]
    ring

/-- The weights of a combination are exactly those with `w_ij + w_kl = w_il + w_kj`. -/
theorem combination_iff (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin m → Fin n → K) :
    (∃ a b, weighted w = combination a b) ↔ ∀ i k j l, w i j + w k l = w i l + w k j := by
  constructor
  · rintro ⟨a, b, h⟩ i k j l
    rw [combination_eq] at h
    rw [weighted_injective h]
    ring
  · intro h
    refine ⟨fun i => w i ⟨0, hn⟩, fun j => w ⟨0, hm⟩ j - w ⟨0, hm⟩ ⟨0, hn⟩, ?_⟩
    rw [combination_eq]
    congr 1
    funext i j
    linear_combination h i ⟨0, hm⟩ j ⟨0, hn⟩

/-- A functional is a combination of row sums and column sums exactly if it vanishes on every
table whose sums are all 0. -/
theorem combination_iff_vanishes (f : Matrix (Fin m) (Fin n) K →ₗ[K] K) :
    (∃ a b, f = combination a b) ↔ ∀ A ∈ zeroSums K m n, f A = 0 := by
  constructor
  · rintro ⟨a, b, rfl⟩ A hA
    simp only [combination, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      hA.1, hA.2, smul_zero, Finset.sum_const_zero, add_zero]
  · intro h
    have hmem : f ∈ Submodule.span K
        (Set.range (Sum.elim (fun i : Fin m => rowSum K n i) fun j : Fin n => colSum K m j)) := by
      refine mem_span_of_iInf_ker_le_ker fun A hA => ?_
      rw [Submodule.mem_iInf] at hA
      exact h A ⟨fun i => hA (Sum.inl i), fun j => hA (Sum.inr j)⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine ⟨fun i => c (Sum.inl i), fun j => c (Sum.inr j), ?_⟩
    rw [← hc, Fintype.sum_sum_type]
    rfl

/-- The table with sums 0 that has the given entries outside of its first row and column. -/
def complete {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) : Matrix (Fin (m + 1)) (Fin (n + 1)) K :=
  Fin.cons (Fin.cons (∑ i, ∑ j, B i j) fun j => -∑ i, B i j)
    fun i => Fin.cons (-∑ j, B i j) fun j => B i j

/-- All entries outside of the first row and column can be chosen freely, and the rest is
forced. -/
def freeEntries (K : Type*) [Field K] (m n : ℕ) :
    zeroSums K (m + 1) (n + 1) ≃ₗ[K] Matrix (Fin m) (Fin n) K where
  toFun A := fun i j => A.1 i.succ j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun B := ⟨complete B, by
    constructor
    · intro i
      change ∑ j, complete B i j = 0
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [complete, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Finset.sum_neg_distrib]
        rw [Finset.sum_comm, add_neg_cancel]
      · simp only [complete, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add_cancel]
    · intro j
      change ∑ i, complete B i j = 0
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [complete, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Finset.sum_neg_distrib, add_neg_cancel]
      · simp only [complete, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add_cancel]⟩
  left_inv A := by
    obtain ⟨A, hr, hc⟩ := A
    have hr' : ∀ i, A i 0 + ∑ j : Fin n, A i j.succ = 0 := fun i => by
      rw [← Fin.sum_univ_succ]
      exact hr i
    have hc' : ∀ j, A 0 j + ∑ i : Fin m, A i.succ j = 0 := fun j => by
      rw [← Fin.sum_univ_succ fun i => A i j]
      exact hc j
    have e1 : ∀ i : Fin m, -∑ j : Fin n, A i.succ j.succ = A i.succ 0 := fun i => by
      linear_combination -hr' i.succ
    have e2 : ∀ j : Fin n, -∑ i : Fin m, A i.succ j.succ = A 0 j.succ := fun j => by
      linear_combination -hc' j.succ
    have e3 : ∑ i : Fin m, ∑ j : Fin n, A i.succ j.succ = A 0 0 := by
      have h : ∑ i : Fin m, ∑ j : Fin n, A i.succ j.succ = -∑ i : Fin m, A i.succ 0 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← e1 i, neg_neg]
      rw [h]
      linear_combination -hc' 0
    apply Subtype.ext
    funext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact e3
    · exact e2 j
    · exact e1 i
    · rfl
  right_inv _ := rfl

/-- The tables whose sums are all 0 form a space of dimension `(m - 1)(n - 1)`. -/
theorem finrank_zeroSums (hm : 1 ≤ m) (hn : 1 ≤ n) :
    finrank K (zeroSums K m n) = (m - 1) * (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [(freeEntries K m n).finrank_eq, Module.finrank_matrix]
  simp

/-- The claim `m5`, for every field `K` and all `m, n ≥ 1`. -/
theorem certificate (K : Type*) [Field K] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    -- the relations are exactly the multiples of `a_i = 1`, `b_j = -1`
    (∀ (a : Fin m → K) (b : Fin n → K),
      ∑ i, a i • rowSum K n i + ∑ j, b j • colSum K m j = 0 ↔
        ∃ t : K, (∀ i, a i = t * 1) ∧ ∀ j, b j = t * (-1)) ∧
    -- the combinations are exactly the functionals whose weights satisfy the condition
    (∀ w : Fin m → Fin n → K,
      (∃ (a : Fin m → K) (b : Fin n → K),
          weighted w = ∑ i, a i • rowSum K n i + ∑ j, b j • colSum K m j) ↔
        ∀ i k j l, w i j + w k l = w i l + w k j) ∧
    -- and this is so iff the functional vanishes on every table whose sums are all 0
    (∀ w : Fin m → Fin n → K, (∀ i k j l, w i j + w k l = w i l + w k j) ↔
      ∀ A ∈ zeroSums K m n, weighted w A = 0) ∧
    -- these tables form a space of dimension `(m - 1)(n - 1)`
    finrank K (zeroSums K m n) = (m - 1) * (n - 1) :=
  ⟨relation_iff hm hn, combination_iff hm hn,
    fun w => (combination_iff hm hn w).symm.trans (combination_iff_vanishes (weighted w)),
    finrank_zeroSums hm hn⟩

end Arche.Developments.EquationsOfASubspace.Claim5
