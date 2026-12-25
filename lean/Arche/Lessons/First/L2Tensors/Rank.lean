import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Arche.Lessons.Rank.Factorisation

/-! # The rank of a tensor with two factors -/

namespace Arche.Lessons.First.L2Tensors.Rank
open Matrix Module TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {m n r : ℕ}

/-- The tensor `∑ c_ij u_i ⊗ v_j` with the matrix `C` of coefficients. -/
noncomputable def tensor (u : Basis (Fin m) K U) (v : Basis (Fin n) K V)
    (C : Matrix (Fin m) (Fin n) K) : U ⊗[K] V := ∑ i, ∑ j, C i j • (u i ⊗ₜ[K] v j)

/-- `t` is a sum of `r` products `a ⊗ b`. -/
def IsSumOf (t : U ⊗[K] V) (r : ℕ) : Prop :=
  ∃ (a : Fin r → U) (b : Fin r → V), t = ∑ k, a k ⊗ₜ[K] b k

/-- `r` is the rank of `t`: the least number of products with the sum `t`. -/
def HasRank (t : U ⊗[K] V) (r : ℕ) : Prop := IsLeast {r | IsSumOf t r} r

/-- The matrix whose columns are the coordinates of the `a k`. -/
def columns (u : Basis (Fin m) K U) (a : Fin r → U) : Matrix (Fin m) (Fin r) K :=
  Matrix.of fun i k => u.repr (a k) i

/-- The matrix whose rows are the coordinates of the `b k`. -/
def rows (v : Basis (Fin n) K V) (b : Fin r → V) : Matrix (Fin r) (Fin n) K :=
  Matrix.of fun k j => v.repr (b k) j

/-- The coefficients of a tensor in the basis of products. -/
lemma repr_tensor (u : Basis (Fin m) K U) (v : Basis (Fin n) K V) (C : Matrix (Fin m) (Fin n) K)
    (i : Fin m) (j : Fin n) : (u.tensorProduct v).repr (tensor u v C) (i, j) = C i j := by
  have h : tensor u v C = ∑ p : Fin m × Fin n, C p.1 p.2 • (u.tensorProduct v) p := by
    simp [tensor, Fintype.sum_prod_type, Basis.tensorProduct_apply]
  rw [h, Basis.repr_sum_self (u.tensorProduct v) fun p => C p.1 p.2]

/-- Step 1: the coefficient of `∑ a_k ⊗ b_k` at `u_i ⊗ v_j` is `∑ p_ik q_kj`. -/
lemma repr_sum (u : Basis (Fin m) K U) (v : Basis (Fin n) K V) (a : Fin r → U) (b : Fin r → V)
    (i : Fin m) (j : Fin n) :
    (u.tensorProduct v).repr (∑ k, a k ⊗ₜ[K] b k) (i, j) = (columns u a * rows v b) i j := by
  simp [Matrix.mul_apply, columns, rows, mul_comm]

/-- Step 1: `t = ∑ a_k ⊗ b_k` exactly if `C = PQ`. -/
lemma sum_iff (u : Basis (Fin m) K U) (v : Basis (Fin n) K V) (C : Matrix (Fin m) (Fin n) K)
    (a : Fin r → U) (b : Fin r → V) :
    tensor u v C = ∑ k, a k ⊗ₜ[K] b k ↔ C = columns u a * rows v b := by
  constructor
  · intro h
    ext i j
    rw [← repr_tensor u v C, h, repr_sum]
  · intro h
    apply (u.tensorProduct v).repr.injective
    ext ⟨i, j⟩
    rw [repr_tensor, repr_sum, h]

/-- Step 1: sums of `r` products are factorisations of the width `r`. -/
lemma isSumOf_iff (u : Basis (Fin m) K U) (v : Basis (Fin n) K V)
    (C : Matrix (Fin m) (Fin n) K) (r : ℕ) : IsSumOf (tensor u v C) r ↔
      ∃ (P : Matrix (Fin m) (Fin r) K) (Q : Matrix (Fin r) (Fin n) K), C = P * Q := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨_, _, (sum_iff u v C a b).mp h⟩
  · rintro ⟨P, Q, h⟩
    refine ⟨fun k => ∑ i, P i k • u i, fun k => ∑ j, Q k j • v j, (sum_iff u v C _ _).mpr ?_⟩
    have hP : columns u (fun k => ∑ i, P i k • u i) = P := by
      ext i k
      rw [columns, Matrix.of_apply, u.repr_sum_self fun i => P i k]
    have hQ : rows v (fun k => ∑ j, Q k j • v j) = Q := by
      ext k j
      rw [rows, Matrix.of_apply, v.repr_sum_self (Q k)]
    rw [hP, hQ, h]

/-- Step 1: the least number of products is the rank of `C`. -/
theorem least (u : Basis (Fin m) K U) (v : Basis (Fin n) K V) (C : Matrix (Fin m) (Fin n) K) :
    HasRank (tensor u v C) C.rank := by
  have width (r : ℕ) : IsSumOf (tensor u v C) r ↔ C.rank ≤ r := by
    rw [← Matrix.finrank_range_mulVecLin C]
    exact (isSumOf_iff u v C r).trans (Arche.Lessons.Rank.Factorisation.factorisation C r)
  exact ⟨(width _).mpr le_rfl, fun r hr => (width r).mp hr⟩

/-- Step 2: if one `a_l` is a combination of the others, one product can be saved. -/
lemma save_left {a : Fin r → U} {b : Fin r → V} (h : ¬ LinearIndependent K a) :
    ∃ s < r, IsSumOf (∑ k, a k ⊗ₜ[K] b k) s := by
  obtain ⟨g, hg, l, hl⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain _ | s := r
  · exact l.elim0
  -- `a_l` is the combination of the others with the coefficients `x_k`
  let x : Fin s → K := fun k => -((g l)⁻¹ * g (l.succAbove k))
  have ha : a l = ∑ k, x k • a (l.succAbove k) := by
    rw [Fin.sum_univ_succAbove _ l] at hg
    have := congrArg ((g l)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hg)
    simp only [smul_smul, inv_mul_cancel₀ hl, one_smul, smul_neg, Finset.smul_sum] at this
    simpa [x, neg_smul, Finset.sum_neg_distrib] using this
  refine ⟨s, s.lt_succ_self, fun k => a (l.succAbove k),
    fun k => b (l.succAbove k) + x k • b l, ?_⟩
  rw [Fin.sum_univ_succAbove _ l]
  nth_rw 1 [ha]
  simp only [sum_tmul, tmul_add, Finset.sum_add_distrib, smul_tmul]
  exact add_comm _ _

/-- Step 2: the same argument for the `b_k`. -/
lemma save_right {a : Fin r → U} {b : Fin r → V} (h : ¬ LinearIndependent K b) :
    ∃ s < r, IsSumOf (∑ k, a k ⊗ₜ[K] b k) s := by
  obtain ⟨s, hs, b', a', e⟩ := save_left (b := a) h
  refine ⟨s, hs, a', b', ?_⟩
  simpa using congrArg (TensorProduct.comm K V U) e

/-- Step 2: in a shortest sum both lists are independent. -/
lemma independent {a : Fin r → U} {b : Fin r → V} (h : HasRank (∑ k, a k ⊗ₜ[K] b k) r) :
    LinearIndependent K a ∧ LinearIndependent K b := by
  constructor <;> by_contra dep
  · obtain ⟨s, hs, e⟩ := save_left (b := b) dep
    exact (h.2 e).not_gt hs
  · obtain ⟨s, hs, e⟩ := save_right (a := a) dep
    exact (h.2 e).not_gt hs

/-- Step 3: if both lists are independent, the image of `PQ` has the dimension `r`. -/
lemma rank_of_independent (u : Basis (Fin m) K U) (v : Basis (Fin n) K V)
    {a : Fin r → U} {b : Fin r → V} (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    (columns u a * rows v b).rank = r := by
  -- the rows of `Q` are independent, so `Q` maps `K^n` onto `K^r`
  have rowsQ : LinearIndependent K (rows v b).row :=
    hb.map' v.equivFun.toLinearMap v.equivFun.ker
  have onto : LinearMap.range (rows v b).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := rowsQ.rank_matrix
    rw [Fintype.card_fin] at this
    rw [finrank_fin_fun, Matrix.finrank_range_mulVecLin, this]
  -- the columns of `P` are independent, so `P` is injective on `K^r`
  have colsP : LinearIndependent K (columns u a).col :=
    ha.map' u.equivFun.toLinearMap u.equivFun.ker
  have inj : Function.Injective (columns u a).mulVecLin := Matrix.mulVec_injective_iff.mpr colsP
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp, onto, Submodule.map_top,
    LinearMap.finrank_range_of_inj inj, finrank_fin_fun]

/-- lin.bilinear.rank.proof. Let `t` have the matrix `C` in bases of `U` and `V`. (a) The least
number of products with the sum `t` is the rank of `C`, and the rank of the matrix of `t` is the
same for all bases. (b) A sum of `r` products has the rank `r` exactly if both lists are
independent. -/
theorem rank (u : Basis (Fin m) K U) (v : Basis (Fin n) K V) (C : Matrix (Fin m) (Fin n) K) :
    IsLeast {r | ∃ (a : Fin r → U) (b : Fin r → V), tensor u v C = ∑ k, a k ⊗ₜ[K] b k} C.rank ∧
    (∀ (m' n' : ℕ) (u' : Basis (Fin m') K U) (v' : Basis (Fin n') K V)
      (C' : Matrix (Fin m') (Fin n') K), tensor u' v' C' = tensor u v C → C'.rank = C.rank) ∧
    ∀ (r : ℕ) (a : Fin r → U) (b : Fin r → V), tensor u v C = ∑ k, a k ⊗ₜ[K] b k →
      (HasRank (tensor u v C) r ↔ LinearIndependent K a ∧ LinearIndependent K b) := by
  refine ⟨least u v C, fun m' n' u' v' C' h => ?_, fun r a b h => ⟨fun hr => ?_, ?_⟩⟩
  · exact (h ▸ least u' v' C').unique (least u v C)
  · exact independent (h ▸ hr)
  · rintro ⟨ha, hb⟩
    have := least u v C
    rwa [show C.rank = r by rw [(sum_iff u v C a b).mp h, rank_of_independent u v ha hb]] at this

end Arche.Lessons.First.L2Tensors.Rank
