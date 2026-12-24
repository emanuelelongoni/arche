import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Arche.Lessons.Rank.Factorisation

namespace Arche.Lessons.MissingAlgebra.Forms.EgRank
open Matrix Module TensorProduct

noncomputable section
variable {K : Type*} [Field K]

/-- `t` is a sum of `r` elementary tensors. -/
def SumOf {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (t : V ⊗[K] W) (r : ℕ) : Prop := ∃ (x : Fin r → V) (y : Fin r → W), t = ∑ l, x l ⊗ₜ[K] y l

/-- The rank of a tensor is `r`: the least number of elementary tensors with the sum `t`. -/
def HasRank {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (t : V ⊗[K] W) (r : ℕ) : Prop := IsLeast {r | SumOf t r} r

theorem zero_rank {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    HasRank (0 : V ⊗[K] W) 0 := ⟨⟨Fin.elim0, Fin.elim0, by simp⟩, fun _ _ => Nat.zero_le _⟩

/-! ### Two factors -/
section Two
variable {m n : ℕ}

/-- The usual basis. -/
abbrev e {n : ℕ} (i : Fin n) : Fin n → K := Pi.single i 1

/-- The tensor with the coefficients `C`. -/
def ofMatrix : Matrix (Fin m) (Fin n) K →ₗ[K] (Fin m → K) ⊗[K] (Fin n → K) where
  toFun C := ∑ i, ∑ j, C i j • (e i ⊗ₜ[K] e j)
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a A := by simp [mul_smul, Finset.smul_sum]

/-- Every tensor has exactly one matrix, since the products `e i ⊗ e j` are a basis. -/
lemma ofMatrix_bijective : Function.Bijective (ofMatrix (K := K) (m := m) (n := n)) := by
  let b := (Pi.basisFun K (Fin m)).tensorProduct (Pi.basisFun K (Fin n))
  have hb (C : Matrix (Fin m) (Fin n) K) : ofMatrix C = ∑ p : Fin m × Fin n, C p.1 p.2 • b p := by
    simp [ofMatrix, b, Fintype.sum_prod_type, Basis.tensorProduct_apply]
  constructor
  · intro A B h
    rw [hb, hb] at h
    ext i j
    have := congrArg (fun t => b.repr t (i, j)) h
    simpa [Finsupp.single_apply] using this
  · intro t
    exact ⟨Matrix.of fun i j => b.repr t (i, j), by rw [hb]; exact b.sum_repr t⟩

/-- The tensor `x ⊗ y` has the matrix with the entries `x i * y j`. -/
lemma elementary (x : Fin m → K) (y : Fin n → K) :
    ofMatrix (Matrix.of fun i j => x i * y j) = x ⊗ₜ[K] y := by
  conv_rhs => rw [← (Pi.basisFun K (Fin m)).sum_repr x, ← (Pi.basisFun K (Fin n)).sum_repr y]
  simp only [sum_tmul, tmul_sum, smul_tmul_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  refine Eq.trans ?_ Finset.sum_comm
  rfl

/-- Sums of `r` elementary tensors are the products of a matrix with `r` columns and one with
`r` rows. -/
lemma sumOf_iff (C : Matrix (Fin m) (Fin n) K) (r : ℕ) : SumOf (ofMatrix C) r ↔
    ∃ (A : Matrix (Fin m) (Fin r) K) (B : Matrix (Fin r) (Fin n) K), C = A * B := by
  have key (x : Fin r → Fin m → K) (y : Fin r → Fin n → K) : ∑ l, x l ⊗ₜ[K] y l =
      ofMatrix ((Matrix.of fun i l => x l i) * Matrix.of y) := by
    simp only [← elementary, ← map_sum]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨_, _, ofMatrix_bijective.1 (h.trans (key x y))⟩
  · rintro ⟨A, B, rfl⟩
    exact ⟨fun l i => A i l, B, (key _ _).symm⟩

lemma dim_eq (C : Matrix (Fin m) (Fin n) K) : Rank.Factorisation.dim C = C.rank :=
  Matrix.finrank_range_mulVecLin C

/-- The rank of a tensor with two factors is the rank of its matrix. -/
theorem rank_eq (C : Matrix (Fin m) (Fin n) K) : HasRank (ofMatrix C) C.rank :=
  ⟨(sumOf_iff C _).mpr ((Rank.Factorisation.factorisation C _).mpr (dim_eq C).le),
    fun r hr => (dim_eq C).symm.le.trans <| (Rank.Factorisation.factorisation C r).mp ((sumOf_iff C r).mp hr)⟩

/-- `e₁ ⊗ e₁ + e₂ ⊗ e₂` has the unit matrix, the rank 2, and is no elementary tensor. -/
theorem first : let t : (Fin 2 → K) ⊗[K] (Fin 2 → K) := e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1
    t = ofMatrix !![1, 0; 0, 1] ∧ (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K).rank = 2 ∧
    HasRank t 2 ∧ ¬ ∃ x y, t = x ⊗ₜ[K] y := by
  intro t
  have ht : t = ofMatrix !![1, 0; 0, 1] := by simp [t, ofMatrix, Fin.sum_univ_two]
  have hr : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K).rank = 2 := by
    rw [← Matrix.one_fin_two, Matrix.rank_one, Fintype.card_fin]
  have h2 : HasRank t 2 := by
    have := rank_eq (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)
    rwa [hr, ← ht] at this
  refine ⟨ht, hr, h2, ?_⟩
  rintro ⟨x, y, h⟩
  have := h2.2 (show SumOf t 1 from ⟨fun _ => x, fun _ => y, by simpa using h⟩)
  omega

/-- The second tensor is one product, and its matrix has the rank 1. -/
theorem second : let t : (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
      (e 0 ⊗ₜ e 0 + e 0 ⊗ₜ e 1 + e 1 ⊗ₜ e 0 + e 1 ⊗ₜ e 1)
    t = ofMatrix !![1, 1; 1, 1] ∧ (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).rank = 1 ∧
    t = (e 0 + e 1) ⊗ₜ (e 0 + e 1) := by
  intro t
  have ht : t = ofMatrix !![1, 1; 1, 1] := by simp [t, ofMatrix, Fin.sum_univ_two, add_assoc]
  have prod : t = (e 0 + e 1) ⊗ₜ (e 0 + e 1) := by
    simp only [t, add_tmul, tmul_add]
    abel
  refine ⟨ht, le_antisymm ?_ ?_, prod⟩
  · exact (rank_eq _).2 (ht ▸ ⟨fun _ => e 0 + e 1, fun _ => e 0 + e 1, by simpa using prod⟩)
  · rw [Nat.one_le_iff_ne_zero]
    intro zero
    obtain ⟨x, y, h⟩ := zero ▸ (rank_eq (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K)).1
    have h0 : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K) = 0 :=
      ofMatrix_bijective.1 (h.trans (by simp))
    exact one_ne_zero (congrFun (congrFun h0 0) 0)

end Two

/-! ### Matrix multiplication -/
variable (K) in
/-- The space of the matrices of size two. -/
abbrev M := Matrix (Fin 2) (Fin 2) K

/-- The usual basis `E i j` and the entry `E i j ^*`. -/
abbrev E (i j : Fin 2) : M K := Matrix.single i j 1
/-- The coordinate that reads the entry `i j`. -/
def entry (i j : Fin 2) : Dual K (M K) where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma entry_apply (i j : Fin 2) (A : M K) : entry i j A = A i j := rfl

variable (K) in
/-- Tensors in `M^* ⊗ M^* ⊗ M` are bilinear maps `M × M → M`. -/
def bilinear : Dual K (M K) ⊗[K] (Dual K (M K) ⊗[K] M K) ≃ₗ[K] (M K →ₗ[K] M K →ₗ[K] M K) :=
  (TensorProduct.congr (LinearEquiv.refl K _) (dualTensorHomEquiv K (M K) (M K))).trans
    (dualTensorHomEquiv K (M K) (M K →ₗ[K] M K))

/-- `f ⊗ g ⊗ C` stands for `(A, B) ↦ f(A) g(B) C`. -/
lemma bilinear_apply (f g : Dual K (M K)) (C A B : M K) :
    bilinear K (f ⊗ₜ (g ⊗ₜ C)) A B = (f A * g B) • C := by
  simp [bilinear, mul_smul]

variable (K) in
/-- The tensor `μ` with its eight terms. -/
def mu : Dual K (M K) ⊗[K] (Dual K (M K) ⊗[K] M K) :=
  ∑ i, ∑ j, ∑ k, entry i j ⊗ₜ (entry j k ⊗ₜ E i k)

/-- `μ` corresponds to the multiplication. -/
theorem mu_multiplies (A B : M K) : bilinear K (mu K) A B = A * B := by
  simp only [mu, map_sum, LinearMap.sum_apply, bilinear_apply, entry_apply]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply]

/-- `μ` is a sum of `r` elementary tensors exactly if there is a formula with `r` products. -/
theorem formula {r : ℕ} (f g : Fin r → Dual K (M K)) (C : Fin r → M K) :
    mu K = ∑ l, f l ⊗ₜ (g l ⊗ₜ C l) ↔ ∀ A B : M K, A * B = ∑ l, (f l A * g l B) • C l := by
  have ev (A B : M K) : bilinear K (∑ l, f l ⊗ₜ (g l ⊗ₜ C l)) A B = ∑ l, (f l A * g l B) • C l := by
    simp only [map_sum, LinearMap.sum_apply, bilinear_apply]
  constructor
  · intro h A B
    rw [← mu_multiplies, h, ev]
  · intro h
    apply (bilinear K).injective
    refine LinearMap.ext fun A => LinearMap.ext fun B => ?_
    rw [mu_multiplies, ev, h]

/-! ### Strassen's seven products -/

/-- The first factors. -/
def fs : Fin 7 → Dual K (M K) := ![entry 0 0 + entry 1 1, entry 1 0 + entry 1 1, entry 0 0,
  entry 1 1, entry 0 0 + entry 0 1, entry 1 0 - entry 0 0, entry 0 1 - entry 1 1]
/-- The second factors. -/
def gs : Fin 7 → Dual K (M K) := ![entry 0 0 + entry 1 1, entry 0 0, entry 0 1 - entry 1 1,
  entry 1 0 - entry 0 0, entry 1 1, entry 0 0 + entry 0 1, entry 1 0 + entry 1 1]
/-- The matrices `C_m`: the places at which each product occurs. -/
def Cs : Fin 7 → M K := ![E 0 0 + E 1 1, E 1 0 - E 1 1, E 0 1 + E 1 1, E 0 0 + E 1 0,
  E 0 1 - E 0 0, E 1 1, E 0 0]

/-- The product written with the seven products `p`. -/
theorem strassen (A B : M K) : let p : Fin 7 → K := fun l => fs l A * gs l B
    p = ![(A 0 0 + A 1 1) * (B 0 0 + B 1 1), (A 1 0 + A 1 1) * B 0 0, A 0 0 * (B 0 1 - B 1 1),
      A 1 1 * (B 1 0 - B 0 0), (A 0 0 + A 0 1) * B 1 1, (A 1 0 - A 0 0) * (B 0 0 + B 0 1),
      (A 0 1 - A 1 1) * (B 1 0 + B 1 1)] ∧
    A * B = !![p 0 + p 3 - p 4 + p 6, p 2 + p 4; p 1 + p 3, p 0 - p 1 + p 2 + p 5] ∧
    A * B = ∑ l, (fs l A * gs l B) • Cs l := by
  intro p
  have hp : p = ![(A 0 0 + A 1 1) * (B 0 0 + B 1 1), (A 1 0 + A 1 1) * B 0 0,
      A 0 0 * (B 0 1 - B 1 1), A 1 1 * (B 1 0 - B 0 0), (A 0 0 + A 0 1) * B 1 1,
      (A 1 0 - A 0 0) * (B 0 0 + B 0 1), (A 0 1 - A 1 1) * (B 1 0 + B 1 1)] := by
    ext l
    fin_cases l <;> simp [p, fs, gs]
  have main : A * B = !![p 0 + p 3 - p 4 + p 6, p 2 + p 4; p 1 + p 3, p 0 - p 1 + p 2 + p 5] := by
    rw [hp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hp, main, ?_⟩
  change A * B = ∑ l, p l • Cs l
  rw [main]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, Cs] <;> ring

/-- lin.multilinear.eg-rank. The rank of a tensor with two factors is the rank of its matrix, with
the two examples; the multiplication of matrices of size two is a tensor, formulas with `r` products
are sums of `r` elementary tensors, and seven are enough. -/
theorem egRank :
    (∀ (m n : ℕ), Function.Bijective (ofMatrix (K := K) (m := m) (n := n)) ∧
      (∀ x y, ofMatrix (Matrix.of fun (i : Fin m) (j : Fin n) => x i * y j) = x ⊗ₜ[K] y) ∧
      ∀ C : Matrix (Fin m) (Fin n) K, HasRank (ofMatrix C) C.rank) ∧
    (HasRank (e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1 : (Fin 2 → K) ⊗[K] (Fin 2 → K)) 2 ∧
      ¬ ∃ x y : Fin 2 → K, (e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1 : (Fin 2 → K) ⊗[K] (Fin 2 → K)) = x ⊗ₜ y) ∧
    (e 0 ⊗ₜ e 0 + e 0 ⊗ₜ e 1 + e 1 ⊗ₜ e 0 + e 1 ⊗ₜ e 1 : (Fin 2 → K) ⊗[K] (Fin 2 → K)) =
      (e 0 + e 1) ⊗ₜ (e 0 + e 1) ∧
    (∀ A B : M K, bilinear K (mu K) A B = A * B) ∧
    (∀ (r : ℕ) (f g : Fin r → Dual K (M K)) (C : Fin r → M K),
      mu K = ∑ l, f l ⊗ₜ (g l ⊗ₜ C l) ↔ ∀ A B : M K, A * B = ∑ l, (f l A * g l B) • C l) ∧
    mu K = ∑ l : Fin 7, fs l ⊗ₜ (gs l ⊗ₜ Cs l) :=
  ⟨fun _ _ => ⟨ofMatrix_bijective, elementary, rank_eq⟩, ⟨first.2.2.1, first.2.2.2⟩, second.2.2,
    mu_multiplies, fun _ => formula, (formula _ _ _).mpr fun A B => (strassen A B).2.2⟩

end
end Arche.Lessons.MissingAlgebra.Forms.EgRank
