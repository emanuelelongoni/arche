import Arche.Lessons.First.L2Spectral.Normal

/-! The complex symmetric matrix with rows `(1, i)` and `(i, -1)` has square zero and no basis of
eigenvectors. -/

noncomputable section
namespace Arche.Lessons.First.L2Spectral.SymmetricComplex
open Complex Matrix Module
open scoped ComplexConjugate

/-- The matrix of the example. -/
def A : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; I, -1]

/-- The vector `(1, i)`. -/
def u : Fin 2 → ℂ := ![1, I]

/-- The product without conjugates. -/
def sym (x y : Fin 2 → ℂ) : ℂ := x 0 * y 0 + x 1 * y 1

/-- The product with conjugates, linear in the first slot. -/
def herm (x y : Fin 2 → ℂ) : ℂ := x 0 * conj (y 0) + x 1 * conj (y 1)

/-- `M` has a basis of eigenvectors. -/
def Eigenbasis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, ∃ c : ℂ, M *ᵥ b i = c • b i

lemma symmetric : Aᵀ = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma square : A * A = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

lemma nonzero : A ≠ 0 := fun h => one_ne_zero (congrFun (congrFun h 0) 0)

/-- `0 = A² v = c² v`, so `c = 0`. -/
lemma eigenvalue (v : Fin 2 → ℂ) (c : ℂ) (hv : v ≠ 0) (h : A *ᵥ v = c • v) : c = 0 := by
  have h2 : (0 : Fin 2 → ℂ) = c ^ 2 • v := by
    calc (0 : Fin 2 → ℂ) = (A * A) *ᵥ v := by rw [square, zero_mulVec]
      _ = c ^ 2 • v := by rw [← mulVec_mulVec, h, mulVec_smul, h, smul_smul, sq]
  exact pow_eq_zero_iff two_ne_zero |>.mp ((smul_eq_zero.mp h2.symm).resolve_right hv)

/-- A basis of eigenvectors would lie in the kernel, and `A` would be `0`. -/
lemma noBasis : ¬ Eigenbasis A := by
  rintro ⟨b, hb⟩
  have ker (i : Fin 2) : A *ᵥ b i = 0 := by
    obtain ⟨c, hc⟩ := hb i
    rw [hc, eigenvalue (b i) c (b.ne_zero i) hc, zero_smul]
  have zero : A.mulVecLin = 0 := b.ext ker
  apply nonzero
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact LinearMap.congr_fun zero v

lemma mem_line (v : Fin 2 → ℂ) : v ∈ Submodule.span ℂ {u} ↔ v 1 = I * v 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [u, mul_comm]
  · intro h
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i
    · simp [u]
    · simp [u, h, mul_comm]

/-- The perpendicular space of `(1, i)` for the product without conjugates is its own line. -/
lemma perpendicular (v : Fin 2 → ℂ) : sym v u = 0 ↔ v ∈ Submodule.span ℂ {u} := by
  rw [mem_line]
  simp only [sym, u, cons_val_zero, cons_val_one, mul_one]
  constructor <;> intro h
  · linear_combination -I * h + v 1 * I_mul_I
  · linear_combination I * h + v 0 * I_mul_I

/-- The kernel is the line spanned by `(1, i)`. -/
lemma kernel : LinearMap.ker A.mulVecLin = Submodule.span ℂ {u} := by
  ext v
  rw [← perpendicular, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h
    have := congrFun h 0
    simp only [A, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val', Pi.zero_apply] at this
    simp only [sym, u, cons_val_zero, cons_val_one]
    linear_combination this
  · intro h
    simp only [sym, u, cons_val_zero, cons_val_one] at h
    funext i
    fin_cases i
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination h
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination I * h - v 1 * I_mul_I

lemma herm_self (v : Fin 2 → ℂ) (hv : v ≠ 0) : herm v v ≠ 0 := by
  intro h
  simp only [herm, mul_conj] at h
  have h' : normSq (v 0) + normSq (v 1) = 0 := by exact_mod_cast h
  have h0 := normSq_nonneg (v 0)
  have h1 := normSq_nonneg (v 1)
  apply hv
  funext i
  fin_cases i
  · exact normSq_eq_zero.mp (by linarith : normSq (v 0) = 0)
  · exact normSq_eq_zero.mp (by linarith : normSq (v 1) = 0)

/-- With conjugates, a line and its perpendicular space make up the whole space. -/
lemma herm_split (v : Fin 2 → ℂ) (hv : v ≠ 0) (x : Fin 2 → ℂ) :
    ∃! c : ℂ, herm (x - c • v) v = 0 := by
  have expand (c : ℂ) : herm (x - c • v) v = herm x v - c * herm v v := by
    simp only [herm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hne := herm_self v hv
  refine ⟨herm x v / herm v v, ?_, fun c hc => ?_⟩
  · dsimp only
    rw [expand, div_mul_cancel₀ _ hne, sub_self]
  · dsimp only at hc
    rw [expand] at hc
    exact (eq_div_iff hne).mpr (sub_eq_zero.mp hc).symm

/-- For the product with conjugates `A` is not self-adjoint. -/
lemma notSelfAdjoint : ¬ ∀ x y, herm (A *ᵥ x) y = herm x (A *ᵥ y) := by
  intro h
  have h1 := h ![1, 0] ![0, 1]
  simp [herm, A, mulVec, dotProduct, Fin.sum_univ_two] at h1
  have := congrArg Complex.im h1
  norm_num at this

/-- A matrix equal to its conjugate transpose, by `lin.spectral.normal`. -/
lemma hermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : Mᴴ = M) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      ∀ i, ∃ c : ℂ, Module.End.HasEigenvector (toEuclideanLin M) c (b i) := by
  have self : LinearMap.adjoint (toEuclideanLin M) = toEuclideanLin M := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, h]
  exact ((Normal.normal (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n))
    (toEuclideanLin M)).2.2.2.1 self).2.1

/-- lin.spectral.false-symmetric-complex.witness -/
theorem symmetricComplex :
    (Aᵀ = A ∧ A ^ 2 = 0 ∧ A ≠ 0) ∧
    (∀ (v : Fin 2 → ℂ) (c : ℂ), v ≠ 0 → A *ᵥ v = c • v → c = 0) ∧
    ¬ Eigenbasis A ∧
    LinearMap.ker A.mulVecLin = Submodule.span ℂ {![1, I]} ∧
    -- where the argument fails
    (sym ![1, I] ![1, I] = 0 ∧
      ∀ v, sym v ![1, I] = 0 ↔ v ∈ Submodule.span ℂ {![1, I]}) ∧
    (∀ v, v ≠ 0 → herm v v ≠ 0 ∧ ∀ x, ∃! c : ℂ, herm (x - c • v) v = 0) ∧
    (¬ ∀ x y, herm (A *ᵥ x) y = herm x (A *ᵥ y)) ∧
    -- the claim is refuted
    (¬ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Mᵀ = M → Eigenbasis M) ∧
    -- what is true
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Mᴴ = M →
      ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        ∀ i, ∃ c : ℂ, Module.End.HasEigenvector (toEuclideanLin M) c (b i) :=
  ⟨⟨symmetric, (sq A).trans square, nonzero⟩, eigenvalue, noBasis, kernel,
    ⟨(perpendicular u).mpr (Submodule.mem_span_singleton_self u), perpendicular⟩,
    fun v hv => ⟨herm_self v hv, herm_split v hv⟩, notSelfAdjoint,
    fun h => noBasis (h 2 A symmetric), fun _ M => hermitian M⟩

end Arche.Lessons.First.L2Spectral.SymmetricComplex
