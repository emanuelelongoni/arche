import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic

/-! # A tensor that is no product of two vectors -/

namespace Arche.Lessons.First.L2Tensors.NotProduct
open Module TensorProduct

universe u
variable (K : Type u) [Field K]

/-- The usual basis of `K²`. -/
abbrev e (i : Fin 2) : Fin 2 → K := Pi.single i 1

/-- The products `e i ⊗ e j` as a basis of `K² ⊗ K²`. -/
noncomputable abbrev products : Basis (Fin 2 × Fin 2) K ((Fin 2 → K) ⊗[K] (Fin 2 → K)) :=
  (Pi.basisFun K (Fin 2)).tensorProduct (Pi.basisFun K (Fin 2))

lemma products_apply (i j : Fin 2) : products K (i, j) = e K i ⊗ₜ e K j := by
  simp [products, Basis.tensorProduct_apply]

/-- The coefficient of a tensor at `e i ⊗ e j`. -/
noncomputable def c (t : (Fin 2 → K) ⊗[K] (Fin 2 → K)) (i j : Fin 2) : K :=
  (products K).repr t (i, j)

/-- The tensor `x ⊗ y` has the coefficients `x i * y j`. -/
lemma c_tmul (x y : Fin 2 → K) (i j : Fin 2) : c K (x ⊗ₜ y) i j = x i * y j := by
  simp [c, mul_comm]

/-- The equation that products satisfy. -/
lemma equation (x y : Fin 2 → K) :
    c K (x ⊗ₜ y) 0 0 * c K (x ⊗ₜ y) 1 1 = c K (x ⊗ₜ y) 0 1 * c K (x ⊗ₜ y) 1 0 := by
  simp only [c_tmul]
  ring

/-- The tensor `e₁ ⊗ e₁ + e₂ ⊗ e₂`. -/
def t : (Fin 2 → K) ⊗[K] (Fin 2 → K) := e K 0 ⊗ₜ e K 0 + e K 1 ⊗ₜ e K 1

lemma c_t (i j : Fin 2) : c K (t K) i j = if i = j then 1 else 0 := by
  have add (s s' : (Fin 2 → K) ⊗[K] (Fin 2 → K)) : c K (s + s') i j = c K s i j + c K s' i j := by
    simp [c]
  rw [t, add, c_tmul, c_tmul]
  fin_cases i <;> fin_cases j <;> simp

lemma not_product : ¬ ∃ x y : Fin 2 → K, t K = x ⊗ₜ y := by
  rintro ⟨x, y, h⟩
  have := equation K x y
  rw [← h] at this
  simp [c_t] at this

variable {K} {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- What is true: every tensor is a sum of finitely many products. -/
lemma finite_sum (s : U ⊗[K] V) : ∃ (r : ℕ) (a : Fin r → U) (b : Fin r → V),
    s = ∑ k, a k ⊗ₜ[K] b k := by
  induction s with
  | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add s s' h h' =>
    obtain ⟨r, a, b, rfl⟩ := h
    obtain ⟨r', a', b', rfl⟩ := h'
    exact ⟨r + r', Fin.append a a', Fin.append b b', by simp [Fin.sum_univ_add]⟩

/-- The displayed formula for `U = Kw`. -/
lemma collect {r : ℕ} (w : U) (a : Fin r → K) (v : Fin r → V) :
    ∑ i, (a i • w) ⊗ₜ[K] v i = w ⊗ₜ ∑ i, a i • v i := by
  simp only [tmul_sum, smul_tmul]

lemma one_left (h : Module.rank K U ≤ 1) (s : U ⊗[K] V) : ∃ x y, s = x ⊗ₜ[K] y := by
  obtain ⟨w, hw⟩ := rank_le_one_iff.mp h
  obtain ⟨r, a, b, rfl⟩ := finite_sum s
  choose x hx using fun k => hw (a k)
  exact ⟨w, ∑ k, x k • b k, by rw [← collect]; simp only [hx]⟩

lemma one_right (h : Module.rank K V ≤ 1) (s : U ⊗[K] V) : ∃ x y, s = x ⊗ₜ[K] y := by
  obtain ⟨y, x, e⟩ := one_left h (TensorProduct.comm K U V s)
  exact ⟨x, y, (TensorProduct.comm K U V).injective (by simpa using e)⟩

/-- lin.bilinear.false-product.witness. The coefficients of `x ⊗ y` satisfy
`c₁₁c₂₂ = c₁₂c₂₁`, those of `e₁ ⊗ e₁ + e₂ ⊗ e₂` do not, so this tensor is no product, the claim is
false over every field, and the products are not closed under addition. Every tensor is a finite sum
of products, and one product is enough if a factor has dimension at most 1. -/
theorem witness (K : Type u) [Field K] :
    (∀ i j, products K (i, j) = e K i ⊗ₜ e K j) ∧
    (∀ (x y : Fin 2 → K) (i j : Fin 2), c K (x ⊗ₜ y) i j = x i * y j) ∧
    (∀ x y : Fin 2 → K,
      c K (x ⊗ₜ y) 0 0 * c K (x ⊗ₜ y) 1 1 = c K (x ⊗ₜ y) 0 1 * c K (x ⊗ₜ y) 1 0) ∧
    (c K (t K) 0 0 * c K (t K) 1 1 = 1 ∧ c K (t K) 0 1 * c K (t K) 1 0 = 0) ∧
    (¬ ∃ x y : Fin 2 → K, e K 0 ⊗ₜ e K 0 + e K 1 ⊗ₜ e K 1 = x ⊗ₜ[K] y) ∧
    (¬ ∀ (U V : Type u) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      (s : U ⊗[K] V), ∃ (x : U) (y : V), s = x ⊗ₜ y) ∧
    (∃ s ∈ Set.range (fun p : (Fin 2 → K) × (Fin 2 → K) => p.1 ⊗ₜ[K] p.2),
      ∃ s' ∈ Set.range (fun p : (Fin 2 → K) × (Fin 2 → K) => p.1 ⊗ₜ[K] p.2),
        s + s' ∉ Set.range (fun p : (Fin 2 → K) × (Fin 2 → K) => p.1 ⊗ₜ[K] p.2)) ∧
    ∀ (U V : Type u) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V],
      (∀ s : U ⊗[K] V, ∃ (r : ℕ) (a : Fin r → U) (b : Fin r → V), s = ∑ k, a k ⊗ₜ[K] b k) ∧
      (∀ (r : ℕ) (w : U) (a : Fin r → K) (v : Fin r → V),
        ∑ i, (a i • w) ⊗ₜ[K] v i = w ⊗ₜ ∑ i, a i • v i) ∧
      (Module.rank K U ≤ 1 ∨ Module.rank K V ≤ 1 →
        ∀ s : U ⊗[K] V, ∃ (x : U) (y : V), s = x ⊗ₜ y) := by
  refine ⟨products_apply K, c_tmul K, equation K, by simp [c_t], not_product K,
    fun h => not_product K (h _ _ (t K)), ?_, ?_⟩
  · refine ⟨_, ⟨(e K 0, e K 0), rfl⟩, _, ⟨(e K 1, e K 1), rfl⟩, ?_⟩
    rintro ⟨p, hp⟩
    exact not_product K ⟨p.1, p.2, hp.symm⟩
  · intro U V _ _ _ _
    exact ⟨finite_sum, fun r => collect, fun h => h.elim one_left one_right⟩

end Arche.Lessons.First.L2Tensors.NotProduct
