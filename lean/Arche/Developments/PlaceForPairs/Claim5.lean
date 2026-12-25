import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.PlaceForPairs.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.tensors.universal.place-for-pairs`, stated in the problem
"Functions of two variables".

The space `K^A` is `A → K`, and the tensor product is Mathlib's `(A → K) ⊗[K] (B → K)`.
-/

open scoped TensorProduct
open Module

/-- The linear map `Φ` with `Φ (f ⊗ g) (a, b) = f a * g b`. -/
noncomputable def Phi (K A B : Type*) [Field K] : (A → K) ⊗[K] (B → K) →ₗ[K] (A × B → K) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun f g x => f x.1 * g x.2)
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => mul_left_comm _ _ _))

/-- `h` is a finite sum of functions `f(a) g(b)`. -/
def IsSumOfProducts {K A B : Type*} [Field K] (h : A × B → K) : Prop :=
  ∃ (n : ℕ) (f : Fin n → A → K) (g : Fin n → B → K), ∀ a b, h (a, b) = ∑ i, f i a * g i b

section
variable {K A B : Type*} [Field K]

theorem Phi_tmul (f : A → K) (g : B → K) (a : A) (b : B) :
    Phi K A B (f ⊗ₜ[K] g) (a, b) = f a * g b := rfl

theorem Phi_unique (Ψ : (A → K) ⊗[K] (B → K) →ₗ[K] (A × B → K))
    (h : ∀ f g a b, Ψ (f ⊗ₜ[K] g) (a, b) = f a * g b) : Ψ = Phi K A B :=
  TensorProduct.ext' fun f g => funext fun x => h f g x.1 x.2

theorem Phi_injective : Function.Injective (Phi K A B) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  let q := Basis.ofVectorSpace K (B → K)
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right q z
  suffices hc : ∀ i ∈ c.support, c i = 0 by
    exact Finset.sum_eq_zero fun i hi => by
      change c i ⊗ₜ[K] q i = 0
      rw [hc i hi, TensorProduct.zero_tmul]
  intro i hi
  funext a
  have h : ∑ j ∈ c.support, c j a • q j = 0 := by
    funext b
    have h1 := congrFun hz (a, b)
    rw [Finsupp.sum, map_sum, Finset.sum_apply] at h1
    rw [Finset.sum_apply]
    exact h1
  exact linearIndependent_iff'.1 q.linearIndependent c.support (fun j => c j a) h i hi

theorem mem_range_Phi (h : A × B → K) : (∃ z, Phi K A B z = h) ↔ IsSumOfProducts h := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
    refine ⟨S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2,
      fun a b => ?_⟩
    rw [map_sum, Finset.sum_apply, ← Finset.sum_coe_sort, ← S.equivFin.symm.sum_comp]
    rfl
  · rintro ⟨n, f, g, hfg⟩
    refine ⟨∑ i, f i ⊗ₜ[K] g i, ?_⟩
    funext x
    rw [map_sum, Finset.sum_apply]
    exact (hfg x.1 x.2).symm

/-- A function that is `1` at the pairs `(k, k)` and `0` at the other pairs `(k, l)` of two infinite
sequences without repetition is not a finite sum of products. -/
theorem not_isSumOfProducts (x : ℕ → A) (y : ℕ → B) (h : A × B → K)
    (hh : ∀ k l, h (x k, y l) = if k = l then 1 else 0) : ¬ IsSumOfProducts h := by
  rintro ⟨n, f, g, hfg⟩
  -- the `n + 1` rows `l ↦ h (x k, y l)` are combinations of `n` rows, yet independent
  let G : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) :=
    ∑ i, (LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight fun l : Fin (n + 1) => g i (y l)
  have hG : Function.Surjective G := by
    intro w
    refine ⟨fun i => ∑ k : Fin (n + 1), w k * f i (x k), ?_⟩
    funext l
    have h1 : ∀ k : Fin (n + 1), ∑ i, f i (x k) * g i (y l) = if k = l then 1 else 0 := by
      intro k
      rw [← hfg, hh]
      simp only [Fin.val_inj]
    simp only [G, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h1]
    simp
  have h2 := LinearMap.finrank_le_finrank_of_surjective hG
  simp at h2
end

/-- The claim `m5`. -/
theorem certificate {K : Type*} [Field K] :
    (∀ (A B : Type*) [Nonempty A] [Nonempty B],
      -- there is exactly one such linear map
      (∃! Φ : (A → K) ⊗[K] (B → K) →ₗ[K] (A × B → K),
        ∀ f g a b, Φ (f ⊗ₜ[K] g) (a, b) = f a * g b) ∧
      ∀ Φ : (A → K) ⊗[K] (B → K) →ₗ[K] (A × B → K),
        (∀ f g a b, Φ (f ⊗ₜ[K] g) (a, b) = f a * g b) →
        -- it is injective
        Function.Injective Φ ∧
        -- it is bijective if both sets are finite, and not surjective if both are infinite
        (Finite A → Finite B → Function.Bijective Φ) ∧
        (Infinite A → Infinite B → ¬ Function.Surjective Φ) ∧
        -- its image is the set of all finite sums of functions `f(a) g(b)`
        Set.range Φ = {h | IsSumOfProducts h}) ∧
    -- the function that is `1` for `a = b` and `0` otherwise is not in the image
    (∀ Φ : (ℕ → K) ⊗[K] (ℕ → K) →ₗ[K] (ℕ × ℕ → K),
      (∀ f g a b, Φ (f ⊗ₜ[K] g) (a, b) = f a * g b) →
      (fun x : ℕ × ℕ => if x.1 = x.2 then (1 : K) else 0) ∉ Set.range Φ) ∧
    -- the function `(a + b) ^ 2` over the rational numbers is
    (∀ Φ : (ℕ → ℚ) ⊗[ℚ] (ℕ → ℚ) →ₗ[ℚ] (ℕ × ℕ → ℚ),
      (∀ f g a b, Φ (f ⊗ₜ[ℚ] g) (a, b) = f a * g b) →
      (fun x : ℕ × ℕ => ((x.1 : ℚ) + x.2) ^ 2) ∈ Set.range Φ) := by
  classical
  refine ⟨fun A B _ _ => ⟨⟨Phi K A B, Phi_tmul, Phi_unique⟩, fun Φ hΦ => ?_⟩,
    fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := Phi_unique Φ hΦ
    refine ⟨Phi_injective, fun _ _ => ⟨Phi_injective, fun h => ?_⟩, fun _ _ hs => ?_,
      Set.ext mem_range_Phi⟩
    · have := Fintype.ofFinite A
      have := Fintype.ofFinite B
      refine ⟨∑ a, ∑ b, h (a, b) • (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)), ?_⟩
      funext ⟨a, b⟩
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Phi_tmul, smul_eq_mul]
      simp [Pi.single_apply]
    · let x := Infinite.natEmbedding A
      let y := Infinite.natEmbedding B
      refine not_isSumOfProducts x y
        (fun z : A × B => if ∃ k, z = (x k, y k) then (1 : K) else 0) (fun k l => ?_)
        ((mem_range_Phi _).1 (hs _))
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨m, hm⟩
        rw [Prod.mk.injEq] at hm
        rw [x.injective hm.1, y.injective hm.2]
      · rintro rfl
        exact ⟨k, rfl⟩
  · obtain rfl := Phi_unique Φ hΦ
    intro h
    exact not_isSumOfProducts id id _ (fun k l => rfl) ((mem_range_Phi _).1 h)
  · obtain rfl := Phi_unique Φ hΦ
    refine (mem_range_Phi _).2 ⟨3, ![fun a => (a : ℚ) ^ 2, fun a => 2 * a, fun _ => 1],
      ![fun _ => 1, fun b => b, fun b => (b : ℚ) ^ 2], fun a b => ?_⟩
    simp [Fin.sum_univ_three]
    ring

end Arche.Developments.PlaceForPairs.Claim5
