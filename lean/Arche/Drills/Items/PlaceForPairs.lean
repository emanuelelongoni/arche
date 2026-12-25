import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Drills.Items.PlaceForPairs

/-!
Certificates for the drills of `library/drills/dev.lin.tensors.universal.place-for-pairs.yaml`.

The tensor product is Mathlib's `U ⊗[ℝ] V`, with the products `u ⊗ₜ[ℝ] v`. A vector `(x₁, x₂)` of the
plane is a function `u : Fin 2 → ℝ`, with `x₁ = u 0` and `x₂ = u 1`.
-/

open Module TensorProduct

section General

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The map `f` of two vectors is bilinear: it is linear in `u` when `v` is held fixed, and linear in
`v` when `u` is held fixed. -/
def IsBilinear (f : U → V → W) : Prop :=
  (∀ v, IsLinearMap ℝ fun u => f u v) ∧ ∀ u, IsLinearMap ℝ fun v => f u v

/-- The product `u ⊗ v` is linear in `u` and linear in `v`. -/
lemma tmul_bilinear : IsBilinear fun (u : U) (v : V) => u ⊗ₜ[ℝ] v :=
  ⟨fun v => ⟨fun a b => add_tmul a b v, fun c a => (smul_tmul' c a v).symm⟩,
    fun u => ⟨fun a b => tmul_add u a b, fun c a => tmul_smul c u a⟩⟩

/-- For a bilinear `f` there is exactly one linear map on the tensor product with the value `f u v` at
`u ⊗ v`. -/
lemma exists_unique {f : U → V → W} (hf : IsBilinear f) :
    ∃! σ : U ⊗[ℝ] V →ₗ[ℝ] W, ∀ u v, σ (u ⊗ₜ[ℝ] v) = f u v := by
  refine ⟨TensorProduct.lift (LinearMap.mk₂ ℝ f (fun a b v => (hf.1 v).map_add a b)
    (fun c a v => (hf.1 v).map_smul c a) (fun u => (hf.2 u).map_add)
    fun c u => (hf.2 u).map_smul c), fun u v => by simp, fun τ hτ => ?_⟩
  exact TensorProduct.ext' fun u v => by simp [hτ]

/-- There is a linear map on the tensor product with the value `f u v` at `u ⊗ v` for all `u` and `v`
exactly if `f` is bilinear. -/
lemma exists_iff (f : U → V → W) :
    (∃ σ : U ⊗[ℝ] V →ₗ[ℝ] W, ∀ u v, σ (u ⊗ₜ[ℝ] v) = f u v) ↔ IsBilinear f := by
  refine ⟨fun ⟨σ, h⟩ => ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_,
    fun c a => ?_⟩⟩, fun hf => (exists_unique hf).exists⟩
  · simp only [← h, add_tmul, map_add]
  · simp only [← h, ← smul_tmul', map_smul]
  · simp only [← h, tmul_add, map_add]
  · simp only [← h, tmul_smul, map_smul]

/-- A product of two vectors other than `0` is not `0`. -/
lemma tmul_ne {u : U} {v : V} (hu : u ≠ 0) (hv : v ≠ 0) : u ⊗ₜ[ℝ] v ≠ 0 := by
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one ℝ hu
  obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one ℝ hv
  have hb : IsBilinear fun (a : U) (b : V) => f a * g b :=
    ⟨fun v => ⟨fun a b => by simp [add_mul], fun c a => by simp [mul_assoc]⟩,
      fun u => ⟨fun a b => by simp [mul_add], fun c a => by simp [mul_left_comm]⟩⟩
  obtain ⟨σ, hσ⟩ := (exists_unique hb).exists
  intro h
  have := hσ u v
  rw [h, map_zero, hf, hg] at this
  norm_num at this

end General

/-- The area with a sign, `x₁y₂ - x₂y₁`, is bilinear. -/
lemma area_bilinear : IsBilinear fun u v : Fin 2 → ℝ => u 0 * v 1 - u 1 * v 0 := by
  refine ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_, fun c a => ?_⟩⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-! ### One vector at a time -/

/-- Drill `dev.lin.tensors.universal.place-for-pairs/which-are-bilinear`. The first and the fourth
expression are bilinear, and the other three are not. The other parts are the explanation: the fourth
multiplied out; `x₁ + y₁` is `1` for `u = 0` and `y₁ = 1`; `x₁x₂` becomes four times as large if `u` is
doubled, and it is not always `0`; `x₁y₁ + 1` is `1` for `u = 0`; and a bilinear map is `0` for
`u = 0`. -/
theorem which_are_bilinear :
    IsBilinear (fun u v : Fin 2 → ℝ => u 0 * v 1) ∧
    ¬ IsBilinear (fun u v : Fin 2 → ℝ => u 0 + v 0) ∧
    ¬ IsBilinear (fun u _ : Fin 2 → ℝ => u 0 * u 1) ∧
    IsBilinear (fun u v : Fin 2 → ℝ => (u 0 + u 1) * (v 0 - v 1)) ∧
    ¬ IsBilinear (fun u v : Fin 2 → ℝ => u 0 * v 0 + 1) ∧
    (∀ u v : Fin 2 → ℝ, (u 0 + u 1) * (v 0 - v 1) =
      u 0 * v 0 - u 0 * v 1 + u 1 * v 0 - u 1 * v 1) ∧
    (∀ v : Fin 2 → ℝ, v 0 = 1 → (0 : Fin 2 → ℝ) 0 + v 0 = 1) ∧
    (∀ u : Fin 2 → ℝ, ((2 : ℝ) • u) 0 * ((2 : ℝ) • u) 1 = 4 * (u 0 * u 1)) ∧
    (∃ u : Fin 2 → ℝ, u 0 * u 1 ≠ 0) ∧
    (∀ v : Fin 2 → ℝ, (0 : Fin 2 → ℝ) 0 * v 0 + 1 = 1) ∧
    ∀ f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ, IsBilinear f → ∀ v, f 0 v = 0 := by
  have zero (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (hf : IsBilinear f) (v) : f 0 v = 0 :=
    (hf.1 v).map_zero
  refine ⟨?_, fun h => ?_, fun h => ?_, ?_, fun h => ?_, fun u v => by ring,
    fun v hv => by simp [hv], fun u => ?_, ⟨![1, 1], by simp⟩, fun v => by simp, zero⟩
  · refine ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_, fun c a => ?_⟩⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  · simpa using zero _ h ![1, 0]
  · have := (h.1 0).map_smul 2 ![1, 1]
    norm_num at this
  · refine ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_, fun c a => ?_⟩⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  · simpa using zero _ h 0
  · simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Drill `dev.lin.tensors.universal.place-for-pairs/values-of-a-bilinear-map`, for all real vector
spaces. The values are `30`, `3` and `11`. The other parts: a factor comes out of each place, and there
are such a map and such vectors. -/
theorem values_of_a_bilinear_map :
    (∀ {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (f : U → V → ℝ),
      IsBilinear f →
      (∀ (u u' : U) (v : V), f u v = 3 → f u' v = 4 →
        f ((2 : ℝ) • u) ((5 : ℝ) • v) = 30 ∧ f (-u) (-v) = 3 ∧ f (u + (2 : ℝ) • u') v = 11) ∧
      ∀ (a b : ℝ) (u : U) (v : V), f (a • u) (b • v) = a * b * f u v) ∧
    ∃ (f : ℝ → ℝ → ℝ) (u u' v : ℝ), IsBilinear f ∧ f u v = 3 ∧ f u' v = 4 := by
  refine ⟨fun {U V} _ _ _ _ f hf => ?_, fun x y => x * y, 3, 4, 1, ?_, by norm_num, by norm_num⟩
  · have out (a b : ℝ) (u : U) (v : V) : f (a • u) (b • v) = a * b * f u v := by
      rw [(hf.1 _).map_smul a u, (hf.2 u).map_smul b v, smul_eq_mul, smul_eq_mul, mul_assoc]
    refine ⟨fun u u' v h h' => ⟨?_, ?_, ?_⟩, out⟩
    · rw [out, h]; norm_num
    · rw [← neg_one_smul ℝ u, ← neg_one_smul ℝ v, out, h]; norm_num
    · rw [(hf.1 v).map_add, (hf.1 v).map_smul, h, h', smul_eq_mul]; norm_num
  · refine ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_, fun c a => ?_⟩⟩ <;>
      simp only [smul_eq_mul] <;> ring

/-! ### Rules for the sign -/

/-- Drill `dev.lin.tensors.universal.place-for-pairs/where-may-a-factor-stand`. The first, the second and
the fourth tensor are equal to `(2u) ⊗ v` in all real vector spaces. The third is not: whenever neither
space is `0`, there are `u` and `v` for which it is different. The other parts are the explanation: every
factor may be moved; `u ⊗ v + u ⊗ v = 2 (u ⊗ v)`; `(2u) ⊗ (2v) = 4 (u ⊗ v)`; and this is different from
`(2u) ⊗ v` exactly if `u ⊗ v ≠ 0`. -/
theorem where_may_a_factor_stand {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] :
    (∀ (u : U) (v : V), ((2 : ℝ) • u) ⊗ₜ[ℝ] v = u ⊗ₜ[ℝ] ((2 : ℝ) • v)) ∧
    (∀ (u : U) (v : V), ((2 : ℝ) • u) ⊗ₜ[ℝ] v = (2 : ℝ) • (u ⊗ₜ[ℝ] v)) ∧
    (Nontrivial U → Nontrivial V →
      ¬ ∀ (u : U) (v : V), ((2 : ℝ) • u) ⊗ₜ[ℝ] v = ((2 : ℝ) • u) ⊗ₜ[ℝ] ((2 : ℝ) • v)) ∧
    (∀ (u : U) (v : V), ((2 : ℝ) • u) ⊗ₜ[ℝ] v = u ⊗ₜ[ℝ] v + u ⊗ₜ[ℝ] v) ∧
    (∀ (a : ℝ) (u : U) (v : V), (a • u) ⊗ₜ[ℝ] v = u ⊗ₜ[ℝ] (a • v) ∧
      (a • u) ⊗ₜ[ℝ] v = a • (u ⊗ₜ[ℝ] v)) ∧
    (∀ (u : U) (v : V), u ⊗ₜ[ℝ] v + u ⊗ₜ[ℝ] v = (2 : ℝ) • (u ⊗ₜ[ℝ] v)) ∧
    (∀ (u : U) (v : V), ((2 : ℝ) • u) ⊗ₜ[ℝ] ((2 : ℝ) • v) = (4 : ℝ) • (u ⊗ₜ[ℝ] v)) ∧
    ∀ (u : U) (v : V), ((2 : ℝ) • u) ⊗ₜ[ℝ] ((2 : ℝ) • v) ≠ ((2 : ℝ) • u) ⊗ₜ[ℝ] v ↔
      u ⊗ₜ[ℝ] v ≠ 0 := by
  have front (a : ℝ) (u : U) (v : V) : (a • u) ⊗ₜ[ℝ] v = a • (u ⊗ₜ[ℝ] v) := (smul_tmul' a u v).symm
  have four (u : U) (v : V) : ((2 : ℝ) • u) ⊗ₜ[ℝ] ((2 : ℝ) • v) = (4 : ℝ) • (u ⊗ₜ[ℝ] v) := by
    rw [front, tmul_smul, smul_smul]; norm_num
  have diff (u : U) (v : V) : ((2 : ℝ) • u) ⊗ₜ[ℝ] ((2 : ℝ) • v) ≠ ((2 : ℝ) • u) ⊗ₜ[ℝ] v ↔
      u ⊗ₜ[ℝ] v ≠ 0 := by
    rw [four, front, Ne, ← sub_eq_zero, ← sub_smul, smul_eq_zero]
    norm_num
  refine ⟨fun u v => smul_tmul _ _ _, front 2, fun _ _ h => ?_, fun u v => ?_,
    fun a u v => ⟨smul_tmul _ _ _, front a u v⟩, fun u v => (two_smul ℝ _).symm, four, diff⟩
  · obtain ⟨u, hu⟩ := exists_ne (0 : U)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact (diff u v).2 (tmul_ne hu hv) (h u v).symm
  · rw [front, two_smul]

/-- Drill `dev.lin.tensors.universal.place-for-pairs/is-order-free`. No: the two tensors are different.
The other parts are the explanation: `x₁y₂ - x₂y₁` is bilinear, and there is a linear map with this value
at `u ⊗ v`; each such map has the value `1` at `e₁ ⊗ e₂` and `-1` at `e₂ ⊗ e₁`. -/
theorem is_order_free :
    (![1, 0] : Fin 2 → ℝ) ⊗ₜ[ℝ] (![0, 1] : Fin 2 → ℝ) ≠ ![0, 1] ⊗ₜ[ℝ] ![1, 0] ∧
    IsBilinear (fun u v : Fin 2 → ℝ => u 0 * v 1 - u 1 * v 0) ∧
    (∃ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      ∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 * v 1 - u 1 * v 0) ∧
    ∀ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      (∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 * v 1 - u 1 * v 0) →
      σ (![1, 0] ⊗ₜ[ℝ] ![0, 1]) = 1 ∧ σ (![0, 1] ⊗ₜ[ℝ] ![1, 0]) = -1 := by
  have ex := (exists_unique area_bilinear).exists
  have val (σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (h : ∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 * v 1 - u 1 * v 0) :
      σ (![1, 0] ⊗ₜ[ℝ] ![0, 1]) = 1 ∧ σ (![0, 1] ⊗ₜ[ℝ] ![1, 0]) = -1 := by
    rw [h, h]; simp
  refine ⟨fun h => ?_, area_bilinear, ex, val⟩
  obtain ⟨σ, hσ⟩ := ex
  have h1 := (val σ hσ).1
  rw [h, (val σ hσ).2] at h1
  norm_num at h1

/-! ### Which rules define a map? -/

/-- The length of a vector of the plane. -/
noncomputable def length (u : Fin 2 → ℝ) : ℝ := √(u 0 ^ 2 + u 1 ^ 2)

/-- Drill `dev.lin.tensors.universal.place-for-pairs/which-rules-are-allowed`. There is a linear map for
the second, the third and the fifth rule, and none for the first and the fourth. The other parts are the
explanation: for all real vector spaces there is a linear map for a rule exactly if the rule is linear in
`u` and linear in `v`, and then only one; `u ⊗ 0 = 0`, while `u + 0 = u`; `(-u) ⊗ v = -(u ⊗ v)`; `-u` and
`u` have the same length; and the product of the lengths is not always `0`. -/
theorem which_rules_are_allowed :
    (¬ ∃ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ u v, σ (u ⊗ₜ[ℝ] v) = u + v) ∧
    (∃ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ),
      ∀ u v, σ (u ⊗ₜ[ℝ] v) = v ⊗ₜ[ℝ] u) ∧
    (∃ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      ∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 * v 1 - u 1 * v 0) ∧
    (¬ ∃ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      ∀ u v, σ (u ⊗ₜ[ℝ] v) = length u * length v) ∧
    (∃ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 • v) ∧
    (∀ {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W] (f : U → V → W),
      ((∃ σ : U ⊗[ℝ] V →ₗ[ℝ] W, ∀ u v, σ (u ⊗ₜ[ℝ] v) = f u v) ↔ IsBilinear f) ∧
      ∀ σ τ : U ⊗[ℝ] V →ₗ[ℝ] W, (∀ u v, σ (u ⊗ₜ[ℝ] v) = f u v) →
        (∀ u v, τ (u ⊗ₜ[ℝ] v) = f u v) → σ = τ) ∧
    (∀ u : Fin 2 → ℝ, u ⊗ₜ[ℝ] (0 : Fin 2 → ℝ) = 0 ∧ u + 0 = u) ∧
    (∀ u v : Fin 2 → ℝ, (-u) ⊗ₜ[ℝ] v = -(u ⊗ₜ[ℝ] v)) ∧
    (∀ u : Fin 2 → ℝ, length (-u) = length u) ∧
    ∃ u v : Fin 2 → ℝ, length u * length v ≠ 0 := by
  have neg (u : Fin 2 → ℝ) : length (-u) = length u := by simp [length]
  have one : length ![1, 0] = 1 := by simp [length]
  refine ⟨fun ⟨σ, h⟩ => ?_, ?_, (exists_unique area_bilinear).exists, fun ⟨σ, h⟩ => ?_, ?_,
    fun f => ⟨exists_iff f, fun σ τ h h' => TensorProduct.ext' fun u v => by rw [h, h']⟩,
    fun u => ⟨tmul_zero _ _, add_zero u⟩, fun u v => neg_tmul u v, neg,
    ⟨![1, 0], ![1, 0], by simp [one]⟩⟩
  · have := h ![1, 0] 0
    rw [tmul_zero, map_zero, add_zero] at this
    simpa using congrFun this 0
  · exact (exists_iff _).2 ⟨tmul_bilinear.2, tmul_bilinear.1⟩
  · have := h (-![1, 0]) ![1, 0]
    rw [neg_tmul, map_neg, h, neg, one] at this
    norm_num at this
  · refine (exists_iff _).2 ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_,
      fun c a => ?_⟩⟩
    · simp [add_smul]
    · simp [mul_smul]
    · exact smul_add _ _ _
    · exact smul_comm _ _ _

/-- Drill `dev.lin.tensors.universal.place-for-pairs/value-on-a-sum`. There is exactly one linear map with
the given values on the products, and its three values are `2`, `0` and `11`. The last part is the
explanation: the values at the four products of basis vectors. -/
theorem value_on_a_sum :
    (∃! σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      ∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 * v 0 + u 1 * v 1) ∧
    ∀ (e₁ e₂ : Fin 2 → ℝ), e₁ = ![1, 0] → e₂ = ![0, 1] →
      ∀ σ : (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      (∀ u v, σ (u ⊗ₜ[ℝ] v) = u 0 * v 0 + u 1 * v 1) →
      (σ (e₁ ⊗ₜ[ℝ] e₁ + e₂ ⊗ₜ[ℝ] e₂) = 2 ∧
        σ (e₁ ⊗ₜ[ℝ] e₂ + e₂ ⊗ₜ[ℝ] e₁) = 0 ∧
        σ ((e₁ + (2 : ℝ) • e₂) ⊗ₜ[ℝ] ((3 : ℝ) • e₁ + (4 : ℝ) • e₂)) = 11) ∧
      σ (e₁ ⊗ₜ[ℝ] e₁) = 1 ∧ σ (e₂ ⊗ₜ[ℝ] e₂) = 1 ∧ σ (e₁ ⊗ₜ[ℝ] e₂) = 0 ∧
        σ (e₂ ⊗ₜ[ℝ] e₁) = 0 := by
  constructor
  · refine exists_unique ⟨fun v => ⟨fun a b => ?_, fun c a => ?_⟩, fun u => ⟨fun a b => ?_,
      fun c a => ?_⟩⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  · rintro _ _ rfl rfl σ h
    simp only [map_add σ, h]
    norm_num

/-! ### How large? -/

/-- The space of all bilinear maps from `U × V` to `ℝ`: they are added and scaled value by value. -/
def bilinearMaps (U V : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ (U × V → ℝ) where
  carrier := {f | IsBilinear fun u v => f (u, v)}
  add_mem' hf hg := ⟨fun v => (hf.1 v).mk' _ + (hg.1 v).mk' _ |>.isLinear,
    fun u => (hf.2 u).mk' _ + (hg.2 u).mk' _ |>.isLinear⟩
  zero_mem' := ⟨fun _ => (0 : U →ₗ[ℝ] ℝ).isLinear, fun _ => (0 : V →ₗ[ℝ] ℝ).isLinear⟩
  smul_mem' c _ hf := ⟨fun v => (c • (hf.1 v).mk' _).isLinear, fun u => (c • (hf.2 u).mk' _).isLinear⟩

/-- A linear map on `U ⊗ V` is the same as a bilinear map on `U × V`: `σ` goes to the map with the value
`σ (u ⊗ v)` at `(u, v)`. -/
noncomputable def linearIsBilinear (U V : Type*) [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] : (U ⊗[ℝ] V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] bilinearMaps U V :=
  LinearEquiv.ofBijective
    { toFun σ := ⟨fun p => σ (p.1 ⊗ₜ[ℝ] p.2), (exists_iff _).1 ⟨σ, fun _ _ => rfl⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    ⟨fun _ _ h => TensorProduct.ext' fun u v => congrFun (congrArg Subtype.val h) (u, v),
      fun f => (exists_iff _).2 f.2 |>.imp fun _ h => Subtype.ext (funext fun p => h p.1 p.2)⟩

/-- Drill `dev.lin.tensors.universal.place-for-pairs/two-dimensions`. The three dimensions are `7`, `12`
and `12`. The other parts are the explanation: the products of basis vectors are a basis of `U ⊗ V`, for
any bases; and `σ ↦ ((u, v) ↦ σ (u ⊗ v))` is an isomorphism from the space of the linear maps on `U ⊗ V`,
which has the dimension `12`, to the space of the bilinear maps. -/
theorem two_dimensions {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (hU : finrank ℝ U = 3) (hV : finrank ℝ V = 4) :
    (finrank ℝ (U × V) = 7 ∧ finrank ℝ (U ⊗[ℝ] V) = 12 ∧ finrank ℝ (bilinearMaps U V) = 12) ∧
    (∀ {ι κ : Type*} (b : Basis ι ℝ U) (c : Basis κ ℝ V),
      ∃ d : Basis (ι × κ) ℝ (U ⊗[ℝ] V), ∀ i j, d (i, j) = b i ⊗ₜ[ℝ] c j) ∧
    (∃ e : (U ⊗[ℝ] V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] bilinearMaps U V,
      ∀ σ u v, (e σ : U × V → ℝ) (u, v) = σ (u ⊗ₜ[ℝ] v)) ∧
    finrank ℝ (U ⊗[ℝ] V →ₗ[ℝ] ℝ) = 12 := by
  have : Module.Finite ℝ U := finite_of_finrank_pos (by omega)
  have : Module.Finite ℝ V := finite_of_finrank_pos (by omega)
  have t : finrank ℝ (U ⊗[ℝ] V) = 12 := by rw [finrank_tensorProduct, hU, hV]
  have : Module.Finite ℝ (U ⊗[ℝ] V) := finite_of_finrank_pos (by omega)
  have l : finrank ℝ (U ⊗[ℝ] V →ₗ[ℝ] ℝ) = 12 := by rw [finrank_linearMap_self, t]
  exact ⟨⟨by rw [finrank_prod, hU, hV], t, by rw [← (linearIsBilinear U V).finrank_eq, l]⟩,
    fun b c => ⟨b.tensorProduct c, fun i j => Basis.tensorProduct_apply b c i j⟩,
    ⟨linearIsBilinear U V, fun _ _ _ => rfl⟩, l⟩

end Arche.Drills.Items.PlaceForPairs
