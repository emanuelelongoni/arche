import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace Arche.Developments.PerpToItself.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.nearest.form.perpendicular-to-itself`, stated in the
section "How large is the perpendicular space?".
-/

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The vectors that are perpendicular to all vectors of `U`, for the form `b`. -/
def perp (b : LinearMap.BilinForm K V) (U : Submodule K V) : Submodule K V where
  carrier := {v | ∀ u ∈ U, b v u = 0}
  zero_mem' := fun u _ => by rw [map_zero, LinearMap.zero_apply]
  add_mem' := fun {x y} hx hy u hu => by rw [map_add, LinearMap.add_apply, hx u hu, hy u hu, add_zero]
  smul_mem' := fun c x hx u hu => by rw [map_smul, LinearMap.smul_apply, hx u hu, smul_zero]

/-- If only the zero vector is perpendicular to everything, different vectors give different
linear maps. -/
theorem injective (b : V →ₗ[K] Dual K V) (hn : ∀ v, (∀ u, b v u = 0) → v = 0) :
    Function.Injective b :=
  (injective_iff_map_eq_zero b).2 fun v hv => hn v fun u => by rw [hv, LinearMap.zero_apply]

/-- In finite dimension every linear map to `K` then arises. -/
theorem surjective [FiniteDimensional K V] (b : V →ₗ[K] Dual K V)
    (hb : Function.Injective b) : Function.Surjective b :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hb

/-- The perpendicular space goes onto the annihilator. -/
theorem map_perp (b : LinearMap.BilinForm K V) (φ : V →ₗ[K] Dual K V)
    (hφ : ∀ v w, φ v w = b v w) (hs : Function.Surjective φ) (U : Submodule K V) :
    (perp b U).map φ = U.dualAnnihilator := by
  ext f
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩ u hu
    rw [hφ]
    exact hv u hu
  · intro hf
    obtain ⟨v, rfl⟩ := hs f
    exact ⟨v, fun u hu => (hφ v u).symm.trans (hf u hu), rfl⟩

/-- The claim `m3`. The form is nondegenerate if only the zero vector is perpendicular to
everything. The annihilator of `U` consists of the linear maps to `K` that are 0 on `U`. -/
theorem certificate [FiniteDimensional K V] (b : LinearMap.BilinForm K V)
    (_hb : (∀ v w, b v w = b w v) ∨ (∀ v, b v v = 0)) (hn : perp b ⊤ = ⊥) :
    ∃ φ : V →ₗ[K] Dual K V,
      -- `φ` sends `v` to the linear map `b(v, .)`, and it is bijective
      (∀ v w, φ v w = b v w) ∧ Function.Bijective φ ∧
      -- it maps the perpendicular space of `U` onto the annihilator of `U`
      (∀ U : Submodule K V, (perp b U).map φ = U.dualAnnihilator) ∧
      (∀ (U : Submodule K V) (f : Dual K V), f ∈ U.dualAnnihilator ↔ ∀ u ∈ U, f u = 0) := by
  have hinj : Function.Injective b := injective b fun v hv => by
    have hv' : v ∈ perp b ⊤ := fun u _ => hv u
    rwa [hn, Submodule.mem_bot] at hv'
  have hsurj : Function.Surjective b := surjective b hinj
  exact ⟨b, fun _ _ => rfl, ⟨hinj, hsurj⟩, map_perp b b (fun _ _ => rfl) hsurj,
    fun U f => Submodule.mem_dualAnnihilator f⟩

end Arche.Developments.PerpToItself.Claim3
