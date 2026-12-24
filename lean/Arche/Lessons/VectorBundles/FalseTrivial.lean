import Arche.Lessons.VectorBundles.Tangent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! top.bundles.false-trivial.witness. -/

noncomputable section
open Set Topology Matrix Metric
namespace Arche.Lessons.VectorBundles.FalseTrivial
open Shared Shared.VBundle Cocycles Sections

universe u v

/-- top.bundles.false-trivial: a trivial summand can be cancelled. -/
def Claim : Prop := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (E : VBundle.{0, 0} ℝ X) (m : ℕ), (E.sum (trivial ℝ X m)).IsTrivial → E.IsTrivial

/-- The tangent bundle of `S²` is stably trivial and not trivial. -/
theorem example_sphere : Isom ((Tangent.TS 2).sum (trivial ℝ (Tangent.S 2) 1))
    (trivial ℝ (Tangent.S 2) 3) ∧ ¬ (Tangent.TS 2).IsTrivial :=
  ⟨Tangent.stable 2, Tangent.not_trivial (by norm_num) even_two⟩

/-- top.bundles.false-trivial.witness. The claim is false. -/
theorem witness : ¬ Claim := fun h =>
  example_sphere.2 (h (Tangent.S 2) (Tangent.TS 2) 1 ⟨3, example_sphere.1⟩)

/-! ### The rank one -/

variable {X : Type u} [TopologicalSpace X] {E : VBundle.{u, v} ℝ X} {m : ℕ}

section Determinant
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (L : (V × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (m + 1) → ℝ))

/-- The vectors `L(e), u_1, …, u_m`, where `u_j` is the image of the basis vector with the number `j`
of the second summand. -/
def family (e : V) : Fin (m + 1) → Fin (m + 1) → ℝ :=
  Fin.cons (L (e, 0)) fun j => L (0, Pi.single j 1)

lemma family_update (e : V) :
    (Matrix.of (family L e))ᵀ = updateCol (Matrix.of (family L 0))ᵀ 0 (L (e, 0)) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [family]
  · rw [updateCol_ne (Fin.succ_ne_zero j)]; simp [family]

/-- `δ(e)` is the determinant of the matrix with these columns. It is linear in `e`. -/
def δ : V →ₗ[ℝ] ℝ where
  toFun e := det (Matrix.of (family L e))ᵀ
  map_add' e e' := by
    rw [family_update, family_update L e, family_update L e', ← det_updateCol_add, ← map_add,
      Prod.mk_add_mk, add_zero]
  map_smul' c e := by
    rw [family_update, family_update L e, RingHom.id_apply, smul_eq_mul, ← det_updateCol_smul,
      ← map_smul, Prod.smul_mk, smul_zero]

/-- `δ(e) ≠ 0` for `e ≠ 0`, because the columns are linearly independent. -/
lemma δ_ne (e : V) (he : e ≠ 0) : δ L e ≠ 0 := by
  let w : Fin (m + 1) → V × (Fin m → ℝ) := Fin.cons (e, 0) fun j => (0, Pi.single j 1)
  have hw : LinearIndependent ℝ w := by
    refine linearIndependent_finCons.2 ⟨?_, fun h => ?_⟩
    · refine LinearIndependent.of_comp (LinearMap.snd ℝ V (Fin m → ℝ)) ?_
      have := (Pi.basisFun ℝ (Fin m)).linearIndependent
      convert this using 1
      funext j
      simp
    · have : Submodule.span ℝ (range fun j : Fin m => ((0, Pi.single j 1) : V × (Fin m → ℝ))) ≤
          LinearMap.ker (LinearMap.fst ℝ V (Fin m → ℝ)) :=
        Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 rfl)
      exact he (LinearMap.mem_ker.1 (this h))
  have hf : LinearIndependent ℝ (family L e) := by
    have := hw.map' L.toLinearMap L.ker
    convert this using 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  have : IsUnit (Matrix.of (family L e)) := Matrix.linearIndependent_row_iff_isUnit.1 hf
  change det _ ≠ 0
  rw [det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

end Determinant

/-- top.bundles.false-trivial.witness, the paragraph on the rank one: a line bundle `E` for which
`E ⊕ m` is trivial is trivial. The base may be any space. -/
theorem rank_one (hE : E.HasRank 1) (h : (E.sum (trivial ℝ X m)).IsTrivial) : E.IsTrivial := by
  obtain ⟨k, ⟨ψ⟩⟩ := h
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨1, isom_of_bijective ⟨fun x => hX.elim x, continuous_iff_continuousAt.2
      fun e => hX.elim e.base⟩ fun x => hX.elim x⟩
  have hk : k = m + 1 := by
    have h := (ψ.lin x₀).finrank_eq
    have h1 : Module.finrank ℝ ((E.sum (trivial ℝ X m)).Fib x₀) =
      Module.finrank ℝ (E.Fib x₀) + Module.finrank ℝ (Fin m → ℝ) := Module.finrank_prod
    have h2 : Module.finrank ℝ ((trivial ℝ X k).Fib x₀) = k := Module.finrank_fin_fun ℝ
    rw [h1, h2, hE, Module.finrank_fin_fun] at h
    omega
  subst hk
  have cψ : ∀ (e : E.Total → E.Total) (t : Fin m → ℝ), Continuous e →
      Continuous fun y => ψ.lin (e y).base ((e y).vec, t) := fun e t he =>
    (trivial_continuous_iff.1 (ψ.cont.comp (sum_continuous_iff.2 ⟨he, trivial_continuous_iff.2
      ⟨E.cont_base.comp he, continuous_const⟩⟩ :
        Continuous fun y => (⟨(e y).base, ((e y).vec, t)⟩ : (E.sum (trivial ℝ X m)).Total)))).2
  let f : Hom E (trivial ℝ X 1) :=
    { lin := fun x => LinearMap.pi fun _ => δ (ψ.lin x)
      cont := trivial_continuous_iff.2 ⟨E.cont_base, continuous_pi fun _ => by
        refine Continuous.matrix_det (Continuous.matrix_transpose (continuous_pi fun i => ?_))
        refine Fin.cases ?_ (fun i => ?_) i
        · exact cψ id 0 continuous_id
        · exact cψ (fun y => ⟨y.base, 0⟩) (Pi.single i 1)
            ((0 : Sec E).cont.comp E.cont_base)⟩ }
  have inj : ∀ x, Function.Injective (f.lin x) := fun x => by
    rw [injective_iff_map_eq_zero]
    intro e he
    by_contra h0
    exact δ_ne (ψ.lin x) e h0 (congrFun he 0)
  exact ⟨1, isom_of_bijective f fun x => ⟨inj x,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hE x).trans (Module.finrank_fin_fun ℝ).symm)).1 (inj x)⟩⟩

end Arche.Lessons.VectorBundles.FalseTrivial
