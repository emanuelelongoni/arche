import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace Arche.Developments.BasketsAndPrices.Claim2

open Module

/-!
Certificate for the claim `m2` of `dev.lin.dual.second.baskets-and-prices`, stated in the section
"Measuring the measurements".
-/

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The matching `J_B` of a basis `b`: the linear map from `V` to its dual space that sends each
`b i` to the coordinate functional `b_i^*`. -/
noncomputable def matching (b : Basis ι K V) : V →ₗ[K] Dual K V :=
  b.constr K fun i => b.coord i

/-- The evaluation `E_V` from `V` to its second dual: it sends `v` to the functional
`f ↦ f v`. -/
def evaluation (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    V →ₗ[K] Dual K (Dual K V) where
  toFun v :=
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' v w := LinearMap.ext fun f => f.map_add v w
  map_smul' a v := LinearMap.ext fun f => f.map_smul a v

/-- A vector at which every functional is 0 is the zero vector, so evaluation is injective. -/
theorem evaluation_injective : Function.Injective (evaluation K V) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  exact (forall_dual_apply_eq_zero_iff K v).1 fun f => LinearMap.congr_fun hv f

/-- The claim `m2`. -/
theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    -- the value of the evaluation at `v`
    (∀ (v : V) (f : Dual K V), evaluation K V v f = f v) ∧
    -- it is injective, in every dimension
    Function.Injective (evaluation K V) ∧
    -- in finite dimension it is an isomorphism
    (FiniteDimensional K V → Function.Bijective (evaluation K V)) ∧
    -- for every finite basis `b` the coordinate functionals are a basis `d` of the dual space,
    -- and the evaluation is the matching of `d` after the matching of `b`
    (∀ (ι : Type*) [Finite ι] (b : Basis ι K V),
      ∃ d : Basis ι K (Dual K V), (∀ i, d i = b.coord i) ∧
        evaluation K V = matching d ∘ₗ matching b) := by
  refine ⟨fun _ _ => rfl, evaluation_injective, fun _ => ⟨evaluation_injective, ?_⟩, ?_⟩
  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 evaluation_injective
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
  · intro ι _ b
    classical
    have hd : ∀ i, b.dualBasis i = b.coord i := fun i => congrFun b.coe_dualBasis i
    refine ⟨b.dualBasis, hd, b.ext fun i => b.dualBasis.ext fun j => ?_⟩
    have h1 : matching b (b i) = b.dualBasis i := (b.constr_basis K _ i).trans (hd i).symm
    have h2 : matching b.dualBasis (b.dualBasis i) = b.dualBasis.coord i :=
      b.dualBasis.constr_basis K _ i
    rw [LinearMap.comp_apply, h1, h2, Basis.coord_apply, Basis.repr_self]
    change b.dualBasis j (b i) = _
    rw [Basis.dualBasis_apply_self, Finsupp.single_apply]

end Arche.Developments.BasketsAndPrices.Claim2
