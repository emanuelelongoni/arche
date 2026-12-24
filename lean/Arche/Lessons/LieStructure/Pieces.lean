import Arche.Lessons.LieStructure.FormalSums
import Arche.Lessons.LieStructure.HighestWeight
import Arche.Lessons.LieStructure.SerreStructure

/-! `ring.lie-structure.weyl-character.proof`, step 4: the dimensions of the weight spaces add up over
a subrepresentation and its quotient. -/
namespace Arche.Lessons.LieStructure.Pieces
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights
  CasimirValue VermaCharacter LieStructure.Irreducible Finiteness
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

/-- Representations that are sums of weight spaces of finite dimension, with weights
`l - ∑ kᵢ αᵢ`, on which the Casimir operator is `c(l)`. -/
structure Good (a : ι → Dual ℂ H) (P : Set (Dual ℂ H)) {κ : Type*} [Fintype κ] (x y : κ → L)
    (l : Dual ℂ H) (Y : Type*) [AddCommGroup Y] [Module ℂ Y] [LieRingModule L Y]
    [LieModule ℂ L Y] : Prop where
  top : ⨆ μ, wt H Y μ = ⊤
  cone : ∀ μ, wt H Y μ ≠ ⊥ → ∃ k : ι → ℕ, μ = l - ∑ i, k i • a i
  fin : ∀ μ, FiniteDimensional ℂ (wt H Y μ)
  cas : ∀ v : Y, ∑ i, ⁅x i, ⁅y i, v⁆⁆ = c hL hH P l • v

section Sub
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [LieRingModule L Y] [LieModule ℂ L Y]

omit [FiniteDimensional ℂ L] in
/-- A subrepresentation contains the weight components of its elements. -/
lemma component (top : ⨆ μ, wt H Y μ = ⊤) (N : LieSubmodule ℂ L Y) {x : Y} (hx : x ∈ N) :
    ∃ u : Dual ℂ H →₀ Y, (∀ μ, u μ ∈ wt H Y μ) ∧ (∀ μ, u μ ∈ N) ∧ ∑ μ ∈ u.support, u μ = x := by
  have m : x ∈ ⨆ μ, wt H Y μ := by rw [top]; trivial
  obtain ⟨u, hu, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp m
  have hs : ∑ μ ∈ u.support, u μ = x := hs
  have t := SerreStructure.terms (T := fun h : H => toEnd ℂ L Y (h : L))
    (c := fun (μ : Dual ℂ H) h => μ h) DFunLike.coe_injective (N := N.toSubmodule)
    (fun h x hx => N.lie_mem hx) u.support u (fun μ h => hu μ h) (by rw [hs]; exact hx)
  refine ⟨u, hu, fun μ => ?_, hs⟩
  by_cases h : μ ∈ u.support
  · exact t μ h
  · rw [Finsupp.notMem_support_iff.mp h]; exact N.zero_mem

omit [FiniteDimensional ℂ L] in
lemma sub_top (top : ⨆ μ, wt H Y μ = ⊤) (N : LieSubmodule ℂ L Y) : ⨆ μ, wt H N μ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  obtain ⟨u, hu, hN, hs⟩ := component top N hx
  have : (⟨x, hx⟩ : N) = ∑ μ ∈ u.support, ⟨u μ, hN μ⟩ := Subtype.ext (by
    exact hs.symm.trans (map_sum N.toSubmodule.subtype (fun μ => (⟨u μ, hN μ⟩ : N)) _).symm)
  rw [this]
  exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ fun h => Subtype.ext (hu μ h)

lemma quot_wt (hH : IsMaxToral H) (top : ⨆ μ, wt H Y μ = ⊤) (N : LieSubmodule ℂ L Y)
    (μ : Dual ℂ H) :
    wt H (Y ⧸ N) μ = (wt H Y μ).map (LieSubmodule.Quotient.mk' N : Y →ₗ[ℂ] Y ⧸ N) := by
  refine eq_of_indep (S := fun μ => (wt H Y μ).map (LieSubmodule.Quotient.mk' N : Y →ₗ[ℂ] Y ⧸ N))
    (indep (Y ⧸ N) hH.1) (fun μ => ?_) ?_ μ
  · rintro _ ⟨x, hx, rfl⟩ h
    change ⁅(h : L), LieSubmodule.Quotient.mk' N x⁆ = μ h • LieSubmodule.Quotient.mk' N x
    rw [← LieModuleHom.map_lie, hx h, map_smul]
  · rw [← Submodule.map_iSup, top, Submodule.map_top, LinearMap.range_eq_top]
    exact LieSubmodule.Quotient.surjective_mk' N

lemma quot_top (hH : IsMaxToral H) (top : ⨆ μ, wt H Y μ = ⊤) (N : LieSubmodule ℂ L Y) :
    ⨆ μ, wt H (Y ⧸ N) μ = ⊤ := by
  simp only [quot_wt hH top N]
  rw [← Submodule.map_iSup, top, Submodule.map_top, LinearMap.range_eq_top]
  exact LieSubmodule.Quotient.surjective_mk' N

/-- The multiplicities of a subrepresentation and of its quotient add up. -/
theorem additive (hH : IsMaxToral H) (top : ⨆ μ, wt H Y μ = ⊤) (N : LieSubmodule ℂ L Y)
    (μ : Dual ℂ H) [FiniteDimensional ℂ (wt H Y μ)] :
    finrank ℂ (wt H Y μ) = finrank ℂ (wt H (Y ⧸ N) μ) + finrank ℂ (wt H N μ) := by
  let q : wt H Y μ →ₗ[ℂ] Y ⧸ N :=
    (LieSubmodule.Quotient.mk' N : Y →ₗ[ℂ] Y ⧸ N) ∘ₗ (wt H Y μ).subtype
  have r : LinearMap.range q = wt H (Y ⧸ N) μ := by
    rw [quot_wt hH top, LinearMap.range_comp, Submodule.range_subtype]
  let k : LinearMap.ker q ≃ₗ[ℂ] wt H N μ :=
    { toFun := fun z => ⟨⟨z.1.1, (LieSubmodule.Quotient.mk_eq_zero N).mp z.2⟩, fun h =>
        Subtype.ext (z.1.2 h)⟩
      invFun := fun z => ⟨⟨z.1.1, fun h => congrArg Subtype.val (z.2 h)⟩,
        (LieSubmodule.Quotient.mk_eq_zero N).mpr z.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← q.finrank_range_add_finrank_ker, r, k.finrank_eq]

omit [FiniteDimensional ℂ L] in
/-- Isomorphic representations have the same multiplicities. -/
lemma finrank_iso {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [LieRingModule L Z] [LieModule ℂ L Z]
    (T : Y ≃ₗ⁅ℂ,L⁆ Z) (μ : Dual ℂ H) : finrank ℂ (wt H Y μ) = finrank ℂ (wt H Z μ) := by
  have key {Y Z : Type _} [AddCommGroup Y] [Module ℂ Y] [LieRingModule L Y] [LieModule ℂ L Y]
      [AddCommGroup Z] [Module ℂ Z] [LieRingModule L Z] [LieModule ℂ L Z] (T : Y ≃ₗ⁅ℂ,L⁆ Z)
      {x : Y} (hx : x ∈ wt H Y μ) : T x ∈ wt H Z μ := fun h => by
    have := T.toLieModuleHom.map_lie (h : L) x
    change T ⁅(h : L), x⁆ = ⁅(h : L), T x⁆ at this
    rw [← this, hx h]
    exact T.toLinearEquiv.map_smul _ _
  refine LinearEquiv.finrank_eq (T.toLinearEquiv.ofSubmodules _ _ ?_)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩; exact key T hx
  · intro hz
    refine ⟨T.symm z, fun h => ?_, T.apply_symm_apply z⟩
    apply T.injective
    have := T.toLieModuleHom.map_lie (h : L) (T.symm z)
    change T ⁅(h : L), T.symm z⁆ = ⁅(h : L), T (T.symm z)⁆ at this
    rw [this, T.apply_symm_apply, hz h]
    exact ((T.toLinearEquiv.map_smul _ _).trans (congrArg _ (T.apply_symm_apply z))).symm

variable {κ : Type*} [Fintype κ] {x y : κ → L} {l : Dual ℂ H}
variable {hL hH}

lemma Good.sub (h : Good hL hH a P x y l Y) (N : LieSubmodule ℂ L Y) : Good hL hH a P x y l N where
  top := sub_top h.top N
  cone μ ne := h.cone μ fun b => ne (by
    rw [eq_bot_iff]
    intro z hz
    have : (z : Y) ∈ wt H Y μ := fun h => congrArg Subtype.val (hz h)
    rw [b] at this
    exact Subtype.ext this)
  fin μ := by
    have := h.fin μ
    let j : wt H N μ →ₗ[ℂ] wt H Y μ :=
      { toFun := fun z => ⟨z.1.1, fun h => congrArg Subtype.val (z.2 h)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective j fun z z' e =>
      Subtype.ext (Subtype.ext (congrArg (fun t : wt H Y μ => (t : Y)) e))
  cas v := Subtype.ext (by
    exact (map_sum N.toSubmodule.subtype (fun i => ⁅x i, ⁅y i, v⁆⁆) _).trans (h.cas v))

lemma Good.quot (h : Good hL hH a P x y l Y) (N : LieSubmodule ℂ L Y) :
    Good hL hH a P x y l (Y ⧸ N) where
  top := quot_top hH h.top N
  cone μ ne := h.cone μ fun b => ne (by rw [quot_wt hH h.top, b, Submodule.map_bot])
  fin μ := by
    have := h.fin μ
    rw [quot_wt hH h.top]; infer_instance
  cas v := by
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N v
    simp only [← LieModuleHom.map_lie]
    rw [← map_sum, h.cas, map_smul]

end Sub
end Arche.Lessons.LieStructure.Pieces
