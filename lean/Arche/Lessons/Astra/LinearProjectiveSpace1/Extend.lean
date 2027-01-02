import Arche.Lessons.Astra.LinearProjectiveSpace1.Shared
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Extend
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V

open LinearEquiv
open scoped Classical
variable {ι : Type*} {v w : ι → Fin n → F}

/-- Match the two independent lists, extending their span isomorphism
by an isomorphism of complements. -/
lemma matchLists (hv : LinearIndependent F v) (hw : LinearIndependent F w) :
    ∃ g : V ≃ₗ[F] V, ∀ i, g (v i) = w i := by
  let f := hv.linearCombinationEquiv.symm ≪≫ₗ hw.linearCombinationEquiv
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,fun i => ?_⟩
  have h := hg (hv.linearCombinationEquiv (Finsupp.single i 1))
  simpa [f] using h.symm

/-- The diagonal correction in a basis containing the given list. -/
lemma adjust (hv : LinearIndependent F v) (j : ι) (a : Fˣ) :
    ∃ d : V ≃ₗ[F] V, d.det = a ∧ ∀ i, d (v i) = if i = j then a.val • v i else v i := by
  classical
  let s := hv.linearIndepOn_id.extend (Set.subset_univ _)
  let b : Module.Basis s F V := Module.Basis.extend hv.linearIndepOn_id
  let k (i : ι) : s := ⟨v i,LinearIndepOn.subset_extend _ _ (Set.mem_range_self i)⟩
  have bk (i : ι) : b (k i) = v i := Module.Basis.extend_apply_self _ _
  have inj : Function.Injective k := fun i l h => hv.injective (congrArg Subtype.val h)
  refine ⟨dilatransvection (f := b.coord (k j))
    (v := (a.val-1) • b (k j)) (by simp),?_,?_⟩
  · simp [← Units.val_inj,coe_det,LinearMap.transvection.det]
  · intro i
    rw [← coe_toLinearMap,dilatransvection.coe_toLinearMap,LinearMap.transvection.apply,
      ← bk i,Module.Basis.coord_apply,Module.Basis.repr_self]
    by_cases h : i = j
    · subst i
      simp only [Finsupp.single_eq_same,one_smul,ite_true]
      module
    · simp [Finsupp.single_eq_of_ne (inj.ne (Ne.symm h)),h]

lemma special (hv : LinearIndependent F v) (hw : LinearIndependent F w) (j : ι) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F, ∃ a : Fˣ,
      ∀ i, g • v i = if i = j then a.val • w i else w i := by
  obtain ⟨e,he⟩ := matchLists hv hw
  obtain ⟨d,hd,hd'⟩ := adjust hv j e.det⁻¹
  let u : _root_.SpecialLinearGroup F V := ⟨e * d,by simp [hd]⟩
  refine ⟨Matrix.SpecialLinearGroup.toLin'_equiv.symm u,e.det⁻¹,fun i => ?_⟩
  change (Matrix.SpecialLinearGroup.toLin'_equiv
    (Matrix.SpecialLinearGroup.toLin'_equiv.symm u)) • v i = _
  rw [MulEquiv.apply_symm_apply]
  change e (d (v i)) = _
  rw [hd']
  split <;> simp [he]

theorem basisRoute (F : Type*) [Field F] (n : ℕ) (_hn : 2 ≤ n) : Shared.Four F n := by
  apply Shared.four
  intro a b c d hab hcd
  obtain ⟨g,u,h⟩ := special (linearIndependent_pair_iff_ne.mpr hab)
    (linearIndependent_pair_iff_ne.mpr hcd) 0
  refine ⟨g,?_,?_⟩
  · rw [← mk_rep a,← mk_rep c,smul_mk,mk_eq_mk_iff']
    exact ⟨u.val,by simpa using (h 0).symm⟩
  · rw [← mk_rep b,← mk_rep d,smul_mk,mk_eq_mk_iff']
    exact ⟨1,by simpa using (h 1).symm⟩

end Arche.Lessons.Astra.LinearProjectiveSpace1.Extend
