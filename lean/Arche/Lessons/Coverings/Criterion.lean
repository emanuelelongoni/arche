import Mathlib

namespace Arche.Lessons.Coverings.Criterion
open Set Filter Topology
open scoped unitInterval
noncomputable section

-- Endpoint comparison and local inverse argument adapted from Mathlib/Topology/Homotopy/Lifting
-- (Copyright 2025 Junyan Xu, Apache 2.0). Products are written with Path.trans in traversal order.
open Function CategoryTheory PathConnectedSpace IsCoveringMap
open Path.Homotopic.Quotient
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {p : E → X} (cov : IsCoveringMap p) [PathConnectedSpace A] [LocallyPathConnectedSpace A]
  {f : C(A, X)} {a₀ : A} {e₀ : E}

abbrev condition (he : p e₀ = f a₀) :=
  (FundamentalGroup.map f a₀).range ≤
    (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range

omit [PathConnectedSpace A] [LocallyPathConnectedSpace A] in
lemma necessary (he : p e₀ = f a₀) (F : C(A,E)) (h : F a₀ = e₀)
    (hf : p ∘ F = f) : condition cov he := by
  subst e₀
  have hcomp : f = (⟨p,cov.continuous⟩ : C(E,X)).comp F := DFunLike.ext' hf.symm
  subst f
  rintro _ ⟨g,rfl⟩
  refine ⟨FundamentalGroup.map F a₀ g, ?_⟩
  obtain ⟨⟨γ⟩⟩ := g
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

omit [LocallyPathConnectedSpace A] in
include cov in
/-- top.coverings.criterion.proof. Uniqueness for based lifts. -/
lemma unique (F G : C(A,E)) (h : F a₀ = G a₀) (hf : p ∘ F = p ∘ G) : F = G :=
  DFunLike.ext' (cov.eq_of_comp_eq F.continuous G.continuous hf a₀ h)

omit [PathConnectedSpace A] [LocallyPathConnectedSpace A] in
open FundamentalGroup in
lemma endpoint (he : p e₀ = f a₀) (le : condition cov he)
    (γ γ' : C(I,A)) (Γ Γ' : C(I,E)) (γ_0 : γ 0 = a₀) (γ'_0 : γ' 0 = a₀)
    (Γ_0 : Γ 0 = e₀) (Γ'_0 : Γ' 0 = e₀)
    (Γ_lifts : p ∘ Γ = f.comp γ) (Γ'_lifts : p ∘ Γ' = f.comp γ')
    (γγ'1 : γ 1 = γ' 1) : Γ 1 = Γ' 1 := by
  rw [(cov.eq_liftPath_iff' <| by simp [γ_0, he]).mpr ⟨Γ_lifts, Γ_0⟩,
    (cov.eq_liftPath_iff' <| by simp [γ'_0, he]).mpr ⟨Γ'_lifts, Γ'_0⟩]
  let pγ : Path a₀ (γ 1) := ⟨γ, γ_0, rfl⟩
  let pγ' : Path a₀ (γ 1) := ⟨γ', γ'_0, γγ'1.symm⟩
  change (cov.monodromy (.mk <| pγ.map f.continuous) ⟨e₀, he⟩).val =
    (cov.monodromy (.mk <| pγ'.map f.continuous) ⟨e₀, he⟩).val
  rw [← Subtype.ext_iff]
  apply (cov.monodromy_bijective <| .mk (pγ'.map f.continuous).symm).1
  simp_rw [← monodromy_trans_apply, ← mk_trans]
  conv_rhs => rw [← eq.2 ⟨.reflTransSymm _⟩, mk_refl, monodromy_refl]
  rw [Path.map_symm, ← Path.map_trans]
  set pγγ' : Path a₀ a₀ := pγ.trans pγ'.symm
  obtain ⟨⟨⟨pΓΓ'⟩⟩, eq⟩ := le ⟨fromPath (.mk pγγ'), rfl⟩
  rw [End.ext_iff, mapOfEq_apply, map_apply_asHom, ← mk_map] at eq
  exact eq ▸ Subtype.ext (congr($(cov.monodromy_map <| .mk pΓΓ').val))

lemma construct (he : p e₀ = f a₀) (le : condition cov he) :
    ∃! F : C(A,E), F a₀ = e₀ ∧ p ∘ F = f := by
  have homeo := cov.isLocalHomeomorph
  have ex (γ : C(I,A)) (h : γ 0 = a₀) : ∃ Γ : C(I,E), Γ 0 = e₀ ∧ p ∘ Γ = f.comp γ := by
    simpa [and_comm] using cov.exists_path_lifts (f.comp γ) e₀ (by simp [h,he])
  have uniq := endpoint cov he le
  choose Γ Γ_0 Γ_lifts using ex
  let F (a : A) : E := Γ _ (somePath a₀ a).source 1
  have (a : A) : p (F a) = f a := by simpa using congr($(Γ_lifts _ (Path.source _)) 1)
  refine ⟨⟨F, continuous_iff_continuousAt.mpr fun a ↦ ?_⟩, ⟨?_, funext this⟩, fun F' ⟨F'_0, hpF'⟩ ↦
    DFunLike.ext _ _ fun a ↦ ?_⟩
  · obtain ⟨p, hep, rfl⟩ := homeo (F a)
    have hfap : f a ∈ p.target := by rw [← this]; exact p.map_source hep
    refine ContinuousAt.congr (f := p.symm ∘ f)
      ((p.continuousAt_symm hfap).comp (by fun_prop)) ?_
    have ⟨U, ⟨haU, U_conn⟩, hUp⟩ := (path_connected_basis a).mem_iff.mp
      ((p.open_target.preimage f.continuous).mem_nhds hfap)
    refine Filter.mem_of_superset haU fun x hxU ↦ ?_
    have ⟨γ, hγ⟩ := U_conn.joinedIn _ (mem_of_mem_nhds haU) _ hxU
    let Γ' : Path e₀ ((p.symm ∘ f) a) :=
      ⟨Γ _ (somePath a₀ a).source, Γ_0 .., by simp [← this, hep, F]⟩
    specialize uniq ((somePath a₀ a).trans γ).toContinuousMap _ (Γ'.trans <| γ.map' <| p.continuousOn_symm.comp
      (by fun_prop) <| by rintro _ ⟨t, rfl⟩; exact hUp (hγ _)).toContinuousMap _ (by simp)
      (somePath a₀ x).source (by simp) (Γ_0 _ (somePath a₀ x).source) _ (Γ_lifts ..) (by simp)
    · ext
      simp only [Function.comp, Path.coe_toContinuousMap, Path.trans_apply, one_div, ContinuousMap.comp_apply]
      split_ifs
      · apply congr_fun (Γ_lifts ..)
      · simp [Path.map', p.right_inv (hUp (hγ _))]
    simpa using uniq
  · exact uniq _ (.const I a₀) _ (.const I e₀) (somePath a₀ a₀).source rfl (Γ_0 ..) rfl (Γ_lifts ..)
      (by simpa) (Path.target _)
  · let γ := somePath a₀ a
    simpa using uniq _ _ (F'.comp γ.toContinuousMap) (Γ _ γ.source) γ.source γ.source (by simpa) (Γ_0 ..)
      (by simp [← Function.comp_assoc, hpF']) (Γ_lifts ..) rfl

/-- top.coverings.criterion.proof. Based existence, uniqueness and the range test. -/
theorem criterion (he : p e₀ = f a₀) :
    (∃! F : C(A,E), F a₀ = e₀ ∧ p ∘ F = f) ↔ condition cov he :=
  ⟨fun ⟨F,⟨h,hf⟩,_⟩ => necessary cov he F h hf, construct cov he⟩

omit [PathConnectedSpace A] in
include cov in
/-- top.coverings.criterion.proof. A simply connected source has trivial image. -/
theorem simple [SimplyConnectedSpace A] (he : p e₀ = f a₀) :
    ∃! F : C(A,E), F a₀ = e₀ ∧ p ∘ F = f := by
  apply (criterion cov he).2
  rintro _ ⟨g,rfl⟩
  rw [Subsingleton.elim g 1, map_one]
  exact Subgroup.one_mem _
/-- top.coverings.criterion.proof. Existence alone is equivalent to image inclusion. -/
theorem existsLift (he : p e₀ = f a₀) :
    (∃ F : C(A,E), F a₀ = e₀ ∧ p ∘ F = f) ↔ condition cov he := by
  constructor
  · rintro ⟨F,h,hf⟩
    exact necessary cov he F h hf
  · exact fun h => ((criterion cov he).2 h).exists

end
end Arche.Lessons.Coverings.Criterion
