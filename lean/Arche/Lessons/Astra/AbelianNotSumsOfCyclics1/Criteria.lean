import Mathlib

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Criteria
open scoped DirectSum
open AddSubgroup
universe u v w
variable {A : Type u} [AddCommGroup A] {ι : Type v}
open Classical

def Basis (X : Set A) : Prop :=
  0 ∉ X ∧ closure X = ⊤ ∧
    ∀ (s : Finset X) (n : X → ℤ), (∑ x ∈ s, n x • x.val) = 0 →
      ∀ x ∈ s, n x • x.val = 0

def Internal (A : Type u) [AddCommGroup A] : Prop :=
  ∃ (I : Type u) (H : I → AddSubgroup A), (∀ i, IsAddCyclic (H i)) ∧
    DirectSum.IsInternal H

def External (A : Type u) [AddCommGroup A] : Prop :=
  ∃ (I : Type u) (B : I → Type u) (_ : ∀ i, AddCommGroup (B i)),
    (∀ i, IsAddCyclic (B i)) ∧ Nonempty ((⨁ i, B i) ≃+ A)

/-- Transport the coordinate groups through the given isomorphism. -/
theorem internal_of_external {B : ι → Type w} [∀ i, AddCommGroup (B i)]
    (hc : ∀ i, IsAddCyclic (B i)) (e : (⨁ i, B i) ≃+ A) :
    ∃ H : ι → AddSubgroup A, (∀ i, IsAddCyclic (H i)) ∧ DirectSum.IsInternal H := by
  let f (i : ι) := e.toAddMonoidHom.comp (DirectSum.of B i)
  let H (i : ι) := (f i).range
  let φ (i : ι) : B i ≃+ H i :=
    AddMonoidHom.ofInjective (f := f i) (e.injective.comp (DirectSum.of_injective i))
  refine ⟨H, fun i => isAddCyclic_of_surjective (φ i) (φ i).surjective, ?_⟩
  let E : (⨁ i, B i) ≃+ (⨁ i, H i) := DFinsupp.mapRange.addEquiv φ
  have eq : (DirectSum.coeAddMonoidHom H).comp E.toAddMonoidHom = e.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i y
    have hE : E (DirectSum.of B i y) = DirectSum.of (fun k => ↥(H k)) i (φ i y) := by
      apply DirectSum.ext
      intro j
      change φ j (DirectSum.of B i y j) = DirectSum.of (fun k => ↥(H k)) i (φ i y) j
      by_cases hij : j = i
      · subst j; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ hij, DirectSum.of_eq_of_ne _ _ _ hij, map_zero]
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hE, DirectSum.coeAddMonoidHom_of]
    rfl
  have eq' : DirectSum.coeAddMonoidHom H = (E.symm.trans e).toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    have h := DFunLike.congr_fun eq (E.symm x)
    simpa using h
  unfold DirectSum.IsInternal
  rw [eq']
  exact (E.symm.trans e).bijective

theorem internal_of_basis {X : Set A} [DecidableEq X] (h : Basis X) :
    DirectSum.IsInternal (fun x : X => zmultiples x.val) := by
  let H (x : X) := zmultiples x.val
  let f := DirectSum.coeAddMonoidHom H
  change Function.Bijective f
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro t ht
    choose n hn using fun x : X => mem_zmultiples_iff.mp (show (t x).val ∈ zmultiples x.val
      from (t x).property)
    have eq : (∑ x ∈ t.support, n x • x.val) = 0 := by
      simp_rw [hn]
      rw [← ht]
      exact (DirectSum.coeAddMonoidHom_eq_dfinsuppSum H t).symm
    apply DirectSum.ext
    intro x
    by_cases hx : x ∈ t.support
    · exact Subtype.ext ((hn x).symm.trans (h.2.2 t.support n eq x hx))
    · exact DFinsupp.notMem_support_iff.mp hx
  · apply AddMonoidHom.range_eq_top.mp
    apply eq_top_iff.mpr
    rw [← h.2.1]
    apply (closure_le _).mpr
    intro x hx
    exact ⟨_, DirectSum.coeAddMonoidHom_of H ⟨x,hx⟩ ⟨x,mem_zmultiples x⟩⟩

theorem basis_of_internal (H : ι → AddSubgroup A) (hc : ∀ i, IsAddCyclic (H i))
    (h : DirectSum.IsInternal H) : ∃ X : Set A, Basis X := by
  choose g hg using fun i => IsAddCyclic.exists_generator (α := H i)
  let X : Set A := {x | x ≠ 0 ∧ ∃ i, (g i).val = x}
  refine ⟨X, fun h => h.1 rfl, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro x hxTop
    clear hxTop
    obtain ⟨t,rfl⟩ := h.surjective x
    induction t using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨n,rfl⟩ := mem_zmultiples_iff.mp (hg i y)
      have hgen : (g i).val ∈ closure X := by
        by_cases hz : (g i).val = 0
        · rw [hz]; exact zero_mem _
        · exact subset_closure ⟨hz, i,rfl⟩
      exact (closure X).zsmul_mem hgen n
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · let E : (⨁ i, H i) ≃+ A := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom H) h
    let P (i : ι) : A →+ A := (H i).subtype.comp
      ((DFinsupp.evalAddMonoidHom i).comp E.symm.toAddMonoidHom)
    have on (i : ι) : E.symm (g i).val = DirectSum.of (fun j => ↥(H j)) i (g i) :=
      E.symm_apply_eq.mpr (DirectSum.coeAddMonoidHom_of H i (g i)).symm
    intro s n he x hx
    obtain ⟨i,hi⟩ := x.property.2
    have hx' : P i x.val = x.val := by
      rw [← hi]
      change (E.symm (g i).val i).val = _
      rw [on, DirectSum.of_eq_same]
    have e := congrArg (P i) he
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem x hx] at e
    · rwa [map_zsmul, hx'] at e
    · intro y _ hy
      obtain ⟨j,hj⟩ := y.property.2
      have hij : i ≠ j := fun hij =>
        hy (Subtype.ext (hj.symm.trans ((congrArg (fun k => (g k).val) hij.symm).trans hi)))
      rw [map_zsmul, ← hj]
      have hz : P i (g j).val = 0 := by
        change (E.symm (g j).val i).val = 0
        rw [on, DirectSum.of_eq_of_ne _ _ _ hij]
        rfl
      rw [hz,smul_zero]

theorem certificate (A : Type u) [AddCommGroup A] :
    (Internal A ↔ External A) ∧ (Internal A ↔ ∃ X : Set A, Basis X) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨I,H,hc,h⟩
    exact ⟨I, fun i => ↥(H i), fun i => inferInstance, hc,
      ⟨AddEquiv.ofBijective (DirectSum.coeAddMonoidHom H) h⟩⟩
  · rintro ⟨I,B,inst,hc,⟨e⟩⟩
    exact ⟨I, internal_of_external hc e⟩
  · rintro ⟨I,H,hc,h⟩
    exact basis_of_internal H hc h
  · rintro ⟨X,h⟩
    exact ⟨X,fun x => zmultiples x.val,fun x => isAddCyclic_zmultiples _,@internal_of_basis A _ X (fun _ _ => Classical.propDecidable _) h⟩

end Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Criteria
