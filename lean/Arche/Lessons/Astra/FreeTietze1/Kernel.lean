import Mathlib

namespace Arche.Lessons.Astra.FreeTietze1.Kernel
open Subgroup PresentedGroup
noncomputable section

variable {X : Type*} (R : Set (FreeGroup X)) (w : FreeGroup X)
def old : FreeGroup X →* FreeGroup (Option X) := FreeGroup.map some
def rel := (FreeGroup.of (none : Option X))⁻¹ * old w
def enlarged := insert (rel w) (old '' R)
def ψ : FreeGroup (Option X) →* FreeGroup X := FreeGroup.lift (fun o => o.elim w FreeGroup.of)
def f := (mk R).comp (ψ w)

@[simp] lemma old_of (x : X) : old (FreeGroup.of x) = FreeGroup.of (some x) := by simp [old]
@[simp] lemma new : ψ w (FreeGroup.of none) = w := by simp [ψ]
@[simp] lemma keep (x : X) : ψ w (FreeGroup.of (some x)) = FreeGroup.of x := by simp [ψ]

@[simp] lemma retract (u : FreeGroup X) : ψ w (old u) = u := by
  have h : (ψ w).comp old = MonoidHom.id (FreeGroup X) := by ext x; simp
  exact DFunLike.congr_fun h u

lemma onto : Function.Surjective (f R w) :=
  (mk_surjective R).comp (show Function.Surjective (ψ w) from fun x => ⟨old x,retract w x⟩)

lemma difference (u : FreeGroup (Option X)) : u⁻¹ * old (ψ w u) ∈ normalClosure {rel w} := by
  let q := mk {rel w}
  have eq : q = q.comp (old.comp (ψ w)) := by
    apply FreeGroup.ext_hom
    rintro (_|x)
    · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,new]
      exact mk_eq_mk_of_inv_mul_mem (Set.mem_singleton _)
    · simp
  rw [← mk_eq_one_iff,map_mul,map_inv,inv_mul_eq_one]
  exact DFunLike.congr_fun eq u

lemma kernel : (f R w).ker = normalClosure (enlarged R w) := by
  apply le_antisymm
  · have le : normalClosure R ≤ (normalClosure (enlarged R w)).comap old :=
      normalClosure_le_normal fun r hr => subset_normalClosure
        (Set.mem_insert_of_mem _ (Set.mem_image_of_mem old hr))
    intro u hu
    have p : old (ψ w u) ∈ normalClosure (enlarged R w) := le (mk_eq_one_iff.mp hu)
    have d := normalClosure_mono (show {rel w} ⊆ enlarged R w from
      Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) (difference w u)
    simpa using (normalClosure (enlarged R w)).mul_mem p
      ((normalClosure (enlarged R w)).inv_mem d)
  · apply normalClosure_le_normal
    rintro _ (rfl|⟨r,hr,rfl⟩)
    · simp [MonoidHom.mem_ker,f,rel]
    · simpa [MonoidHom.mem_ker,f] using one_of_mem hr

theorem certificate :
    Function.Injective (old (X := X)) ∧ Function.Surjective (ψ w) ∧
    (∀ x, ψ w (FreeGroup.of (some x)) = FreeGroup.of x) ∧ ψ w (FreeGroup.of none) = w ∧
    (f R w).ker = normalClosure (enlarged R w) ∧
    (∀ u, u ∈ normalClosure (enlarged R w) ↔ ψ w u ∈ normalClosure R) ∧
    ∃ τ : PresentedGroup R ≃* PresentedGroup (enlarged R w),
      (∀ x, τ (of x) = of (some x)) ∧ τ.symm (of none) = mk R w ∧
      (∀ u, τ.symm (mk (enlarged R w) u) = mk R (ψ w u)) ∧
      ∀ e : PresentedGroup R ≃* PresentedGroup (enlarged R w),
        (∀ x, e (of x) = of (some x)) → e = τ := by
  refine ⟨(show Function.LeftInverse (ψ w) old from retract w).injective,
    fun x => ⟨old x,retract w x⟩,keep w,new w,kernel R w,?_,?_⟩
  · intro u
    rw [←kernel,←mk_eq_one_iff]
    rfl
  let e : PresentedGroup (enlarged R w) ≃* PresentedGroup R :=
    (QuotientGroup.quotientMulEquivOfEq (kernel R w).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (f R w) (onto R w))
  have ev (u) : e (mk (enlarged R w) u) = mk R (ψ w u) := by
    change (QuotientGroup.quotientKerEquivOfSurjective (f R w) (onto R w))
      ((QuotientGroup.quotientMulEquivOfEq (kernel R w).symm) (QuotientGroup.mk u)) = _
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hx (x : X) : e.symm (of x) = of (some x) := by
    rw [e.symm_apply_eq,of,of,ev,keep]
  refine ⟨e.symm,hx,?_,ev,?_⟩
  · rw [MulEquiv.symm_symm,of,ev,new]
  · intro a h
    have eq : a.toMonoidHom = e.symm.toMonoidHom :=
      PresentedGroup.ext fun x => (h x).trans (hx x).symm
    exact MulEquiv.ext fun x => DFunLike.congr_fun eq x

end
end Arche.Lessons.Astra.FreeTietze1.Kernel
