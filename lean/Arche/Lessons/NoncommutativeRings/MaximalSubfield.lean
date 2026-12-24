import Mathlib
import Arche.Lessons.NoncommutativeRings.CentralTensor
namespace Arche.Lessons.NoncommutativeRings.MaximalSubfield

open TensorProduct
noncomputable section

open Module
variable {K D L : Type*} [Field K] [DivisionRing D] [Field L] [Algebra K D]
  [Algebra K L] [FiniteDimensional K D] (f : L →ₐ[K] D)

def MaxField : Prop := ∀ S : Subalgebra K D, IsField S → f.range ≤ S → S ≤ f.range

include f in
lemma maximal (hm : MaxField f) (d : D) (hd : ∀ l, f l * d = d * f l) :
    ∃ l, f l = d := by
  let S := Algebra.adjoin K (insert d (f.range : Set D))
  have hc : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    rintro a (rfl|⟨x,rfl⟩) b (rfl|⟨y,rfl⟩) _
    · exact Commute.refl _
    · exact (hd y).symm
    · exact hd x
    · exact (Commute.all x y).map f
  let _ : CommRing S := { S.toRing with mul_comm := fun a b => mul_comm' a b }
  have hf : IsField S := isField_of_isIntegral_of_isField' (Semifield.toIsField K)
  exact hm S hf (fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
    (Algebra.subset_adjoin (Set.mem_insert _ _))

local notation "C" => D ⊗[K] L
def act : C →ₐ[K] Module.End K D :=
  (AlgHom.mulLeftRight K D).comp (Algebra.TensorProduct.map (AlgHom.id K D)
    (f.toOpposite fun x y => (Commute.all x y).map f))

omit [FiniteDimensional K D] in
lemma pure (a : D) (l : L) (x : D) : act f (a ⊗ₜ[K] l) x = a*x*f l := by
  simp only [act,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply]
  rfl

variable [Algebra.IsCentral K D]
set_option maxHeartbeats 800000 in
/-- ring.noncomm.maximal-subfield.proof -/
theorem squareDim (hm : MaxField f) : finrank K D = finrank K L ^ 2 := by
  classical
  have := FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  let _ : Module C D := Module.compHom D (act f).toRingHom
  have pure' (a : D) (l : L) (x : D) : (a ⊗ₜ[K] l) • x = a*x*f l := pure f a l x
  have : IsSimpleModule C D := by
    apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
    refine ⟨inferInstance,fun x hx y => ⟨(y*x⁻¹) ⊗ₜ[K] (1:L),?_⟩⟩
    change ((y*x⁻¹) ⊗ₜ[K] (1:L)) • x = y
    rw [pure',map_one,mul_one,mul_assoc,inv_mul_cancel₀ hx,mul_one]
  have ends (g : Module.End C D) : ∃ l, ∀ x, g x = x*f l := by
    have hg (a : D) : g a = a*g 1 := by
      simpa only [pure',map_one,mul_one] using g.map_smul (a ⊗ₜ[K] (1:L)) (1:D)
    have hc (l : L) : f l * g 1 = g 1 * f l := by
      rw [← hg]
      simpa only [pure',one_mul] using g.map_smul ((1:D) ⊗ₜ[K] l) (1:D)
    obtain ⟨l,hl⟩ := maximal f hm _ hc
    exact ⟨l,by rw [hl]; exact hg⟩
  let r : L →ₐ[K] Module.End K D := (act f).comp Algebra.TensorProduct.includeRight
  let _ : Module L D := Module.compHom D r.toRingHom
  have sm (l : L) (x : D) : l • x = x*f l := by
    change act f ((1:D) ⊗ₜ[K] l) x = _
    rw [pure,one_mul]
  have : IsScalarTower K L D := IsScalarTower.of_algebraMap_smul fun k x => by
    rw [sm,f.commutes,← Algebra.commutes,← Algebra.smul_def]
  have := Module.Finite.of_restrictScalars_finite K L D
  have comm (c : C) (l : L) (x : D) : c • (l • x) = l • (c • x) := by
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      rw [sm,pure',sm,pure',← mul_assoc,mul_assoc (a*x),mul_assoc (a*x),
        ((Commute.all l b).map f).eq]
    | add a b ha hb => rw [add_smul,ha,hb,add_smul,smul_add]
  have : IsScalarTower K C D := IsScalarTower.of_algebraMap_smul fun k x => by
    change act f (algebraMap K C k) x = _
    rw [AlgHom.commutes]; rfl
  have : SMulCommClass C L D := ⟨comm⟩
  let F : C →ₐ[K] Module.End L D := Algebra.lsmul K L D
  have sur : Function.Surjective F := by
    intro g
    let G : Module.End (Module.End C D) D := {
      toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro h x
        obtain ⟨l,hl⟩ := ends h
        change g (h x) = h (g x)
        rw [hl,hl,← sm,← sm,map_smul] }
    let b := Module.finBasis K D
    obtain ⟨c,hc⟩ := jacobson_density G (Finset.univ.image b)
    refine ⟨c,LinearMap.restrictScalars_injective K (b.ext fun i => ?_)⟩
    exact (hc (b i) (Finset.mem_image_of_mem b (Finset.mem_univ _))).symm
  have : IsSimpleRing C := CentralTensor.simple
  have hd := (LinearEquiv.ofBijective F.toLinearMap ⟨F.toRingHom.injective,sur⟩).finrank_eq
  rw [finrank_tensorProduct,← finrank_mul_finrank K L (Module.End L D)] at hd
  change finrank K D * finrank K L = finrank K L * finrank L (D →ₗ[L] D) at hd
  rw [finrank_linearMap,mul_comm (finrank K L)] at hd
  have h := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := L)) hd
  have he := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := L) (M := D))
    ((finrank_mul_finrank K L D).trans h)
  rw [h,← he,sq]
end
end Arche.Lessons.NoncommutativeRings.MaximalSubfield
