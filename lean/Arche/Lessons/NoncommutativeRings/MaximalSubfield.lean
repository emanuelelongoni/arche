import Mathlib
namespace Arche.Lessons.NoncommutativeRings.MaximalSubfield
namespace TensorLemma
open TensorProduct
noncomputable section
variable {K A B ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
  [DecidableEq ι] (e : Module.Basis ι K B)
local notation "T" => A ⊗[K] B
local notation "E" => (equivFinsuppOfBasisRight (M := A) e)

lemma left (a : A) (z : T) (i : ι) :
    E ((a ⊗ₜ[K] (1:B))*z) i = a * E z i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [mul_add,hx,hy]

lemma right (a : A) (z : T) (i : ι) :
    E (z*(a ⊗ₜ[K] (1:B))) i = E z i * a := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [add_mul,hx,hy]

variable [Algebra.IsCentral K A]
include e in
lemma collapse (z : T) (h : ∀ a : A, (a ⊗ₜ[K] (1:B))*z = z*(a ⊗ₜ[K] (1:B))) :
    ∃ b : B, z = (1:A) ⊗ₜ[K] b := by
  have hc : ∀ i, ∃ k : K, algebraMap K A k = E z i := by
    intro i
    apply Algebra.mem_bot.mp
    apply Algebra.IsCentral.out (K := K)
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← left, h, right]
  choose k hk using hc
  refine ⟨∑ i ∈ (E z).support, k i • e i, ?_⟩
  conv_lhs => rw [← (E).symm_apply_apply z, equivFinsuppOfBasisRight_symm_apply]
  rw [tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hk, ← smul_tmul, Algebra.smul_def, mul_one]

variable [IsSimpleRing A] [IsSimpleRing B]
-- The possible leading coefficients form the ideal closed under all sandwiches.
omit [Algebra.IsCentral K A] [IsSimpleRing B] in
lemma normalize (I : TwoSidedIdeal T) (z : T) (hz : z ∈ I) (i : ι) (hi : E z i ≠ 0) :
    ∃ u ∈ I, E u i = 1 ∧ ∀ j, E z j = 0 → E u j = 0 := by
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {a | ∃ u ∈ I, E u i = a ∧ ∀ j, E z j = 0 → E u j = 0}
    ⟨0,I.zero_mem,by simp,by simp⟩
    (by
      rintro _ _ ⟨u,hu,rfl,h⟩ ⟨v,hv,rfl,g⟩
      exact ⟨u+v,I.add_mem hu hv,by simp,fun j hj => by simp [h j hj,g j hj]⟩)
    (by
      rintro _ ⟨u,hu,rfl,h⟩
      exact ⟨-u,I.neg_mem hu,by simp,fun j hj => by simp [h j hj]⟩)
    (by
      rintro a _ ⟨u,hu,rfl,h⟩
      exact ⟨_,I.mul_mem_left (a ⊗ₜ[K] (1:B)) u hu,left e a u i,
        fun j hj => by rw [left,h j hj,mul_zero]⟩)
    (by
      rintro _ a ⟨u,hu,rfl,h⟩
      exact ⟨_,I.mul_mem_right u (a ⊗ₜ[K] (1:B)) hu,right e a u i,
        fun j hj => by rw [right,h j hj,zero_mul]⟩)
  have hj : E z i ∈ J := by
    unfold J
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨z,hz,rfl,fun _ h => h⟩
  have one := IsSimpleRing.one_mem_of_ne_zero_mem J hi hj
  simpa only [J,TwoSidedIdeal.mem_mk',Set.mem_ofPred_eq] using one

include e in
omit [IsSimpleRing B] in
lemma shortest (I : TwoSidedIdeal T) (hI : I ≠ ⊥) :
    ∃ b : B, b ≠ 0 ∧ (1:A) ⊗ₜ[K] b ∈ I := by
  classical
  obtain ⟨x,hx,h0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have ex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ (E z).support.card = n :=
    ⟨_,x,hx,fun h => h0 (h.symm ▸ TwoSidedIdeal.zero_mem _),rfl⟩
  obtain ⟨z,hz,hn,hm⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ((E).injective.ne hn |>.trans_eq (map_zero (E)))
  obtain ⟨u,hu,h1,hs⟩ := normalize e I z hz i (Finsupp.mem_support_iff.mp hi)
  have comm : ∀ a : A, (a ⊗ₜ[K] (1:B))*u = u*(a ⊗ₜ[K] (1:B)) := by
    intro a
    let t := a ⊗ₜ[K] (1:B)
    let v := t*u-u*t
    have hv : v ∈ I := I.sub_mem (I.mul_mem_left t u hu) (I.mul_mem_right u t hu)
    have sub : (E v).support ⊂ (E z).support := by
      constructor
      · intro j hj
        contrapose hj
        simp only [Finsupp.mem_support_iff, ne_eq, not_not] at *
        simp [v,t,left,right,hs j hj]
      · intro hh
        have := hh hi
        simp [v,t,left,right,h1] at this
    apply sub_eq_zero.mp
    by_contra h
    exact (Nat.find_min' ex ⟨v,hv,h,rfl⟩).not_gt
      (hm ▸ Finset.card_lt_card sub)
  obtain ⟨b,hb⟩ := collapse e u comm
  refine ⟨b,?_,hb ▸ hu⟩
  rintro rfl
  simp [hb] at h1

-- Standalone proof of the cited tensor simplicity lemma.
theorem simple : IsSimpleRing T := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  obtain ⟨b,hb,hm⟩ := shortest (Module.Free.chooseBasis K B) I hI
  let f : B →ₐ[K] T := Algebra.TensorProduct.includeRight
  have h : (1:B) ∈ I.comap f.toRingHom :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hb (by rw [TwoSidedIdeal.mem_comap]; exact hm)
  rw [TwoSidedIdeal.mem_comap] at h
  change f 1 ∈ I at h
  rw [map_one] at h
  exact Or.inr (I.eq_top h)

end
end TensorLemma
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
  have : IsSimpleRing C := TensorLemma.simple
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
