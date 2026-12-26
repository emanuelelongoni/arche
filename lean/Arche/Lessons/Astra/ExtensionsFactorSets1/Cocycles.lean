import Arche.Lessons.LowDegree.BaerSum
namespace Arche.Lessons.Astra.ExtensionsFactorSets1.Cocycles
open Arche.Lessons.LowDegree.BaerSum
noncomputable section

variable (Q A : Type*) [Group Q] [AddCommGroup A]

def C1 : AddSubgroup (Q → A) where
  carrier := {c | c 1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro c b hc hb
    change c 1 + b 1 = 0
    rw [show c 1 = 0 from hc,show b 1 = 0 from hb,add_zero]
  neg_mem' := by
    intro c hc
    change -c 1 = 0
    rw [show c 1 = 0 from hc,neg_zero]

variable [DistribMulAction Q A]

def allZ : AddSubgroup (Q → Q → A) where
  carrier := {f | ∀ x y z, x • f y z + f x (y*z) = f x y + f (x*y) z}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x y z
    simp only [Pi.add_apply,smul_add]
    rw [add_add_add_comm,hf x y z,hg x y z,add_add_add_comm]
  neg_mem' := by
    intro f hf x y z
    simp only [Pi.neg_apply,smul_neg]
    rw [←neg_add,hf x y z,neg_add]

def allD : (Q → A) →+ allZ Q A where
  toFun c := ⟨fun x y => c x + x • c y - c (x*y), by
    intro x y z
    simp only [smul_sub,smul_add,mul_smul,mul_assoc]
    abel⟩
  map_zero' := by apply Subtype.ext; funext x y; simp
  map_add' c b := by
    apply Subtype.ext
    funext x y
    simp only [AddSubgroup.coe_add,Pi.add_apply,smul_add]
    abel

def d : C1 Q A →+ Z2 Q A where
  toFun c := ⟨(allD Q A c.val).val,by
    have hc : c.val 1 = 0 := c.property
    exact ⟨fun x => by simp [allD,hc],(allD Q A c.val).property⟩⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' c b := by apply Subtype.ext; simp

lemma d_range : (d Q A).range = B2 Q A := by
  ext f
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.val,c.property,fun _ _ => rfl⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨⟨c,hc⟩,Subtype.ext (funext fun x => funext fun y => (h x y).symm)⟩

abbrev allH := allZ Q A ⧸ (allD Q A).range

def incl : Z2 Q A →+ allZ Q A :=
  AddSubgroup.inclusion (fun _ hf => hf.2)

lemma boundaries (f : Z2 Q A) : incl Q A f ∈ (allD Q A).range ↔ f ∈ B2 Q A := by
  constructor
  · rintro ⟨c,hc⟩
    have e (x y : Q) : f.val x y = c x + x • c y - c (x*y) :=
      congrArg (fun u : allZ Q A => u.val x y) hc.symm
    have h := (f.property.1 1).1
    rw [e] at h
    exact ⟨c,by simpa using h,e⟩
  · rintro ⟨c,_,hc⟩
    exact ⟨c,Subtype.ext (funext fun x => funext fun y => (hc x y).symm)⟩

def induced : H2 Q A →+ allH Q A :=
  QuotientAddGroup.map (B2 Q A) (allD Q A).range (incl Q A)
    (fun f hf => (boundaries Q A f).mpr hf)

lemma induced_mk (f : Z2 Q A) : induced Q A (QuotientAddGroup.mk f) =
    QuotientAddGroup.mk (incl Q A f) := rfl

lemma trivial_kernel : Function.Injective (induced Q A) := by
  rw [injective_iff_map_eq_zero]
  intro a
  refine QuotientAddGroup.induction_on a ?_
  intro f
  rw [induced_mk,QuotientAddGroup.eq_zero_iff,
    QuotientAddGroup.eq_zero_iff,boundaries]
  exact id

/-- Subtract the coboundary of the constant cochain with value f(1,1). -/
lemma normalize (f : allZ Q A) :
    ∃ g : Z2 Q A, incl Q A g = f - allD Q A (fun _ => f.val 1 1) := by
  have left (y : Q) : f.val 1 y = f.val 1 1 := by
    have h := f.property 1 1 y
    simp only [one_smul,one_mul] at h
    exact add_right_cancel h
  have right (x : Q) : f.val x 1 = x • f.val 1 1 := by
    have h := f.property x 1 1
    simp only [mul_one] at h
    exact (add_right_cancel h).symm
  let g := f - allD Q A (fun _ => f.val 1 1)
  have hg (x y : Q) : g.val x y = f.val x y - x • f.val 1 1 := by
    change f.val x y - (f.val 1 1 + x • f.val 1 1 - f.val 1 1) = _
    abel
  refine ⟨⟨g.val,⟨fun x => ?_,g.property⟩⟩,rfl⟩
  rw [hg,hg,left x,right x,one_smul,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

lemma onto : Function.Surjective (induced Q A) := by
  intro a
  refine QuotientAddGroup.induction_on a ?_
  intro f
  obtain ⟨g,hg⟩ := normalize Q A f
  refine ⟨QuotientAddGroup.mk g,?_⟩
  rw [induced_mk,hg,QuotientAddGroup.eq]
  exact ⟨fun _ => f.val 1 1,by abel⟩

/-- Both maps are additive by construction. The induced equivalence sends
each normalised representative to the very same unnormalised function. -/
theorem certificate :
    (∀ c : C1 Q A, ∀ x y, (d Q A c).val x y = c.val x + x • c.val y - c.val (x*y)) ∧
    (d Q A).range = B2 Q A ∧
    (∀ c : Q → A, ∀ x y, (allD Q A c).val x y = c x + x • c y - c (x*y)) ∧
    ∃ E : H2 Q A ≃+ allH Q A, ∀ f : Z2 Q A,
      E (QuotientAddGroup.mk f) = QuotientAddGroup.mk (incl Q A f) :=
  ⟨fun _ _ _ => rfl,d_range Q A,fun _ _ _ => rfl,
    AddEquiv.ofBijective (induced Q A) ⟨trivial_kernel Q A,onto Q A⟩,fun _ => rfl⟩

end
end Arche.Lessons.Astra.ExtensionsFactorSets1.Cocycles
