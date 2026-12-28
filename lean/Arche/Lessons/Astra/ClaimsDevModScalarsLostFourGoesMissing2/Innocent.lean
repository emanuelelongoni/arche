import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing2.Innocent
noncomputable section

variable {B : Type*} [AddCommGroup B]

def doubles (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) 2).range

lemma mem {x : B} : x ∈ doubles B ↔ ∃ y : B, y + y = x := by
  simp [doubles, two_smul]

def induced (A : AddSubgroup B) : (A ⧸ doubles A) →+ B ⧸ doubles B :=
  QuotientAddGroup.map (doubles A) (doubles B) A.subtype (by
    intro x hx
    obtain ⟨y,rfl⟩ := mem.mp hx
    exact mem.mpr ⟨(y : B),rfl⟩)

lemma criterion (A : AddSubgroup B) : Function.Injective (induced A) ↔
    ∀ x ∈ A, (∃ y : B, y+y=x) → ∃ y ∈ A, y+y=x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx he
    let a : A := ⟨x,hx⟩
    have hz : induced A (QuotientAddGroup.mk a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (mem.mpr he)
    obtain ⟨y,hy⟩ := mem.mp ((QuotientAddGroup.eq_zero_iff _).mp (h _ hz))
    exact ⟨y, y.property, congrArg Subtype.val hy⟩
  · intro h q
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      intro he
      change (QuotientAddGroup.mk (a : B) : B ⧸ doubles B) = 0 at he
      obtain ⟨y,hy,hya⟩ := h a a.property (mem.mp ((QuotientAddGroup.eq_zero_iff _).mp he))
      exact (QuotientAddGroup.eq_zero_iff _).mpr (mem.mpr ⟨⟨y,hy⟩,Subtype.ext hya⟩)

def axis : AddSubgroup (ℤ × ZMod 2) where
  carrier := {p | p.2 = 0}
  zero_mem' := rfl
  add_mem' := by rintro a b (ha : a.2 = 0) (hb : b.2 = 0); change a.2+b.2 = 0; rw [ha,hb,zero_add]
  neg_mem' := by rintro a (ha : a.2 = 0); exact neg_eq_zero.mpr ha

theorem certificate :
    (¬ Function.Injective (induced (AddSubgroup.zmultiples (2 : ℤ)))) ∧
    Function.Injective (induced axis) ∧
    Function.Injective (induced (AddSubgroup.zmultiples (3 : ℤ))) ∧
    Function.Injective (induced (⊤ : AddSubgroup (ZMod 4))) := by
  simp only [criterion]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨y,hy,hye⟩ := h 2 (AddSubgroup.mem_zmultiples _) ⟨1, by norm_num⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [zsmul_eq_mul] at hk
    omega
  · rintro x (hx : x.2 = 0) ⟨y,hy⟩
    exact ⟨(y.1,0), rfl, Prod.ext (by simpa using congrArg Prod.fst hy) (by simp [hx])⟩
  · rintro x hx ⟨y,hy⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [zsmul_eq_mul] at hk
    refine ⟨y,AddSubgroup.mem_zmultiples_iff.mpr ⟨y-k, ?_⟩,hy⟩
    rw [zsmul_eq_mul]
    norm_cast at hk ⊢
    linarith
  · rintro _ _ ⟨y,hy⟩
    exact ⟨y, trivial, hy⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing2.Innocent
