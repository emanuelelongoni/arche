import Arche.Drills.Claims.AlternatingFour

namespace Arche.Lessons.Astra.ZooAlternatingGroupA41.Autos

open Arche.Drills.Claims.AlternatingFour
open Equiv Equiv.Perm Subgroup
abbrev S := Perm (Fin 4)
abbrev γ : S →* MulAut A4 := MulAut.conjNormal
abbrev Inn : Subgroup (MulAut A4) := (MulAut.conj : A4 →* MulAut A4).range

lemma transport (φ : MulAut A4) (g : A4) :
    MulAut.conj (φ g) = φ * MulAut.conj g * φ⁻¹ := by
  apply MulEquiv.ext
  intro x
  change φ g * x * (φ g)⁻¹ = φ (g * φ.symm x * g⁻¹)
  rw [map_mul,map_mul,map_inv,φ.apply_symm_apply]

local instance : Inn.Normal where
  conj_mem := by
    rintro _ ⟨g,rfl⟩ φ
    exact ⟨φ g,transport φ g⟩

def cls (x : A4) := {y : A4 | IsConj x y}

lemma image_cls (φ : MulAut A4) (x : A4) : φ '' cls x = cls (φ x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨g,rfl⟩ := isConj_iff.mp hz
    exact isConj_iff.mpr ⟨φ g,by rw [map_mul,map_mul,map_inv]⟩
  · intro h
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    obtain ⟨g,rfl⟩ := φ.surjective g
    exact ⟨_,isConj_iff.mpr ⟨g,rfl⟩,by rw [map_mul,map_mul,map_inv]⟩

lemma swap_c : γ (swap 0 1) c = c⁻¹ := by
  apply Subtype.ext
  change swap 0 1 * c.val * (swap 0 1)⁻¹ = c.val⁻¹
  decide +kernel

lemma odd (g : S) (hg : g ∉ A4) :
    γ g '' cls c = cls c⁻¹ ∧ γ g '' cls c⁻¹ = cls c := by
  let t : S := swap 0 1
  have ht : t⁻¹ * g ∈ A4 := by
    have e : ∀ a : S, a ∉ A4 → t⁻¹ * a ∈ A4 := by
      simp only [mem_alternatingGroup]
      unfold t
      decide +kernel
    exact e g hg
  let k : A4 := ⟨_,ht⟩
  have e : γ g = γ t * MulAut.conj k := by
    rw [← MulAut.conjNormal_val]
    change γ g = γ t * γ (t⁻¹ * g)
    rw [← map_mul,mul_inv_cancel_left]
  have same (a : A4) : MulAut.conj k '' cls a = cls a := by
    rw [image_cls]
    have ce : IsConj a (MulAut.conj k a) := isConj_iff.mpr ⟨k,rfl⟩
    exact Set.ext fun x => ⟨fun h => ce.trans h,fun h => ce.symm.trans h⟩
  have eq (a : A4) : γ g '' cls a = cls (γ t a) := by
    rw [e]
    change ((γ t) ∘ (MulAut.conj k)) '' cls a = _
    rw [Set.image_comp,same,image_cls]
  rw [eq,eq,map_inv,show γ t c = c⁻¹ from swap_c,inv_inv]
  exact ⟨rfl,rfl⟩

def Claim : Prop :=
  Function.Bijective γ ∧ Nat.card (MulAut A4) = 24 ∧
  (∀ g : S, γ g ∈ Inn ↔ g ∈ A4) ∧ Nonempty (A4 ≃* Inn) ∧
  Nat.card Inn = 12 ∧ Inn.index = 2 ∧
  Nonempty ((MulAut A4 ⧸ Inn) ≃* Multiplicative (ZMod 2)) ∧
  cls c ≠ cls c⁻¹ ∧ (∀ g : S, g ∉ A4 →
    γ g '' cls c = cls c⁻¹ ∧ γ g '' cls c⁻¹ = cls c) ∧
  γ (swap 0 1) c = c⁻¹

lemma finish (h : Function.Bijective γ) : Claim := by
  have card : Nat.card (MulAut A4) = 24 := by
    rw [← Nat.card_congr (Equiv.ofBijective γ h),Nat.card_perm,Nat.card_fin]
    decide
  have inj : Function.Injective (MulAut.conj : A4 →* MulAut A4) :=
    fun a b he => Subtype.ext (h.1 (show γ a.val = γ b.val from he))
  let e : A4 ≃* Inn := MonoidHom.ofInjective inj
  have ci : Nat.card Inn = 12 := (Nat.card_congr e.symm.toEquiv).trans card_a4
  have idx : Inn.index = 2 := by
    have := Inn.index_mul_card
    rw [ci,card] at this
    omega
  refine ⟨h,card,?_,⟨e⟩,ci,idx,⟨mulEquivOfPrimeCardEq (p := 2) idx (Nat.card_zmod 2)⟩,
    ?_,odd,swap_c⟩
  · intro g
    constructor
    · rintro ⟨k,hk⟩
      exact h.1 (show γ k.val = γ g from hk) ▸ k.property
    · exact fun hg => ⟨⟨g,hg⟩,rfl⟩
  · intro eq
    have hx : c⁻¹ ∈ cls c := eq.symm ▸ (show c⁻¹ ∈ cls c⁻¹ from IsConj.refl _)
    have ne : ¬ ∃ g : A4, g * c * g⁻¹ = c⁻¹ := by decide +kernel
    exact ne (isConj_iff.mp hx)

end Arche.Lessons.Astra.ZooAlternatingGroupA41.Autos
