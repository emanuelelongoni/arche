import Arche.Lessons.CertFour.PermSmall.SubgroupsA5

namespace Arche.Lessons.Astra.ZooA5AndS51.Automorphisms

open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.CertFour.PermSmall.SubgroupsA5
open Equiv Equiv.Perm Subgroup

abbrev A5 := A 5
abbrev S := Perm (Fin 5)
abbrev γ : S →* MulAut A5 := MulAut.conjNormal
abbrev Inn : Subgroup (MulAut A5) := (MulAut.conj : A5 →* MulAut A5).range

lemma transport (φ : MulAut A5) (g : A5) :
    MulAut.conj (φ g) = φ * MulAut.conj g * φ⁻¹ := by
  apply MulEquiv.ext
  intro x
  change φ g * x * (φ g)⁻¹ = φ (g * φ.symm x * g⁻¹)
  rw [map_mul,map_mul,map_inv,φ.apply_symm_apply]

lemma image_P (φ : MulAut A5) (i : Fin 5) : ∃ j, fixing j = (fixing i).map φ.toMonoidHom := by
  obtain ⟨j,h⟩ := twelve (H := (fixing i).map φ.toMonoidHom)
    (by rw [Subgroup.card_map_of_injective φ.injective,card_fixing])
  exact ⟨j,h.symm⟩

noncomputable def act (φ : MulAut A5) (i : Fin 5) := (image_P φ i).choose

lemma act_spec (φ : MulAut A5) (i : Fin 5) : fixing (act φ i) = (fixing i).map φ.toMonoidHom :=
  (image_P φ i).choose_spec

lemma act_mul (φ ψ : MulAut A5) (i : Fin 5) : act (φ * ψ) i = act φ (act ψ i) := by
  apply fixing_injective
  rw [act_spec,act_spec,act_spec,map_map]
  rfl

lemma act_one (i : Fin 5) : act 1 i = i := by
  apply fixing_injective
  rw [act_spec]
  exact Subgroup.map_id _

noncomputable def points : MulAut A5 →* S where
  toFun φ := {
    toFun := act φ
    invFun := act φ⁻¹
    left_inv := fun i => by rw [← act_mul,inv_mul_cancel,act_one]
    right_inv := fun i => by rw [← act_mul,mul_inv_cancel,act_one] }
  map_one' := Equiv.ext act_one
  map_mul' φ ψ := Equiv.ext (act_mul φ ψ)

lemma points_conj (g : S) : points (γ g) = g := by
  apply Equiv.ext
  intro i
  apply fixing_injective
  change fixing (act (γ g) i) = fixing (g i)
  rw [act_spec]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨a,ha,rfl⟩
    change a.val i = i at ha
    change (g * a.val * g⁻¹) (g i) = g i
    simp [ha]
  · rw [Subgroup.card_map_of_injective (f := (γ g).toMonoidHom) (γ g).injective,card_fixing,card_fixing]


/-- Apply the action to the conjugation formula to recover each automorphism. -/
lemma recovery (φ : MulAut A5) : γ (points φ) = φ := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  calc
    (γ (points φ) g).val = points φ * points (MulAut.conj g) * (points φ)⁻¹ := by
      rw [show points (MulAut.conj g) = g.val from points_conj g.val]
      rfl
    _ = points (MulAut.conj (φ g)) := by rw [transport,map_mul,map_mul,map_inv]
    _ = (φ g).val := points_conj (φ g).val

lemma bijective : Function.Bijective γ :=
  ⟨Function.LeftInverse.injective points_conj,fun φ => ⟨points φ,recovery φ⟩⟩

lemma even (g : S) : γ g ∈ Inn ↔ g ∈ A5 := by
  constructor
  · rintro ⟨k,hk⟩
    exact bijective.1 (show γ k.val = γ g from hk) ▸ k.property
  · exact fun hg => ⟨⟨g,hg⟩,rfl⟩

theorem certificate :
    (∀ g : S, ∀ h : A5, (γ g h).val = g * h.val * g⁻¹) ∧
    Function.Bijective γ ∧
    (∀ φ : MulAut A5, ∀ i, (fixing i).map φ.toMonoidHom = fixing (points φ i)) ∧
    (∀ g, points (γ g) = g) ∧ (∀ φ, γ (points φ) = φ) ∧
    (∀ g : S, γ g ∈ Inn ↔ g ∈ A5) ∧ Inn.index = 2 ∧
    (∀ g : S, g.sign = -1 → γ g ∉ Inn) ∧ γ (swap 0 1) ∉ Inn := by
  have inj : Function.Injective (MulAut.conj : A5 →* MulAut A5) :=
    fun a b he => Subtype.ext (bijective.1 (show γ a.val = γ b.val from he))
  have iso : A5 ≃* Inn := MonoidHom.ofInjective inj
  have ci : Nat.card Inn = 60 := (Nat.card_congr iso.symm.toEquiv).trans card_A5
  have ca : Nat.card (MulAut A5) = 120 := by
    rw [← Nat.card_congr (Equiv.ofBijective γ bijective),Nat.card_perm,Nat.card_fin]
    decide
  have odd (g : S) (hg : g.sign = -1) : γ g ∉ Inn := by
    intro e
    have := (mem_alternatingGroup.mp ((even g).mp e)).symm.trans hg
    exact absurd this (by decide)
  refine ⟨fun _ _ => rfl,bijective,fun φ i => (act_spec φ i).symm,points_conj,
    recovery,even,?_,odd,odd _ (by decide)⟩
  have h := Inn.index_mul_card
  rw [ci,ca] at h
  omega

end Arche.Lessons.Astra.ZooA5AndS51.Automorphisms
