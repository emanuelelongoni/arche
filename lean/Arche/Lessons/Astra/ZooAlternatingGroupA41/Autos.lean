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
  (∀ a : A4, a.val.IsThreeCycle ↔ a ∈ cls c ∨ a ∈ cls c⁻¹) ∧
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
    ?_,?_,odd,swap_c⟩
  · intro g
    constructor
    · rintro ⟨k,hk⟩
      exact h.1 (show γ k.val = γ g from hk) ▸ k.property
    · exact fun hg => ⟨⟨g,hg⟩,rfl⟩
  · change ∀ a : A4, a.val.IsThreeCycle ↔ IsConj c a ∨ IsConj c⁻¹ a
    simp only [three_cycle_iff,isConj_iff]
    decide +kernel
  · intro eq
    have hx : c⁻¹ ∈ cls c := eq.symm ▸ (show c⁻¹ ∈ cls c⁻¹ from IsConj.refl _)
    have ne : ¬ ∃ g : A4, g * c * g⁻¹ = c⁻¹ := by decide +kernel
    exact ne (isConj_iff.mp hx)

/-- The centralizers of (123) and (124) each consist of the three powers,
and those lists only share the identity. -/
lemma injective : Function.Injective γ := by
  let t : A4 := ⟨[0,1,3].formPerm,mem_alternatingGroup.mpr (by decide +kernel)⟩
  have centers : ∀ g : S,
      (g * c.val * g⁻¹ = c.val → g = 1 ∨ g = c.val ∨ g = c.val⁻¹) ∧
      (g * t.val * g⁻¹ = t.val → g = 1 ∨ g = t.val ∨ g = t.val⁻¹) := by
    unfold t
    decide +kernel
  rw [injective_iff_map_eq_one]
  intro g h
  have fix (x : A4) : g * x.val * g⁻¹ = x.val :=
    congrArg Subtype.val (show γ g x = x by rw [h]; rfl)
  have hc := (centers g).1 (fix c)
  have ht := (centers g).2 (fix t)
  rcases hc with rfl|rfl|rfl <;> rcases ht with e|e|e <;> first | rfl | exact e | exact absurd e (by unfold t; decide +kernel)

lemma upper : Nat.card (MulAut A4) ≤ 24 := by
  let f (φ : MulAut A4) : {x : A4 // orderOf x = 3} × {y : A4 // orderOf y = 2} :=
    (⟨φ c,(φ.orderOf_eq c).trans order_c⟩,⟨φ d,(φ.orderOf_eq d).trans order_d⟩)
  have inj : Function.Injective f := by
    intro φ ψ e
    have eq : φ.toMonoidHom = ψ.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense build.2.2
      rintro _ (rfl|rfl)
      · exact congrArg (fun z => z.1.val) e
      · exact congrArg (fun z => z.2.val) e
    exact MulEquiv.ext (fun x => DFunLike.congr_fun eq x)
  have eight : Nat.card {x : A4 // orderOf x = 3} = 8 := by
    have iff3 (x : A4) : orderOf x = 3 ↔ x.val.IsThreeCycle := by
      rw [← Subgroup.orderOf_coe]
      refine ⟨fun h => (three_cycle_iff _).mpr ⟨?_,?_⟩,fun h => h.orderOf⟩
      · rw [← h,pow_orderOf_eq_one]
      · intro e; rw [e,orderOf_one] at h; contradiction
    simp_rw [iff3]
    exact three_cycles.1
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,eight,meeting_v.1] at h
  exact h

theorem by_generators : Claim := by
  apply finish
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨injective,le_antisymm (Nat.card_le_card_of_injective γ injective) ?_⟩
  rw [Nat.card_perm,Nat.card_fin]
  exact upper

def P (i : Fin 4) := MulAction.stabilizer A4 i

lemma card_P (i : Fin 4) : Nat.card (P i) = 3 := by
  change Nat.card {g : A4 // g.val i = i} = 3
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  revert i
  decide +kernel

lemma distinguish : Function.Injective P := by
  have move : ∀ i j : Fin 4, i ≠ j → ∃ g : A4, g.val i = i ∧ g.val j ≠ j := by
    decide +kernel
  intro i j e
  by_contra ne
  obtain ⟨g,hi,hj⟩ := move i j ne
  exact hj (show g ∈ P j from e ▸ (show g ∈ P i from hi))

lemma point (H : Subgroup A4) (hH : Nat.card H = 3) : ∃ i, P i = H := by
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH])
  have ord : orderOf g.val = 3 := (Subgroup.orderOf_coe _).trans hg
  have one : g.val ^ 3 = 1 := by rw [← ord,pow_orderOf_eq_one]
  have ne : g.val ≠ 1 := by intro e; rw [e,orderOf_one] at ord; contradiction
  have fixes : ∀ a : A4, a^3 = 1 → a ≠ 1 → ∃ i, a.val i = i := by decide +kernel
  obtain ⟨i,hi⟩ := fixes _ one ne
  have eq : zpowers g.val = H := Subgroup.eq_of_le_of_card_ge
    (zpowers_le.mpr g.property) (by rw [hH,Nat.card_zpowers,ord])
  exact ⟨i,(Subgroup.eq_of_le_of_card_ge (show zpowers g.val ≤ P i from zpowers_le.mpr hi)
    (by rw [Nat.card_zpowers,ord,card_P])).symm.trans eq⟩

lemma image_P (φ : MulAut A4) (i : Fin 4) : ∃ j, P j = (P i).map φ.toMonoidHom :=
  point _ (by rw [Subgroup.card_map_of_injective φ.injective,card_P])

noncomputable def act (φ : MulAut A4) (i : Fin 4) := (image_P φ i).choose

lemma act_spec (φ : MulAut A4) (i : Fin 4) : P (act φ i) = (P i).map φ.toMonoidHom :=
  (image_P φ i).choose_spec

lemma act_mul (φ ψ : MulAut A4) (i : Fin 4) : act (φ * ψ) i = act φ (act ψ i) := by
  apply distinguish
  rw [act_spec,act_spec,act_spec,map_map]
  rfl

lemma act_one (i : Fin 4) : act 1 i = i := by
  apply distinguish
  rw [act_spec]
  exact Subgroup.map_id _

noncomputable def points : MulAut A4 →* S where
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
  apply distinguish
  change P (act (γ g) i) = P (g i)
  rw [act_spec]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨a,ha,rfl⟩
    change a.val i = i at ha
    change (g * a.val * g⁻¹) (g i) = g i
    simp [ha]
  · rw [Subgroup.card_map_of_injective (f := (γ g).toMonoidHom) (γ g).injective,card_P,card_P]

lemma faithful : Function.Injective points := by
  rw [injective_iff_map_eq_one]
  intro φ h
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  calc
    (φ g).val = points (MulAut.conj (φ g)) := (points_conj (φ g).val).symm
    _ = points (MulAut.conj g) := by rw [transport,map_mul,map_mul,map_inv,h,inv_one,one_mul,mul_one]
    _ = g.val := points_conj g.val

theorem by_subgroups : Claim ∧ Function.Bijective points ∧
    (∀ (φ : MulAut A4) i, (P i).map φ.toMonoidHom = P (points φ i)) ∧ ∀ g, points (γ g) = g := by
  have surj : Function.Surjective γ := fun φ => ⟨points φ,faithful (points_conj (points φ))⟩
  exact ⟨finish ⟨Function.LeftInverse.injective points_conj,surj⟩,
    ⟨faithful,fun g => ⟨γ g,points_conj g⟩⟩,fun φ i => (act_spec φ i).symm,points_conj⟩

end Arche.Lessons.Astra.ZooAlternatingGroupA41.Autos
