import Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings

namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow
open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall
open Shared KleinFour S4ModV Pairings

abbrev G := Perm (Fin 4)
abbrev P (p : Pairing) := MulAction.stabilizer G p

lemma central (p : Pairing) : P p = Subgroup.centralizer {v p} := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, MulAction.mem_stabilizer_iff]
  change φ g p = p ↔ _
  rw [← inj.eq_iff, Pairings.conj, mul_inv_eq_iff_eq_mul]
  rfl

lemma eight (p : Pairing) : Nat.card (P p) = 8 := by
  rcases pairing_cases p with rfl|rfl|rfl <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

lemma gen {A : Type*} [Group A] [Finite A] (H : Subgroup A) {n : ℕ}
    (hn : Nat.Prime n) (h : Nat.card H = n) :
    ∃ c : A, orderOf c = n ∧ H = Subgroup.zpowers c := by
  have : Nontrivial H := by
    by_contra! hsub
    have e : Nat.card H = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
    exact hn.ne_one (h.symm.trans e)
  obtain ⟨x,hx⟩ := exists_ne (1 : H)
  have o := Subgroup.orderOf_dvd_natCard H x.property
  rw [h] at o
  have eq := (hn.eq_one_or_self_of_dvd _ o).resolve_left
    (fun e => hx (Subtype.ext (orderOf_eq_one_iff.mp e)))
  refine ⟨x, eq, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property) ?_).symm⟩
  rw [Nat.card_zpowers,eq,h]

lemma order_three (H : Subgroup G) :
    Nat.card H = 3 ↔ ∃ c : G, c.cycleType = {3} ∧ H = Subgroup.zpowers c := by
  constructor
  · intro h
    obtain ⟨c,o,e⟩ := gen H (by decide : Nat.Prime 3) h
    have test : ∀ g : G, g ^ 3 = 1 → g ≠ 1 → g.cycleType = {3} := by decide +kernel
    exact ⟨c,test c (o ▸ pow_orderOf_eq_one c) (by intro eq; simp [eq] at o),e⟩
  · rintro ⟨c,t,rfl⟩
    rw [Nat.card_zpowers,← lcm_cycleType,t]; rfl

lemma image_two (H : Subgroup G) (h : Nat.card H = 8) :
    V ≤ H ∧ Nat.card (H.map φ) = 2 := by
  have prod := Subgroup.relIndex_mul_card V H
  rw [h, ← ker_eq, Subgroup.relIndex_ker, ker_eq] at prod
  have d := (H.map φ).card_subgroup_dvd_card
  have b := H.card_map_dvd φ
  rw [card_symPairing] at d
  rw [h] at b
  have l := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (show V ⊓ H ≤ V from inf_le_left))
  rw [card_V] at l
  have e : Nat.card (H.map φ) = 2 := by
    have d2 := Nat.dvd_gcd d b
    change Nat.card (H.map φ) ∣ 2 at d2
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ d2 with a|a
    · rw [a,one_mul] at prod; omega
    exact a
  rw [e] at prod
  exact ⟨inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [card_V];omega)),e⟩

lemma order_eight (H : Subgroup G) :
    Nat.card H = 8 ↔ ∃ p : Pairing, H = P p := by
  constructor
  · intro h
    obtain ⟨s,o,e⟩ := gen _ Nat.prime_two (image_two H h).2
    have fix : ∀ t : Perm Pairing, t ^ 2 = 1 → ∃ p : Pairing, t p = p := by decide +kernel
    obtain ⟨p,hp⟩ := fix s (o ▸ pow_orderOf_eq_one s)
    have le : H.map φ ≤ MulAction.stabilizer (Perm Pairing) p := by
      rw [e, Subgroup.zpowers_le]
      exact hp
    exact ⟨p,Subgroup.eq_of_le_of_card_ge (fun g hg => le ⟨g,hg,rfl⟩) (by rw [h,eight])⟩
  · rintro ⟨p,rfl⟩; exact eight p

lemma meet {p q : Pairing} (h : p ≠ q) : P p ⊓ P q = V := by
  have two : ∀ t : Perm Pairing, ∀ a b, a ≠ b → t a = a → t b = b → t = 1 := by
    decide +kernel
  refine le_antisymm (fun g hg => ?_) (le_inf (image_two _ (eight p)).1 (image_two _ (eight q)).1)
  rw [← ker_eq, MonoidHom.mem_ker]
  exact two (φ g) p q h hg.1 hg.2

lemma P_inj : Function.Injective P := by
  intro p q eq
  by_contra h
  have e := meet h
  rw [eq, inf_idem] at e
  have c := eight q
  rw [e,card_V] at c
  contradiction

-- The quarter-turn follows the square in the cyclic order 0,2,1,3.
abbrev rot : G := c[0,2,1,3]

def turn (i : ZMod 4) : G := rot ^ i.val

def symmetry : DihedralGroup 4 → G
  | .r i => turn i
  | .sr i => swap 0 1 * turn i

def symmetries : DihedralGroup 4 →* G where
  toFun := symmetry
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

lemma square : Function.Injective symmetries ∧ symmetries.range = P p1 := by
  have inj' : Function.Injective symmetries := by
    exact show ∀ a b, symmetry a = symmetry b → a = b by decide +kernel
  refine ⟨inj',Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (show ∀ x, symmetry x • p1 = p1 by decide +kernel) x
  · rw [eight,← Nat.card_congr (MonoidHom.ofInjective inj').toEquiv,DihedralGroup.nat_card]

lemma dihedral (p : Pairing) : Nonempty (P p ≃* DihedralGroup 4) := by
  obtain ⟨g,hg⟩ := φ_surjective (swap p1 p)
  have e : p = g • p1 := by change p = φ g p1;rw [hg,swap_apply_left]
  exact ⟨(MulAction.stabilizerEquivStabilizer e).symm.trans
    ((MulEquiv.subgroupCongr square.2.symm).trans (MonoidHom.ofInjective square.1).symm)⟩

def cycleAt : Fin 4 → G := ![c[1,2,3],c[0,2,3],c[0,1,3],c[0,1,2]]

def C (x : Fin 4) := Subgroup.zpowers (cycleAt x)

lemma fixes (c : G) (x : Fin 4) (hx : c x = x) :
    Subgroup.zpowers c ≤ MulAction.stabilizer G x :=
  Subgroup.zpowers_le.mpr hx

lemma C_inj : Function.Injective C := by
  intro x y he
  have fix : ∀ i j, cycleAt i j = j ↔ i = j := by decide +kernel
  have h : cycleAt x ∈ C y := he ▸ Subgroup.mem_zpowers _
  exact (fix x y).mp (fixes _ y ((fix y y).mpr rfl) h)

lemma range_three : Set.range C = {H : Subgroup G | Nat.card H = 3} := by
  ext H
  change H ∈ Set.range C ↔ Nat.card H = 3
  rw [order_three]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨cycleAt x,(show ∀ x, (cycleAt x).cycleType = {3} by decide +kernel) x,rfl⟩
  · rintro ⟨c,t,rfl⟩
    have choices : ∀ g : G, g.cycleType = {3} → ∃ x, g = cycleAt x ∨ g = (cycleAt x)⁻¹ := by
      decide +kernel
    obtain ⟨x,rfl|rfl⟩ := choices c t
    · exact ⟨x,rfl⟩
    exact ⟨x,Subgroup.zpowers_inv.symm⟩

open scoped Pointwise

def eightList : Finset G :=
  {1, d1, d2, d3, swap 0 1, swap 2 3, rot, c[0,3,1,2]}

lemma explicit :
    (P p1 : Set G) = (V : Set G) ∪ (swap 0 1 : G) • (V : Set G) ∧
    (P p1 : Set G) = ↑eightList := by
  constructor
  · ext g
    rw [SetLike.mem_coe,MulAction.mem_stabilizer_iff,Set.mem_union,Set.mem_smul_set_iff_inv_smul_mem]
    simp only [SetLike.mem_coe,mem_V]
    revert g
    decide +kernel
  · ext g
    rw [SetLike.mem_coe,MulAction.mem_stabilizer_iff,Finset.mem_coe]
    revert g
    decide +kernel

theorem certificate :
    {H : Subgroup G | Nat.card H = 8}.ncard = 3 ∧
    (∀ H : Subgroup G, Nat.card H = 8 ↔ ∃ p, H = P p) ∧
    (∀ p, P p = Subgroup.centralizer {v p} ∧ V ≤ P p ∧ Nonempty (P p ≃* DihedralGroup 4)) ∧
    (∀ p q, p ≠ q → P p ⊓ P q = V) ∧
    ((P p1 : Set G) = (V : Set G) ∪ (swap 0 1 : G) • (V : Set G) ∧
      (P p1 : Set G) = ↑eightList) ∧
    (Function.Injective symmetries ∧ symmetries.range = P p1) ∧
    {H : Subgroup G | Nat.card H = 3}.ncard = 4 ∧
    (∀ H : Subgroup G, Nat.card H = 3 ↔ ∃ c : G, c.cycleType = {3} ∧ H = Subgroup.zpowers c) ∧
    (∀ c : G, ∀ x : Fin 4, c x = x → Subgroup.zpowers c ≤ MulAction.stabilizer G x) := by
  refine ⟨?_,order_eight,fun p => ⟨central p,(image_two _ (eight p)).1,dihedral p⟩,
    fun _ _ h => meet h,explicit,square,?_,order_three,fixes⟩
  · have range : {H : Subgroup G | Nat.card H = 8} = Set.range P := by
      ext H
      simp only [Set.mem_ofPred_eq,order_eight,Set.mem_range,eq_comm]
    rw [range,Set.ncard_range_of_injective P_inj,Nat.card_eq_fintype_card,card_pairing]
  · rw [← range_three,Set.ncard_range_of_injective C_inj,Nat.card_fin]

end Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow
