import Mathlib
namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Orders
open Subgroup
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G] {p a m : ℕ} [hp : Fact p.Prime]

def Complement (p : ℕ) (K : Subgroup G) [K.Normal] :=
  ¬ p ∣ Nat.card K ∧ IsPGroup p (G ⧸ K)

variable {K L : Subgroup G} [K.Normal] [L.Normal]

lemma size (h : Nat.card G = p^a*m) (hm : ¬ p ∣ m) :
    Complement p K ↔ Nat.card K = m := by
  have eq := K.card_eq_card_quotient_mul_card_subgroup.symm.trans h
  constructor
  · rintro ⟨hk,hq⟩
    obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp hq
    refine Nat.dvd_antisymm ?_ ?_
    · apply ((hp.out.coprime_iff_not_dvd.mpr hk).symm.pow_right a).dvd_of_dvd_mul_left
      rw [←h]
      exact K.card_subgroup_dvd_card
    · apply ((hp.out.coprime_iff_not_dvd.mpr hm).symm.pow_right b).dvd_of_dvd_mul_left
      rw [←hb,eq]
      exact dvd_mul_left _ _
  · intro hk
    rw [←hk] at eq
    exact ⟨hk.symm ▸ hm,IsPGroup.iff_card.mpr ⟨a,Nat.mul_right_cancel Nat.card_pos eq⟩⟩

lemma sylowSize (h : Nat.card G = p^a*m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p^a := by
  have m0 : m ≠ 0 := by intro e; exact hm (e.symm ▸ dvd_zero p)
  rw [P.card_eq_multiplicity,h,Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) m0,
    add_apply,Nat.factorization_eq_zero_of_not_dvd hm,hp.out.factorization_pow,
    Finsupp.single_eq_same,add_zero]

lemma split (h : Nat.card G = p^a*m) (hm : ¬ p ∣ m) (hk : Complement p K) (P : Sylow p G) :
    K ⊓ P.toSubgroup = ⊥ ∧ (K : Set G) * (P : Set G) = Set.univ ∧
    K.IsComplement' P.toSubgroup ∧ Nonempty (G ⧸ K ≃* P) ∧
    ∃ α : P →* MulAut K, ∃ e : SemidirectProduct K P α ≃* G,
      ∀ k : K, ∀ x : P, e ⟨k,x⟩ = k.val*x.val := by
  have ck := (size h hm).mp hk
  have cp := sylowSize h hm P
  have compl : K.IsComplement' P.toSubgroup := by
    apply isComplement'_of_coprime
    · rw [ck,cp,mul_comm,h]
    · rw [ck,cp]
      exact (hp.out.coprime_iff_not_dvd.mpr hm).symm.pow_right _
  refine ⟨compl.disjoint.eq_bot,?_,compl,⟨compl.symm.QuotientMulEquiv⟩,
    _,SemidirectProduct.mulEquivSubgroup compl,fun _ _ => rfl⟩
  apply Set.eq_univ_iff_forall.mpr
  intro g
  obtain ⟨⟨k,x⟩,he⟩ := compl.2 g
  exact ⟨k,k.property,x,x.property,he⟩

/-- The order of the projected element divides two coprime numbers. -/
lemma membership (hk : Complement p K) (x : G) : x ∈ K ↔ ¬ p ∣ orderOf x := by
  constructor
  · intro hx hd
    apply hk.1
    have d : orderOf x ∣ Nat.card K := by
      exact (orderOf_map_dvd K.subtype ⟨x,hx⟩).trans (orderOf_dvd_natCard _)
    exact hd.trans d
  · intro hd
    obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp hk.2
    let π := QuotientGroup.mk' K
    have d := orderOf_dvd_natCard (π x)
    rw [hb] at d
    have one := Nat.eq_one_of_dvd_coprimes
      ((hp.out.coprime_iff_not_dvd.mpr hd).pow_left b) d (orderOf_map_dvd π x)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp one)

lemma unique (hk : Complement p K) (hl : Complement p L) : K = L := by
  ext x
  exact (membership hk x).trans (membership hl x).symm

omit [Finite G] hp [K.Normal] in
lemma characteristicOfSet (h : ∀ x : G, x ∈ K ↔ ¬ p ∣ orderOf x) : K.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro f x hx
  change f x ∈ K
  rw [h,f.orderOf_eq]
  exact (h x).mp hx

lemma topCase (h : ¬ p ∣ Nat.card G) : Complement p (⊤ : Subgroup G) :=
  (size (a := 0) (m := Nat.card G) (by simp) h).mpr card_top

lemma botCase (h : IsPGroup p G) : Complement p (⊥ : Subgroup G) := by
  obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp h
  exact (size (m := 1) (by rw [hb,mul_one] : Nat.card G = p^b*1)
    hp.out.not_dvd_one).mpr card_bot

theorem certificate (h : Nat.card G = p^a*m) (hm : ¬ p ∣ m) :
    (∀ K : Subgroup G, ∀ _ : K.Normal, (Complement p K ↔ Nat.card K = m) ∧
      (Complement p K → (∀ P : Sylow p G, K ⊓ P.toSubgroup = ⊥ ∧
        (K : Set G) * (P : Set G) = Set.univ ∧ K.IsComplement' P.toSubgroup ∧
        Nonempty (G ⧸ K ≃* P) ∧ ∃ α : P →* MulAut K, ∃ e : SemidirectProduct K P α ≃* G,
          ∀ k : K, ∀ x : P, e ⟨k,x⟩ = k.val*x.val) ∧
        (∀ x, x ∈ K ↔ ¬ p ∣ orderOf x) ∧ K.Characteristic ∧
        (∀ L : Subgroup G, ∀ _ : L.Normal, Complement p L → K = L) ∧
        (¬ p ∣ Nat.card G → K = ⊤) ∧ (IsPGroup p G → K = ⊥))) ∧
    (¬ p ∣ Nat.card G → Complement p (⊤ : Subgroup G)) ∧
    (IsPGroup p G → Complement p (⊥ : Subgroup G)) ∧
    ((∃ K : Subgroup G, ∃ _ : K.Normal, Complement p K) ↔
      ∃ K : Subgroup G, Nat.card K = m ∧ ∀ x, x ∈ K ↔ ¬ p ∣ orderOf x) := by
  refine ⟨fun K _ => ⟨size h hm,fun hk =>
    ⟨split h hm hk,membership hk,characteristicOfSet (membership hk),
      fun L _ => unique hk,fun ht => unique hk (topCase ht),fun hb => unique hk (botCase hb)⟩⟩,
    topCase,botCase,?_⟩
  constructor
  · rintro ⟨H,hn,hc⟩
    exact ⟨H,(size h hm).mp hc,membership hc⟩
  · rintro ⟨H,hs,hc⟩
    have := characteristicOfSet hc
    exact ⟨H,inferInstance,(size h hm).mpr hs⟩

end
end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Orders
