import Mathlib

/-!
Certificates for the worked solutions `x.grp.sylow.sylow-subgroups.08` to `.17`.
-/

namespace Arche.Lessons.Sol.L5.C15

open Subgroup
open scoped Pointwise

/-! ### General helpers -/

section general

variable {G : Type*} [Group G] {p : ℕ}

theorem zpowers_isPGroup {a : G} {k : ℕ} [Fact p.Prime] (h : orderOf a = p ^ k) :
    IsPGroup p (zpowers a) := by
  refine IsPGroup.of_card (n := k) ?_
  rw [Nat.card_zpowers, h]

theorem orderOf_of_mem_pGroup {H : Subgroup G} (hH : IsPGroup p H) {g : G} (hg : g ∈ H)
    [Fact p.Prime] : ∃ k, orderOf g = p ^ k := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hH) ⟨g, hg⟩
  exact ⟨k, by rwa [Subgroup.orderOf_mk] at hk⟩

theorem sylow_max (P : Sylow p G) {Q : Subgroup G} (hQ : IsPGroup p Q) (hle : (P : Subgroup G) ≤ Q) :
    Q = (P : Subgroup G) :=
  le_antisymm (P.maximal_isPGroup.2 hQ hle) hle

/-- A normal Sylow subgroup contains every `p`-subgroup. -/
theorem le_of_normal_sylow [Finite G] [Fact p.Prime] (S : Sylow p G) [hS : (S : Subgroup G).Normal]
    {Q : Subgroup G} (hQ : IsPGroup p Q) : Q ≤ (S : Subgroup G) := by
  obtain ⟨R, hR⟩ := hQ.exists_le_sylow
  have := Sylow.unique_of_normal S hS
  rwa [Subsingleton.elim R S] at hR

theorem card_sylow_eq_prime [Finite G] [hp : Fact p.Prime] (h1 : p ∣ Nat.card G)
    (h2 : ¬ p ^ 2 ∣ Nat.card G) (P : Sylow p G) : Nat.card (P : Subgroup G) = p := by
  have hf : (Nat.card G).factorization p = 1 := by
    have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have a : 1 ≤ (Nat.card G).factorization p :=
      (hp.out.dvd_iff_one_le_factorization h0).mp h1
    have b : ¬ 2 ≤ (Nat.card G).factorization p := fun h =>
      h2 ((hp.out.pow_dvd_iff_le_factorization h0).mpr h)
    omega
  rw [P.card_eq_multiplicity, hf, pow_one]

end general

/-! ### Exercise 10 -/

section ex10

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem sylow_iff_card (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) (H : Subgroup G) :
    (∃ P : Sylow p G, (P : Subgroup G) = H) ↔ Nat.card H = p := by
  constructor
  · rintro ⟨P, rfl⟩
    exact card_sylow_eq_prime h1 h2 P
  · intro h
    have hH : IsPGroup p H := IsPGroup.of_card (n := 1) (by rw [h, pow_one])
    obtain ⟨P, hP⟩ := hH.exists_le_sylow
    refine ⟨P, (Subgroup.eq_of_le_of_card_ge hP ?_).symm⟩
    rw [h, card_sylow_eq_prime h1 h2 P]

theorem sylow_inf_bot (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) (P Q : Sylow p G)
    (hPQ : P ≠ Q) : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  have hP := card_sylow_eq_prime h1 h2 P
  have hQ := card_sylow_eq_prime h1 h2 Q
  have hd : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ p :=
    by
      have := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ (Q : Subgroup G) ≤ (P : Subgroup G))
      rwa [hP] at this
  rcases (Nat.dvd_prime hp.out).mp hd with h | h
  · exact Subgroup.card_eq_one.mp h
  · have a : (P : Subgroup G) ⊓ (Q : Subgroup G) = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hP])
    have b : (P : Subgroup G) ⊓ (Q : Subgroup G) = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, hQ])
    exact (hPQ (Sylow.ext (a.symm.trans b))).elim

theorem card_order_p (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    Nat.card {g : G // orderOf g = p} = Nat.card (Sylow p G) * (p - 1) := by
  classical
  have key : ∀ (P : Sylow p G) (x : (P : Subgroup G)), x ≠ 1 → orderOf (x : G) = p := by
    intro P x hx
    have hd : orderOf x ∣ p := by
      have := orderOf_dvd_natCard x
      rwa [card_sylow_eq_prime h1 h2 P] at this
    rw [Subgroup.orderOf_coe]
    rcases (Nat.dvd_prime hp.out).mp hd with h | h
    · exact (hx (orderOf_eq_one_iff.mp h)).elim
    · exact h
  let f : (Σ P : Sylow p G, {x : (P : Subgroup G) // x ≠ 1}) → {g : G // orderOf g = p} :=
    fun y => ⟨(y.2.1 : G), key y.1 y.2.1 y.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨P, x, hx⟩ ⟨Q, y, hy⟩ h
      have hxy : (x : G) = (y : G) := congrArg Subtype.val h
      have hPQ : P = Q := by
        by_contra hne
        have hm : (x : G) ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) :=
          ⟨x.2, hxy ▸ y.2⟩
        rw [sylow_inf_bot h1 h2 P Q hne, Subgroup.mem_bot] at hm
        exact hx (Subtype.ext hm)
      subst hPQ
      have : x = y := Subtype.ext hxy
      subst this
      rfl
    · rintro ⟨g, hg⟩
      have hc : Nat.card (zpowers g) = p := by rw [Nat.card_zpowers, hg]
      obtain ⟨P, hP⟩ := (sylow_iff_card h1 h2 _).mpr hc
      have hm : g ∈ (P : Subgroup G) := hP ▸ mem_zpowers g
      refine ⟨⟨P, ⟨g, hm⟩, ?_⟩, rfl⟩
      intro h
      have : g = 1 := congrArg Subtype.val h
      rw [this, orderOf_one] at hg
      exact hp.out.one_lt.ne hg
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have := Fintype.ofFinite (Sylow p G)
  rw [Nat.card_sigma]
  have hs : ∀ P : Sylow p G, Nat.card {x : (P : Subgroup G) // x ≠ 1} = p - 1 := by
    intro P
    have := Fintype.ofFinite (P : Subgroup G)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, card_sylow_eq_prime h1 h2 P]
  simp [hs]

/-- `x.grp.sylow.sylow-subgroups.10.solution` -/
theorem ex10 (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    (∀ H : Subgroup G, (∃ P : Sylow p G, (P : Subgroup G) = H) ↔ Nat.card H = p) ∧
      (∀ P Q : Sylow p G, P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) ∧
      Nat.card {g : G // orderOf g = p} = Nat.card (Sylow p G) * (p - 1) :=
  ⟨sylow_iff_card h1 h2, sylow_inf_bot h1 h2, card_order_p h1 h2⟩

end ex10

/-! ### Exercise 8 -/

abbrev A4 := alternatingGroup (Fin 4)

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem A4_no_index_two (K : Subgroup A4) (h : Nat.card K = 6) : False := by
  classical
  have hi : K.index = 2 := by
    have := K.card_mul_index
    rw [h, card_A4] at this
    omega
  have h3 : ∀ x : A4, x ^ 3 = 1 → x ∈ K := by
    intro x hx
    have e : (x ^ 2) ^ 2 = x := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hx, one_mul, pow_one]
    exact e ▸ sq_mem_of_index_two hi (x ^ 2)
  have h9 : Fintype.card {x : A4 // x ^ 3 = 1} = 9 := by decide
  have : Nat.card {x : A4 // x ^ 3 = 1} ≤ Nat.card K :=
    Nat.card_le_card_of_injective (fun x => (⟨x.1, h3 x.1 x.2⟩ : K))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  rw [Nat.card_eq_fintype_card, h9, h] at this
  omega

theorem A4_generated (H : Subgroup A4) (hH : Nat.card H = 3) (a : A4) (ha : orderOf a = 3)
    (haH : a ∉ H) :
    closure ((H : Set A4) ∪ {a}) = ⊤ ∧ ¬ IsPGroup 3 (closure ((H : Set A4) ∪ {a})) := by
  set J := closure ((H : Set A4) ∪ {a}) with hJ
  have hHJ : H ≤ J := fun x hx => subset_closure (Or.inl hx)
  have haJ : a ∈ J := subset_closure (Or.inr rfl)
  have hne : Nat.card J ≠ 3 := by
    intro h
    have : H = J := Subgroup.eq_of_le_of_card_ge hHJ (by rw [h, hH])
    exact haH (this ▸ haJ)
  have h3 : 3 ∣ Nat.card J := hH ▸ Subgroup.card_dvd_of_le hHJ
  have h12 : Nat.card J ∣ 12 := card_A4 ▸ J.card_subgroup_dvd_card
  have hle : Nat.card J ≤ 12 := Nat.le_of_dvd (by norm_num) h12
  have h6 : Nat.card J ≠ 6 := fun h => A4_no_index_two J h
  have htop : Nat.card J = 12 := by
    have hpos : 0 < Nat.card J := Nat.card_pos
    generalize hn : Nat.card J = n at *
    interval_cases n <;> omega
  refine ⟨J.eq_top_of_card_eq (htop.trans card_A4.symm), fun hp => ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  rw [htop] at hn
  have : 3 ∣ 4 := by
    have h4 : 4 ∣ 3 ^ n := hn ▸ (by norm_num)
    have : Nat.Coprime 4 (3 ^ n) := Nat.Coprime.pow_right n (by norm_num)
    have := this.eq_one_of_dvd h4
    omega
  omega

/-- The 3-cycle `(1 2 3)`. -/
def c123 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
  rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- The 3-cycle `(1 2 4)`. -/
def c124 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by
  rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

theorem small_order {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 12) (H : Subgroup G)
    (hH : IsPGroup 3 H) (a : G) (ha : orderOf a = 3) :
    IsPGroup 3 (closure ((H : Set G) ∪ {a})) := by
  have h3 : 3 ∣ Nat.card G := ha ▸ orderOf_dvd_natCard a
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcases : Nat.card G = 3 ∨ Nat.card G = 6 ∨ Nat.card G = 9 := by omega
  have whole : ∀ n, Nat.card G = 3 ^ n → IsPGroup 3 (closure ((H : Set G) ∪ {a})) :=
    fun n hn => (IsPGroup.of_card hn).to_subgroup _
  rcases hcases with h | h | h
  · exact whole 1 (by simpa using h)
  · obtain ⟨S⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hS : Nat.card (S : Subgroup G) = 3 :=
      card_sylow_eq_prime (by rw [h]; norm_num) (by rw [h]; norm_num) S
    have hi : (S : Subgroup G).index = 2 := by
      have := (S : Subgroup G).card_mul_index
      rw [hS, h] at this
      omega
    have : (S : Subgroup G).Normal := normal_of_index_eq_two hi
    have hle : closure ((H : Set G) ∪ {a}) ≤ (S : Subgroup G) := by
      rw [closure_le]
      rintro x (hx | hx)
      · exact le_of_normal_sylow S hH hx
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact le_of_normal_sylow S (zpowers_isPGroup (p := 3) (k := 1) (by simpa using ha))
          (mem_zpowers _)
    exact S.isPGroup.to_le hle
  · exact whole 2 (by rw [h]; norm_num)

/-- `x.grp.sylow.sylow-subgroups.08.solution` -/
theorem ex8 :
    Nat.card A4 = 12 ∧
    (∀ H : Subgroup A4, Nat.card H = 3 → ∀ a : A4, orderOf a = 3 → a ∉ H →
      IsPGroup 3 H ∧ closure ((H : Set A4) ∪ {a}) = ⊤ ∧
        ¬ IsPGroup 3 (closure ((H : Set A4) ∪ {a}))) ∧
    (Nat.card (zpowers c123) = 3 ∧ orderOf c124 = 3 ∧ c124 ∉ zpowers c123) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 12 → ∀ H : Subgroup G, IsPGroup 3 H →
      ∀ a : G, orderOf a = 3 → IsPGroup 3 (closure ((H : Set G) ∪ {a}))) := by
  refine ⟨card_A4, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro H hH a ha haH
    exact ⟨IsPGroup.of_card (n := 1) (by simpa using hH), A4_generated H hH a ha haH⟩
  · rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)
  · intro h
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp h
    have hc : Commute c123 c124 := hn ▸ Commute.self_zpow c123 n
    have : c123 * c124 ≠ c124 * c123 := by decide
    exact this hc
  · intro G _ _ hG H hH a ha
    exact small_order hG H hH a ha

/-! ### Exercise 9 -/

theorem product_with_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) (a : G) (ha : ∃ k, orderOf a = p ^ k) :
    closure ((H : Set G) ∪ {a}) = H ⊔ zpowers a ∧
    (↑(closure ((H : Set G) ∪ {a})) : Set G) = (H : Set G) * (zpowers a : Set G) ∧
    IsPGroup p (closure ((H : Set G) ∪ {a})) ∧
    ∃ k, orderOf (a : G ⧸ H) = p ^ k ∧
      Nat.card (closure ((H : Set G) ∪ {a})) = Nat.card H * p ^ k := by
  obtain ⟨m, hm⟩ := ha
  have e : closure ((H : Set G) ∪ {a}) = H ⊔ zpowers a := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← zpowers_eq_closure]
  have hdvd : orderOf (a : G ⧸ H) ∣ p ^ m := hm ▸ orderOf_map_dvd (QuotientGroup.mk' H) a
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  have hmap : (H ⊔ zpowers a).map (QuotientGroup.mk' H) = zpowers (a : G ⧸ H) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers]
    rfl
  have hcard : Nat.card (H ⊔ zpowers a : Subgroup G) = Nat.card H * p ^ k := by
    set J := H ⊔ zpowers a with hJ
    have hHJ : H ≤ J := le_sup_left
    let f : J →* G ⧸ H := (QuotientGroup.mk' H).comp J.subtype
    have hker : f.ker = H.subgroupOf J := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
      rfl
    have hrange : f.range = zpowers (a : G ⧸ H) := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype, hmap]
    have h1 := f.ker.card_mul_index
    rw [Subgroup.index_ker, hrange, Nat.card_zpowers, hk, hker,
      Nat.card_congr (subgroupOfEquivOfLe hHJ).toEquiv] at h1
    exact h1.symm
  rw [e]
  refine ⟨rfl, normal_mul H (zpowers a), ?_, k, hk, hcard⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hH
  exact IsPGroup.of_card (n := n + k) (by rw [hcard, hn, pow_add])

/-- The Klein four-group inside `S_4`. -/
def V4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ x y : Equiv.Perm (Fin 4),
        (x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2) →
        (y = 1 ∨ y = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          y = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ y = Equiv.swap 0 3 * Equiv.swap 1 2) →
        (x * y = 1 ∨ x * y = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          x * y = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
          x * y = Equiv.swap 0 3 * Equiv.swap 1 2) := by decide
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ x : Equiv.Perm (Fin 4),
        (x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2) →
        (x⁻¹ = 1 ∨ x⁻¹ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          x⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x⁻¹ = Equiv.swap 0 3 * Equiv.swap 1 2) := by
      decide
    exact fun {a} ha => h a ha

instance : DecidablePred (· ∈ V4) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2))

instance V4_normal : V4.Normal := by
  constructor
  have h : ∀ n g : Equiv.Perm (Fin 4), n ∈ V4 → g * n * g⁻¹ ∈ V4 := by decide
  exact fun n hn g => h n g hn

theorem V4_card : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem V4_instance (a : Equiv.Perm (Fin 4)) (h2 : a ^ 2 ∈ V4) (h1 : a ∉ V4)
    (ha : ∃ k, orderOf a = 2 ^ k) :
    Nat.card (closure ((V4 : Set (Equiv.Perm (Fin 4))) ∪ {a})) = 8 := by
  have hV : IsPGroup 2 V4 := IsPGroup.of_card (n := 2) (by rw [V4_card]; rfl)
  obtain ⟨_, _, _, k, hk, hc⟩ := product_with_normal V4 hV a ha
  have : orderOf (a : Equiv.Perm (Fin 4) ⧸ V4) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact h2
    · rw [Ne, QuotientGroup.eq_one_iff]; exact h1
  rw [this] at hk
  rw [hc, ← hk, V4_card]

/-- `x.grp.sylow.sylow-subgroups.09.solution` -/
theorem ex9 :
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (H : Subgroup G) [H.Normal],
      IsPGroup p H → ∀ a : G, (∃ k, orderOf a = p ^ k) →
      closure ((H : Set G) ∪ {a}) = H ⊔ zpowers a ∧
      (↑(closure ((H : Set G) ∪ {a})) : Set G) = (H : Set G) * (zpowers a : Set G) ∧
      IsPGroup p (closure ((H : Set G) ∪ {a})) ∧
      ∃ k, orderOf (a : G ⧸ H) = p ^ k ∧
        Nat.card (closure ((H : Set G) ∪ {a})) = Nat.card H * p ^ k) ∧
    (V4.Normal ∧ Nat.card V4 = 4 ∧
      (∀ a ∈ ({Equiv.swap 0 1, finRotate 4} : Set (Equiv.Perm (Fin 4))),
        a ^ 2 ∈ V4 ∧ a ∉ V4 ∧
        Nat.card (closure ((V4 : Set (Equiv.Perm (Fin 4))) ∪ {a})) = 8)) := by
  refine ⟨fun G _ _ p _ H _ hH a ha => product_with_normal H hH a ha, V4_normal, V4_card, ?_⟩
  rintro a (rfl | ha)
  · have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ^ 2 ∈ V4 := by decide
    have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ∉ V4 := by decide
    refine ⟨h2, h1, V4_instance _ h2 h1 ⟨1, ?_⟩⟩
    exact orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (p := 2) (n := 0) (by decide) (by decide)
  · rw [Set.mem_singleton_iff] at ha
    subst ha
    have h2 : (finRotate 4) ^ 2 ∈ V4 := by decide
    have h1 : finRotate 4 ∉ V4 := by decide
    refine ⟨h2, h1, V4_instance _ h2 h1 ⟨2, ?_⟩⟩
    exact orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (p := 2) (n := 1) (by decide) (by decide)

/-! ### Exercise 11 -/

abbrev S3 := Equiv.Perm (Fin 3)

theorem normal_of_coset_mul {G : Type*} [Group G] (P : Subgroup G)
    (h : ∃ mul : G ⧸ P → G ⧸ P → G ⧸ P, ∀ x y : G,
      mul (x : G ⧸ P) (y : G ⧸ P) = ((x * y : G) : G ⧸ P)) : P.Normal := by
  obtain ⟨mul, hm⟩ := h
  constructor
  intro x hx g
  have e : ((g : G) : G ⧸ P) = ((g * x : G) : G ⧸ P) := by
    rw [QuotientGroup.eq, inv_mul_cancel_left]; exact hx
  have h2 : ((g * g⁻¹ : G) : G ⧸ P) = ((g * x * g⁻¹ : G) : G ⧸ P) := by
    rw [← hm, ← hm, e]
  rw [mul_inv_cancel, QuotientGroup.eq, inv_one, one_mul] at h2
  exact h2

/-- `x.grp.sylow.sylow-subgroups.11.solution` -/
theorem ex11 :
    (∀ (G : Type) [Group G] (P : Subgroup G),
      (∃ mul : G ⧸ P → G ⧸ P → G ⧸ P, ∀ x y : G,
        mul (x : G ⧸ P) (y : G ⧸ P) = ((x * y : G) : G ⧸ P)) → P.Normal) ∧
    (let P : Subgroup S3 := zpowers (Equiv.swap 0 1)
     let c : S3 := Equiv.swap 0 2
     let d : S3 := Equiv.swap 0 2 * Equiv.swap 0 1
     (c : S3 ⧸ P) = (d : S3 ⧸ P) ∧ c * c ∈ P ∧ d * d ∉ P ∧
      ¬ ∃ mul : S3 ⧸ P → S3 ⧸ P → S3 ⧸ P, ∀ x y : S3,
        mul (x : S3 ⧸ P) (y : S3 ⧸ P) = ((x * y : S3) : S3 ⧸ P)) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Subgroup G) [P.Normal],
      IsPGroup p P → p ∣ Nat.card (G ⧸ P) →
      ∃ H : Subgroup G, P ≤ H ∧ Nat.card H = p * Nat.card P ∧ IsPGroup p H) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      ¬ p ∣ (P : Subgroup G).index) := by
  refine ⟨fun G _ P h => normal_of_coset_mul P h, ?_, ?_, fun G _ _ p _ P => P.not_dvd_index⟩
  · intro P c d
    have hmem : ∀ x : S3, x ∈ P → x = 1 ∨ x = Equiv.swap 0 1 := by
      intro x hx
      have hle : P ≤ ({ carrier := {y | y = 1 ∨ y = Equiv.swap 0 1}
                        one_mem' := Or.inl rfl
                        mul_mem' := by
                          have h : ∀ a b : S3, (a = 1 ∨ a = Equiv.swap 0 1) →
                              (b = 1 ∨ b = Equiv.swap 0 1) →
                              (a * b = 1 ∨ a * b = Equiv.swap 0 1) := by decide
                          exact fun {a b} ha hb => h a b ha hb
                        inv_mem' := by
                          have h : ∀ a : S3, (a = 1 ∨ a = Equiv.swap 0 1) →
                              (a⁻¹ = 1 ∨ a⁻¹ = Equiv.swap 0 1) := by decide
                          exact fun {a} ha => h a ha } : Subgroup S3) := by
        rw [zpowers_le]; exact Or.inr rfl
      exact hle hx
    have h1 : (c : S3 ⧸ P) = (d : S3 ⧸ P) := by
      rw [QuotientGroup.eq]
      have : c⁻¹ * d = Equiv.swap 0 1 := by decide
      rw [this]; exact mem_zpowers _
    have h2 : c * c ∈ P := by
      have : c * c = 1 := by decide
      rw [this]; exact one_mem _
    have h3 : d * d ∉ P := by
      intro h
      have : ¬ (d * d = 1 ∨ d * d = Equiv.swap 0 1) := by decide
      exact this (hmem _ h)
    refine ⟨h1, h2, h3, ?_⟩
    rintro ⟨mul, hm⟩
    have e : ((c * c : S3) : S3 ⧸ P) = ((d * d : S3) : S3 ⧸ P) := by
      rw [← hm, ← hm, h1]
    rw [QuotientGroup.eq] at e
    have := mul_mem h2 e
    rw [mul_inv_cancel_left] at this
    exact h3 this
  · intro G _ _ p _ P _ hP hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    set H := (zpowers x).comap (QuotientGroup.mk' P) with hH
    have hPH : P ≤ H := by
      intro y hy
      rw [hH, mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]
      exact one_mem _
    have hcard : Nat.card H = p * Nat.card P := by
      let f : H →* G ⧸ P := (QuotientGroup.mk' P).comp H.subtype
      have hker : f.ker = P.subgroupOf H := by
        rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
        rfl
      have hrange : f.range = zpowers x := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype, hH,
          map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective P)]
      have h1 := f.ker.card_mul_index
      rw [Subgroup.index_ker, hrange, Nat.card_zpowers, hx, hker,
        Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv, mul_comm] at h1
      exact h1.symm
    refine ⟨H, hPH, hcard, ?_⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
    exact IsPGroup.of_card (n := n + 1) (by rw [hcard, hn, pow_succ'])

/-! ### Exercise 12 -/

/-- `(1 2)(3 4)`. -/
def d12 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
  rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- `x.grp.sylow.sylow-subgroups.12.solution` -/
theorem ex12 :
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G)
      [(S : Subgroup G).Normal] (K : Subgroup G),
      (∀ Q : Subgroup K, IsPGroup p Q → Q ≤ (S : Subgroup G).subgroupOf K) ∧
      IsPGroup p ((S : Subgroup G).subgroupOf K) ∧
      (∃ T : Sylow p K, (T : Subgroup K) = (S : Subgroup G).subgroupOf K) ∧
      (∀ Q : Sylow p K, (Q : Subgroup K) = (S : Subgroup G).subgroupOf K) ∧
      ((S : Subgroup G).subgroupOf K).Normal ∧
      (∀ Q : Subgroup K, IsPGroup p Q →
        ∃ g : G, ∀ x ∈ Q.map K.subtype, g * x * g⁻¹ ∈ (S : Subgroup G))) ∧
    (∃ (S : Sylow 2 A4) (K : Subgroup A4), (S : Subgroup A4).Normal ∧
      Nat.card (S : Subgroup A4) = 4 ∧ K = zpowers d12 ∧ (S : Subgroup A4) ⊓ K = K ∧
      ¬ ((S : Subgroup A4) ⊓ K).Normal) := by
  constructor
  · intro G _ _ p _ S _ K
    have key : ∀ Q : Subgroup K, IsPGroup p Q → Q ≤ (S : Subgroup G).subgroupOf K := by
      intro Q hQ x hx
      exact le_of_normal_sylow S (hQ.map K.subtype) (mem_map_of_mem K.subtype hx)
    have hS : IsPGroup p ((S : Subgroup G).subgroupOf K) :=
      S.isPGroup.comap_of_injective K.subtype K.subtype_injective
    refine ⟨key, hS, ?_, fun Q => ?_, inferInstance, fun Q hQ => ⟨1, fun x hx => ?_⟩⟩
    · obtain ⟨T, hT⟩ := hS.exists_le_sylow
      exact ⟨T, le_antisymm (key _ T.isPGroup) hT⟩
    · exact (sylow_max Q hS (key _ Q.isPGroup)).symm
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [one_mul, inv_one, mul_one]
      exact key Q hQ hy
  · have hconj : ∀ x y : A4, x ^ 2 = 1 → (y * x * y⁻¹) ^ 2 = 1 := by
      intro x y h
      rw [conj_pow, h, mul_one, mul_inv_cancel]
    let V : Subgroup A4 :=
      { carrier := {x | x ^ 2 = 1}
        one_mem' := one_pow 2
        mul_mem' := by
          have h : ∀ a b : A4, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide
          exact fun {a b} ha hb => h a b ha hb
        inv_mem' := fun {x} (h : x ^ 2 = 1) => show x⁻¹ ^ 2 = 1 by rw [inv_pow, h, inv_one] }
    have hVn : V.Normal := ⟨fun x hx y => hconj x y hx⟩
    have hVc : Nat.card V = 4 := by
      have h : Fintype.card {x : A4 // x ^ 2 = 1} = 4 := by decide
      exact (Nat.card_eq_fintype_card (α := {x : A4 // x ^ 2 = 1})).trans h
    have hVp : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by rw [hVc]; rfl)
    obtain ⟨S, hS⟩ := hVp.exists_le_sylow
    have hSV : V = (S : Subgroup A4) := by
      refine Subgroup.eq_of_le_of_card_ge hS ?_
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup
      have hd : Nat.card (S : Subgroup A4) ∣ 12 := card_A4 ▸ Subgroup.card_subgroup_dvd_card _
      rw [hVc, hn]
      rw [hn] at hd
      have : n ≤ 3 := by
        have h1 := Nat.le_of_dvd (by norm_num) hd
        by_contra h
        have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases n <;> omega
    have hd : d12 ∈ V := show d12 ^ 2 = 1 by decide
    have hKV : zpowers d12 ≤ V := zpowers_le.mpr hd
    have hinf : (S : Subgroup A4) ⊓ zpowers d12 = zpowers d12 := by
      rw [← hSV]; exact inf_eq_right.mpr hKV
    refine ⟨S, zpowers d12, hSV ▸ hVn, hSV ▸ hVc, rfl, hinf, ?_⟩
    rw [hinf]
    intro hn
    have h := hn.conj_mem d12 (mem_zpowers _) c123
    have ho : orderOf d12 = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [mem_zpowers_iff_mem_range_orderOf, ho] at h
    have : c123 * d12 * c123⁻¹ ∉ (Finset.range 2).image (d12 ^ ·) := by decide
    exact this h

/-! ### Exercise 13 -/

/-- `x.grp.sylow.sylow-subgroups.13.solution` -/
theorem ex13 {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (N : Subgroup G) [N.Normal]
    (hN : IsPGroup p N) (P : Sylow p G) :
    N ≤ (P : Subgroup G) ∧
    Nat.card ((P : Subgroup G).map (QuotientGroup.mk' N)) * Nat.card N =
      Nat.card (P : Subgroup G) ∧
    ∃ Q : Sylow p (G ⧸ N), (Q : Subgroup (G ⧸ N)) = (P : Subgroup G).map (QuotientGroup.mk' N) := by
  have hNP : N ≤ (P : Subgroup G) := by
    have h : IsPGroup p (N ⊔ (P : Subgroup G) : Subgroup G) :=
      hN.to_sup_of_normal_left P.isPGroup
    have := sylow_max P h le_sup_right
    exact this ▸ le_sup_left
  refine ⟨hNP, ?_, ?_⟩
  · let f : (P : Subgroup G) →* G ⧸ N := (QuotientGroup.mk' N).comp (P : Subgroup G).subtype
    have hker : f.ker = N.subgroupOf (P : Subgroup G) := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
      rfl
    have hrange : f.range = (P : Subgroup G).map (QuotientGroup.mk' N) := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have h1 := f.ker.card_mul_index
    rw [Subgroup.index_ker, hrange, hker,
      Nat.card_congr (subgroupOfEquivOfLe hNP).toEquiv, mul_comm] at h1
    exact h1
  · have hP' : IsPGroup p ((P : Subgroup G).map (QuotientGroup.mk' N)) := P.isPGroup.map _
    refine ⟨⟨_, hP', fun {Qb} hQb hle => ?_⟩, rfl⟩
    set Q := Qb.comap (QuotientGroup.mk' N) with hQ
    have hPQ : (P : Subgroup G) ≤ Q := fun x hx => hle (mem_map_of_mem _ hx)
    have hQp : IsPGroup p Q := by
      refine hQb.comap_of_ker_isPGroup (QuotientGroup.mk' N) ?_
      rw [QuotientGroup.ker_mk']; exact hN
    have := sylow_max P hQp hPQ
    rw [← this, hQ, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]

/-! ### Exercise 14 -/

/-- `x.grp.sylow.sylow-subgroups.14.solution` -/
theorem ex14 :
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal],
      ¬ p ∣ N.index →
      (∀ g : G, (∃ k, orderOf g = p ^ k) → g ∈ N) ∧
      (∀ Q : Subgroup G, (∃ P : Sylow p G, (P : Subgroup G) = Q) ↔
        (∃ R : Sylow p N, (R : Subgroup N).map N.subtype = Q)) ∧
      Nat.card (Sylow p N) = Nat.card (Sylow p G)) ∧
    ((alternatingGroup (Fin 4)).index = 2 ∧ Nat.card (Sylow 3 A4) = 4 ∧
      Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4) := by
  have main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal],
      ¬ p ∣ N.index →
      (∀ g : G, (∃ k, orderOf g = p ^ k) → g ∈ N) ∧
      (∀ Q : Subgroup G, (∃ P : Sylow p G, (P : Subgroup G) = Q) ↔
        (∃ R : Sylow p N, (R : Subgroup N).map N.subtype = Q)) ∧
      Nat.card (Sylow p N) = Nat.card (Sylow p G) := by
    intro G _ _ p hp N _ hi
    have helem : ∀ g : G, (∃ k, orderOf g = p ^ k) → g ∈ N := by
      rintro g ⟨k, hk⟩
      have h1 : orderOf (g : G ⧸ N) ∣ p ^ k := hk ▸ orderOf_map_dvd (QuotientGroup.mk' N) g
      have h2 : orderOf (g : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
      have h3 : Nat.Coprime (p ^ k) N.index :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hi)
      have h4 : orderOf (g : G ⧸ N) = 1 := Nat.eq_one_of_dvd_coprimes h3 h1 h2
      rwa [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h4
    have hsub : ∀ Q : Subgroup G, IsPGroup p Q → Q ≤ N := fun Q hQ x hx =>
      helem x (orderOf_of_mem_pGroup hQ hx)
    have down : ∀ P : Sylow p G, ∃ R : Sylow p N,
        (R : Subgroup N).map N.subtype = (P : Subgroup G) := by
      intro P
      refine ⟨P.subtype (hsub _ P.isPGroup), ?_⟩
      rw [Sylow.coe_subtype, subgroupOf_map_subtype, inf_eq_left.mpr (hsub _ P.isPGroup)]
    have up : ∀ R : Sylow p N, ∃ P : Sylow p G,
        (P : Subgroup G) = (R : Subgroup N).map N.subtype := by
      intro R
      have hR : IsPGroup p ((R : Subgroup N).map N.subtype) := R.isPGroup.map _
      obtain ⟨P, hP⟩ := hR.exists_le_sylow
      obtain ⟨R', hR'⟩ := down P
      have hle : (R : Subgroup N) ≤ (R' : Subgroup N) := by
        rw [← map_le_map_iff_of_injective N.subtype_injective, hR']; exact hP
      have := sylow_max R R'.isPGroup hle
      exact ⟨P, by rw [← hR', this]⟩
    refine ⟨helem, fun Q => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨P, rfl⟩
      exact down P
    · rintro ⟨R, rfl⟩
      exact up R
    · choose f hf using up
      refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
      · intro R S h
        apply Sylow.ext
        apply map_injective N.subtype_injective
        rw [← hf R, ← hf S, h]
      · intro P
        obtain ⟨R, hR⟩ := down P
        exact ⟨R, Sylow.ext ((hf R).trans hR)⟩
  have hi : (alternatingGroup (Fin 4)).index = 2 := alternatingGroup.index_eq_two
  have h4 : Nat.card (Sylow 3 A4) = 4 := by
    have h := card_order_p (G := A4) (p := 3) (by rw [card_A4]; norm_num)
      (by rw [card_A4]; norm_num)
    have h8 : Fintype.card {x : A4 // x ^ 3 = 1 ∧ x ≠ 1} = 8 := by decide
    have e : {g : A4 // orderOf g = 3} ≃ {x : A4 // x ^ 3 = 1 ∧ x ≠ 1} :=
      Equiv.subtypeEquivRight (fun x => orderOf_eq_prime_iff)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, h8] at h
    omega
  refine ⟨main, hi, h4, ?_⟩
  have := (main (Equiv.Perm (Fin 4)) 3 (alternatingGroup (Fin 4)) (by rw [hi]; norm_num)).2.2
  rw [← this]; exact h4

/-! ### Exercise 15 -/

/-- `x.grp.sylow.sylow-subgroups.15.solution` -/
theorem ex15 :
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      (⋃ P : Sylow p G, ((P : Subgroup G) : Set G)) = {g : G | ∃ k, orderOf g = p ^ k} ∧
      ((∃ H : Subgroup G, (H : Set G) = {g : G | ∃ k, orderOf g = p ^ k}) ↔
        Nat.card (Sylow p G) = 1)) ∧
    (Nat.card {g : S3 // ∃ k, orderOf g = 2 ^ k} = 4 ∧
      (∀ g : S3, (∃ k, orderOf g = 2 ^ k) ↔ g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨
        g = Equiv.swap 1 2) ∧
      (¬ ∃ H : Subgroup S3, (H : Set S3) = {g : S3 | ∃ k, orderOf g = 2 ^ k}) ∧
      Nat.card (Sylow 2 S3) = 3) := by
  have main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      (⋃ P : Sylow p G, ((P : Subgroup G) : Set G)) = {g : G | ∃ k, orderOf g = p ^ k} ∧
      ((∃ H : Subgroup G, (H : Set G) = {g : G | ∃ k, orderOf g = p ^ k}) ↔
        Nat.card (Sylow p G) = 1) := by
    intro G _ _ p hp
    have hu : (⋃ P : Sylow p G, ((P : Subgroup G) : Set G)) = {g : G | ∃ k, orderOf g = p ^ k} := by
      ext g
      simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_setOf_eq]
      constructor
      · rintro ⟨P, hP⟩
        exact orderOf_of_mem_pGroup P.isPGroup hP
      · rintro ⟨k, hk⟩
        obtain ⟨P, hP⟩ := (zpowers_isPGroup hk).exists_le_sylow
        exact ⟨P, hP (mem_zpowers g)⟩
    refine ⟨hu, ?_, ?_⟩
    · rintro ⟨E, hE⟩
      have hEp : IsPGroup p E := by
        rw [IsPGroup.iff_orderOf]
        intro x
        have : (x : G) ∈ (E : Set G) := x.2
        rw [hE] at this
        obtain ⟨k, hk⟩ := this
        exact ⟨k, by rwa [Subgroup.orderOf_coe] at hk⟩
      have hPE : ∀ P : Sylow p G, (P : Subgroup G) = E := by
        intro P
        have : (P : Subgroup G) ≤ E := by
          intro x hx
          show x ∈ (E : Set G)
          rw [hE]
          exact orderOf_of_mem_pGroup P.isPGroup hx
        exact (sylow_max P hEp this).symm
      have : Subsingleton (Sylow p G) :=
        ⟨fun P Q => Sylow.ext ((hPE P).trans (hPE Q).symm)⟩
      exact Nat.card_eq_one_iff_unique.mpr ⟨this, inferInstance⟩
    · intro h
      obtain ⟨hs, ⟨S⟩⟩ := Nat.card_eq_one_iff_unique.mp h
      refine ⟨S, ?_⟩
      rw [← hu]
      ext g
      simp only [Set.mem_iUnion]
      exact ⟨fun hg => ⟨S, hg⟩, fun ⟨P, hP⟩ => Subsingleton.elim P S ▸ hP⟩
  have hc : ∀ g : S3, (∃ k, orderOf g = 2 ^ k) ↔ g = 1 ∨ g = Equiv.swap 0 1 ∨
      g = Equiv.swap 0 2 ∨ g = Equiv.swap 1 2 := by
    intro g
    have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have h2 : (∃ k, orderOf g = 2 ^ k) ↔ g ^ 2 = 1 := by
      constructor
      · rintro ⟨k, hk⟩
        have hd : 2 ^ k ∣ 6 := hk ▸ h6 ▸ orderOf_dvd_natCard g
        have : k ≤ 1 := by
          by_contra h
          have : 2 ^ 2 ∣ 6 := dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ k)) hd
          omega
        apply orderOf_dvd_iff_pow_eq_one.mp
        rw [hk]
        exact pow_dvd_pow 2 this
      · intro h
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 1)).mp
          (orderOf_dvd_of_pow_eq_one (by simpa using h))
        exact ⟨k, hk⟩
    rw [h2]
    clear h2
    revert g
    decide
  have h4 : Nat.card {g : S3 // ∃ k, orderOf g = 2 ^ k} = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hc), Nat.card_eq_fintype_card]
    decide
  have h3 : Nat.card (Sylow 2 S3) = 3 := by
    have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have h := card_order_p (G := S3) (p := 2) (by rw [h6]; norm_num) (by rw [h6]; norm_num)
    have h8 : Fintype.card {x : S3 // x ^ 2 = 1 ∧ x ≠ 1} = 3 := by decide
    have e : {g : S3 // orderOf g = 2} ≃ {x : S3 // x ^ 2 = 1 ∧ x ≠ 1} :=
      Equiv.subtypeEquivRight (fun x => orderOf_eq_prime_iff)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, h8] at h
    omega
  refine ⟨main, h4, hc, ?_, h3⟩
  intro h
  have := (main S3 2).2.mp h
  omega

/-! ### Exercise 16 -/

/-- `x.grp.sylow.sylow-subgroups.16.solution` -/
theorem ex16 {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    let M : Subgroup G := normalizer ((P : Subgroup G) : Set G)
    (∀ g ∈ M, (∃ k, orderOf g = p ^ k) → g ∈ (P : Subgroup G)) ∧
    ¬ p ∣ ((P : Subgroup G).subgroupOf M).index ∧
    normalizer (M : Set G) = M := by
  intro M
  have hPM : (P : Subgroup G) ≤ M := le_normalizer
  let P' : Sylow p M := P.subtype hPM
  have hn : (P' : Subgroup M).Normal := by
    show ((P : Subgroup G).subgroupOf M).Normal
    exact normal_in_normalizer
  refine ⟨?_, ?_, P.normalizer_normalizer⟩
  · rintro g hg ⟨k, hk⟩
    have : orderOf (⟨g, hg⟩ : M) = p ^ k := by rwa [Subgroup.orderOf_mk]
    exact le_of_normal_sylow P' (zpowers_isPGroup this) (mem_zpowers _)
  · exact P'.not_dvd_index

/-! ### Exercise 17 -/

section dihedral

open DihedralGroup

/-- `C` is a normal `p`-subgroup containing every normal `p`-subgroup. -/
def IsCore (p : ℕ) {G : Type*} [Group G] (C : Subgroup G) : Prop :=
  C.Normal ∧ IsPGroup p C ∧ ∀ N : Subgroup G, N.Normal → IsPGroup p N → N ≤ C

variable {k : ℕ} [NeZero k]

/-- In the rotations of `D_k`, those whose order divides `d` lie in `⟨r (k/d)⟩`. -/
theorem r_mem_zpowers (d m : ℕ) (hk : k = d * m) (i : ZMod k) (hi : r i ^ d = 1) :
    r i ∈ zpowers (r (m : ZMod k)) := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact NeZero.ne k (by simpa using hk)
  rw [r_pow, one_def] at hi
  have h : i * (d : ZMod k) = 0 := by injection hi
  rw [← ZMod.natCast_zmod_val i, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : d * m ∣ d * i.val := by rw [mul_comm d i.val, ← hk]; exact h
  obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hd) h'
  refine ⟨(c : ℤ), ?_⟩
  show r (m : ZMod k) ^ (c : ℤ) = r i
  rw [zpow_natCast, r_pow, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]

theorem orderOf_r_m (d m : ℕ) (hk : k = d * m) : orderOf (r (m : ZMod k)) = d := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact NeZero.ne k (by simpa using hk)
  rw [← r_one_pow, orderOf_pow_of_dvd hm (by rw [orderOf_r_one, hk]; exact dvd_mul_left m d),
    orderOf_r_one, hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm)]

theorem conj_rot (m : ZMod k) (g : DihedralGroup k) :
    g * r m * g⁻¹ = r m ∨ g * r m * g⁻¹ = (r m)⁻¹ := by
  rcases g with j | j
  · left
    simp only [inv_r, r_mul_r]
    congr 1; ring
  · right
    simp only [inv_sr, sr_mul_r, sr_mul_sr, inv_r]
    congr 1; ring

theorem rot_normal (m : ZMod k) : (zpowers (r m)).Normal := by
  constructor
  intro x hx g
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hx
  rw [← conj_zpow]
  rcases conj_rot m g with h | h <;> rw [h]
  · exact zpow_mem (mem_zpowers _) _
  · exact zpow_mem (inv_mem (mem_zpowers _)) _

/-- A `p`-subgroup of the rotations lies in the subgroup of order `p^a`. -/
theorem rot_le {p : ℕ} [hp : Fact p.Prime] (a m : ℕ) (hk : k = p ^ a * m) (hm : ¬ p ∣ m)
    (N : Subgroup (DihedralGroup k)) (hN : IsPGroup p N) (hrot : ∀ x ∈ N, ∃ i, x = r i) :
    N ≤ zpowers (r (m : ZMod k)) := by
  intro x hx
  obtain ⟨i, rfl⟩ := hrot x hx
  obtain ⟨b, hb⟩ := orderOf_of_mem_pGroup hN hx
  refine r_mem_zpowers (p ^ a) m hk i (orderOf_dvd_iff_pow_eq_one.mp ?_)
  have h1 : orderOf (r i) ∣ p ^ a * m := by
    rw [← hk]
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
  rw [hb] at h1 ⊢
  exact (Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)).dvd_of_dvd_mul_right
    h1

theorem rot_isPGroup {p : ℕ} [Fact p.Prime] (a m : ℕ) (hk : k = p ^ a * m) :
    IsPGroup p (zpowers (r (m : ZMod k))) ∧ Nat.card (zpowers (r (m : ZMod k))) = p ^ a :=
  ⟨zpowers_isPGroup (orderOf_r_m _ _ hk), by rw [Nat.card_zpowers, orderOf_r_m _ _ hk]⟩

theorem core_two (a m : ℕ) (hk : k = 2 ^ a * m) (hm : Odd m) (hm1 : 1 < m) :
    IsCore 2 (zpowers (r (m : ZMod k))) := by
  have hm2 : ¬ 2 ∣ m := hm.not_two_dvd_nat
  refine ⟨rot_normal _, (rot_isPGroup a m hk).1, fun N hNn hN => rot_le a m hk hm2 N hN ?_⟩
  intro x hx
  rcases x with i | i
  · exact ⟨i, rfl⟩
  exfalso
  have h1 := hNn.conj_mem _ hx (r 1)
  have e1 : r 1 * sr i * (r (1 : ZMod k))⁻¹ = sr (i - 2) := by
    simp only [inv_r, r_mul_sr, sr_mul_r]
    congr 1; ring
  rw [e1] at h1
  have h2 := mul_mem hx h1
  rw [sr_mul_sr] at h2
  obtain ⟨b, hb⟩ := orderOf_of_mem_pGroup hN h2
  have h3 : r (i - 2 - i) ^ (2 ^ b) = 1 := by rw [← hb]; exact pow_orderOf_eq_one _
  rw [r_pow, one_def] at h3
  have h4 : (i - 2 - i) * ((2 ^ b : ℕ) : ZMod k) = 0 := by injection h3
  have h5 : ((2 ^ (b + 1) : ℕ) : ZMod k) = 0 := by
    have : ((2 ^ (b + 1) : ℕ) : ZMod k) = -((i - 2 - i) * ((2 ^ b : ℕ) : ZMod k)) := by
      push_cast; ring
    rw [this, h4, neg_zero]
  rw [ZMod.natCast_eq_zero_iff] at h5
  have h6 : m ∣ 2 ^ (b + 1) := dvd_trans (hk ▸ dvd_mul_left m _) h5
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h6
  cases c with
  | zero => rw [pow_zero] at hc; omega
  | succ c => exact hm2 (hc ▸ dvd_pow_self 2 (Nat.succ_ne_zero c))

theorem core_two_one (a : ℕ) (hk : k = 2 ^ a) : IsCore 2 (⊤ : Subgroup (DihedralGroup k)) := by
  refine ⟨inferInstance, ?_, fun N _ _ => le_top⟩
  have h : IsPGroup 2 (DihedralGroup k) :=
    IsPGroup.of_card (n := a + 1) (by rw [DihedralGroup.nat_card, hk, pow_succ'])
  exact h.to_subgroup _

theorem core_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a m : ℕ) (hk : k = p ^ a * m)
    (hm : ¬ p ∣ m) :
    IsCore p (zpowers (r (m : ZMod k))) ∧
    Nat.card (Sylow p (DihedralGroup k)) = 1 ∧
    ∃ S : Sylow p (DihedralGroup k), (S : Subgroup (DihedralGroup k)) = zpowers (r (m : ZMod k)) := by
  have hle : ∀ N : Subgroup (DihedralGroup k), IsPGroup p N → N ≤ zpowers (r (m : ZMod k)) := by
    intro N hN
    refine rot_le a m hk hm N hN ?_
    intro x hx
    rcases x with i | i
    · exact ⟨i, rfl⟩
    exfalso
    obtain ⟨b, hb⟩ := orderOf_of_mem_pGroup hN hx
    rw [orderOf_sr] at hb
    have : p ∣ 2 := by
      cases b with
      | zero => simp at hb
      | succ b => rw [hb]; exact dvd_pow_self p (Nat.succ_ne_zero b)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have hC := (rot_isPGroup (p := p) a m hk).1
  have hS : ∀ S : Sylow p (DihedralGroup k),
      (S : Subgroup (DihedralGroup k)) = zpowers (r (m : ZMod k)) := fun S =>
    (sylow_max S hC (hle _ S.isPGroup)).symm
  obtain ⟨S⟩ : Nonempty (Sylow p (DihedralGroup k)) := inferInstance
  refine ⟨⟨rot_normal _, hC, fun N _ hN => hle N hN⟩, ?_, S, hS S⟩
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun P Q => Sylow.ext ((hS P).trans (hS Q).symm)⟩, inferInstance⟩

/-- For `p = 2`, `m > 1`, `a ≥ 1` the core is neither trivial nor Sylow. -/
theorem core_two_not (a m : ℕ) (hk : k = 2 ^ a * m) (hm : Odd m) (ha : 1 ≤ a) :
    zpowers (r (m : ZMod k)) ≠ ⊥ ∧
    ¬ ∃ S : Sylow 2 (DihedralGroup k), (S : Subgroup (DihedralGroup k)) =
      zpowers (r (m : ZMod k)) := by
  have hc := (rot_isPGroup (p := 2) a m hk).2
  constructor
  · intro h
    rw [h, Subgroup.card_bot] at hc
    exact (Nat.one_lt_two_pow (by omega)).ne hc
  · rintro ⟨S, hS⟩
    have h1 : 2 ^ (a + 1) ∣ Nat.card (DihedralGroup k) := by
      rw [DihedralGroup.nat_card, pow_succ', hk]
      exact Nat.mul_dvd_mul_left 2 (dvd_mul_right _ _)
    have h2 := S.pow_dvd_card_of_pow_dvd_card h1
    rw [hS, hc] at h2
    have := Nat.le_of_dvd (Nat.two_pow_pos a) h2
    rw [pow_succ] at this
    have := Nat.two_pow_pos a
    omega

end dihedral

open DihedralGroup in
/-- `x.grp.sylow.sylow-subgroups.17.solution` -/
theorem ex17 :
    -- (a)
    (IsCore 2 (⊥ : Subgroup (DihedralGroup 3)) ∧
      IsCore 2 (⊤ : Subgroup (DihedralGroup 4)) ∧
      IsCore 2 (⊥ : Subgroup (DihedralGroup 5)) ∧
      IsCore 2 (zpowers (r 3 : DihedralGroup 6)) ∧
      Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
      (⨅ S : Sylow 2 (DihedralGroup 6), (S : Subgroup (DihedralGroup 6))) = zpowers (r 3)) ∧
    -- (b), (c)
    (∀ (k a m : ℕ) [NeZero k], k = 2 ^ a * m → Odd m →
      (m = 1 → IsCore 2 (⊤ : Subgroup (DihedralGroup k))) ∧
      (1 < m → IsCore 2 (zpowers (r (m : ZMod k))) ∧
        Nat.card (zpowers (r (m : ZMod k))) = 2 ^ a) ∧
      (1 < m → a = 0 → zpowers (r (m : ZMod k)) = ⊥)) ∧
    -- odd primes, and the case where the 2-core is neither trivial nor Sylow
    (∀ (k p b n : ℕ) [NeZero k] [Fact p.Prime], p ≠ 2 → k = p ^ b * n → ¬ p ∣ n →
      IsCore p (zpowers (r (n : ZMod k))) ∧ Nat.card (zpowers (r (n : ZMod k))) = p ^ b ∧
      Nat.card (Sylow p (DihedralGroup k)) = 1 ∧
      ∃ S : Sylow p (DihedralGroup k), (S : Subgroup (DihedralGroup k)) =
        zpowers (r (n : ZMod k))) ∧
    (∀ (k a m : ℕ) [NeZero k], k = 2 ^ a * m → Odd m → 1 < m → 1 ≤ a →
      zpowers (r (m : ZMod k)) ≠ ⊥ ∧
      ¬ ∃ S : Sylow 2 (DihedralGroup k), (S : Subgroup (DihedralGroup k)) =
        zpowers (r (m : ZMod k))) := by
  have gen : ∀ (k a m : ℕ) [NeZero k], k = 2 ^ a * m → Odd m →
      (m = 1 → IsCore 2 (⊤ : Subgroup (DihedralGroup k))) ∧
      (1 < m → IsCore 2 (zpowers (r (m : ZMod k))) ∧
        Nat.card (zpowers (r (m : ZMod k))) = 2 ^ a) ∧
      (1 < m → a = 0 → zpowers (r (m : ZMod k)) = ⊥) := by
    intro k a m _ hk hm
    refine ⟨fun h => core_two_one a (by rw [hk, h, mul_one]),
      fun h => ⟨core_two a m hk hm h, (rot_isPGroup a m hk).2⟩, fun _ ha => ?_⟩
    apply Subgroup.card_eq_one.mp
    rw [(rot_isPGroup (p := 2) a m hk).2, ha, pow_zero]
  have h3 : IsCore 2 (⊥ : Subgroup (DihedralGroup 3)) := by
    have h := ((gen 3 0 3 rfl (by decide)).2.1 (by norm_num)).1
    rwa [(gen 3 0 3 rfl (by decide)).2.2 (by norm_num) rfl] at h
  have h5 : IsCore 2 (⊥ : Subgroup (DihedralGroup 5)) := by
    have h := ((gen 5 0 5 rfl (by decide)).2.1 (by norm_num)).1
    rwa [(gen 5 0 5 rfl (by decide)).2.2 (by norm_num) rfl] at h
  have h4 := (gen 4 2 1 rfl (by decide)).1 rfl
  have h6 : IsCore 2 (zpowers (r 3 : DihedralGroup 6)) :=
    ((gen 6 1 3 rfl (by decide)).2.1 (by norm_num)).1
  -- the three Sylow 2-subgroups of D_6
  have hn6 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
      (⨅ S : Sylow 2 (DihedralGroup 6), (S : Subgroup (DihedralGroup 6))) = zpowers (r 3) := by
    have hcard : Nat.card (DihedralGroup 6) = 2 ^ 2 * 3 := by rw [DihedralGroup.nat_card]; rfl
    have hS4 : ∀ S : Sylow 2 (DihedralGroup 6), Nat.card (S : Subgroup (DihedralGroup 6)) = 4 := by
      intro S
      have h1 : 2 ^ 2 ∣ Nat.card (S : Subgroup (DihedralGroup 6)) :=
        S.pow_dvd_card_of_pow_dvd_card (by rw [hcard]; exact dvd_mul_right _ _)
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup
      have h2 : 2 ^ n ∣ 2 ^ 2 * 3 := hn ▸ hcard ▸ Subgroup.card_subgroup_dvd_card _
      have h3 : 2 ^ n ∣ 2 ^ 2 :=
        (Nat.Coprime.pow_left n (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_right h2
      rw [hn] at h1 ⊢
      exact Nat.dvd_antisymm h3 h1
    have hCle : ∀ S : Sylow 2 (DihedralGroup 6), zpowers (r 3) ≤ (S : Subgroup (DihedralGroup 6)) := by
      intro S
      have : (zpowers (r 3 : DihedralGroup 6)).Normal := h6.1
      obtain ⟨T, hT⟩ := h6.2.1.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (DihedralGroup 6) T S
      intro x hx
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      apply hT
      have := h6.1.conj_mem x hx g⁻¹
      simpa [MulAut.smul_def, MulAut.conj_apply] using this
    have hex : ∀ i : ZMod 6, ∃ S : Sylow 2 (DihedralGroup 6),
        sr i ∈ (S : Subgroup (DihedralGroup 6)) := by
      intro i
      have : IsPGroup 2 (zpowers (sr i : DihedralGroup 6)) :=
        zpowers_isPGroup (k := 1) (by rw [orderOf_sr, pow_one])
      obtain ⟨S, hS⟩ := this.exists_le_sylow
      exact ⟨S, hS (mem_zpowers _)⟩
    choose T hT using hex
    have h3mem : ∀ S : Sylow 2 (DihedralGroup 6), r 3 ∈ (S : Subgroup (DihedralGroup 6)) :=
      fun S => hCle S (mem_zpowers _)
    have hne : ∀ i j : ZMod 6, j - i ≠ 0 → j - i ≠ 3 → T i ≠ T j := by
      intro i j h0 h1 h
      have hj : sr j ∈ (T i : Subgroup (DihedralGroup 6)) := h ▸ hT j
      have hm := mul_mem (hT i) hj
      rw [sr_mul_sr] at hm
      obtain ⟨b, hb⟩ := orderOf_of_mem_pGroup (T i).isPGroup hm
      have h4 : orderOf (r (j - i) : DihedralGroup 6) ∣ 4 := by
        have := orderOf_dvd_natCard (⟨_, hm⟩ : (T i : Subgroup (DihedralGroup 6)))
        rwa [Subgroup.orderOf_mk, hS4] at this
      have h6' : orderOf (r (j - i) : DihedralGroup 6) ∣ 6 := by
        refine orderOf_dvd_iff_pow_eq_one.mpr ?_
        rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
      have h2 : (r (j - i) : DihedralGroup 6) ^ 2 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd h4 h6')
      have key : ∀ d : ZMod 6, (r d : DihedralGroup 6) ^ 2 = 1 → d = 0 ∨ d = 3 := by decide
      rcases key _ h2 with h | h
      · exact h0 h
      · exact h1 h
    have hsurj : ∀ S : Sylow 2 (DihedralGroup 6), S = T 0 ∨ S = T 1 ∨ S = T 2 := by
      intro S
      -- `S` has order 4 and the rotations in it have order dividing 2, so it has a reflection
      have hrefl : ∃ i : ZMod 6, sr i ∈ (S : Subgroup (DihedralGroup 6)) := by
        by_contra h
        have hle : (S : Subgroup (DihedralGroup 6)) ≤ zpowers (r 3) := by
          have := rot_le (k := 6) (p := 2) 1 3 rfl (by norm_num) S S.isPGroup (by
            intro x hx
            rcases x with i | i
            · exact ⟨i, rfl⟩
            · exact (h ⟨i, hx⟩).elim)
          exact this
        have h1 := Subgroup.card_le_of_le hle
        have h2 : Nat.card (zpowers (r 3 : DihedralGroup 6)) = 2 ^ 1 :=
          (rot_isPGroup (k := 6) (p := 2) 1 3 rfl).2
        rw [hS4, h2] at h1
        omega
      obtain ⟨i, hi⟩ := hrefl
      have hi3 : sr (i + 3) ∈ (S : Subgroup (DihedralGroup 6)) := by
        have := mul_mem hi (h3mem S)
        rwa [sr_mul_r] at this
      have huniq : ∀ j : ZMod 6, sr j ∈ (S : Subgroup (DihedralGroup 6)) → S = T j := by
        intro j hj
        have hgen : ∀ U : Sylow 2 (DihedralGroup 6), sr j ∈ (U : Subgroup (DihedralGroup 6)) →
            (U : Subgroup (DihedralGroup 6)) = closure {r 3, sr j} := by
          intro U hU
          have hle : closure {r 3, sr j} ≤ (U : Subgroup (DihedralGroup 6)) := by
            rw [closure_le]
            rintro x (rfl | rfl)
            · exact h3mem U
            · exact hU
          refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
          rw [hS4]
          have hsub : ({1, r 3, sr j, sr (j + 3)} : Finset (DihedralGroup 6)) ⊆
              (Set.toFinite (closure {r 3, sr j} : Set (DihedralGroup 6))).toFinset := by
            intro x hx
            rw [Set.Finite.mem_toFinset, SetLike.mem_coe]
            have a : (r 3 : DihedralGroup 6) ∈ closure {r 3, sr j} := subset_closure (Or.inl rfl)
            have b : (sr j : DihedralGroup 6) ∈ closure {r 3, sr j} := subset_closure (Or.inr rfl)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact one_mem _
            · exact a
            · exact b
            · rw [← sr_mul_r]; exact mul_mem b a
          have hc : ∀ j : ZMod 6,
              ({1, r 3, sr j, sr (j + 3)} : Finset (DihedralGroup 6)).card = 4 := by decide
          have := Finset.card_le_card hsub
          rw [hc, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Nat.card_coe_set_eq] at this
          exact this
        exact Sylow.ext ((hgen S hj).trans (hgen (T j) (hT j)).symm)
      have hcases : ∀ i : ZMod 6, (i = 0 ∨ i = 1 ∨ i = 2) ∨
          (i + 3 = 0 ∨ i + 3 = 1 ∨ i + 3 = 2) := by decide
      rcases hcases i with (h | h | h) | (h | h | h)
      · exact Or.inl (h ▸ huniq i hi)
      · exact Or.inr (Or.inl (h ▸ huniq i hi))
      · exact Or.inr (Or.inr (h ▸ huniq i hi))
      · exact Or.inl (h ▸ huniq _ hi3)
      · exact Or.inr (Or.inl (h ▸ huniq _ hi3))
      · exact Or.inr (Or.inr (h ▸ huniq _ hi3))
    constructor
    · have h01 := hne 0 1 (by decide) (by decide)
      have h02 := hne 0 2 (by decide) (by decide)
      have h12 := hne 1 2 (by decide) (by decide)
      classical
      have := Fintype.ofFinite (Sylow 2 (DihedralGroup 6))
      have hu : (Finset.univ : Finset (Sylow 2 (DihedralGroup 6))) = {T 0, T 1, T 2} := by
        ext S
        simpa using hsurj S
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hu,
        Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair h12]
    · refine le_antisymm ?_ (le_iInf hCle)
      refine h6.2.2 _ ⟨fun x hx g => ?_⟩ ?_
      · rw [Subgroup.mem_iInf] at hx ⊢
        intro S
        have := hx (g⁻¹ • S)
        rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
        simpa [MulAut.smul_def, MulAut.conj_apply] using this
      · exact (T 0).isPGroup.to_le (iInf_le _ _)
  refine ⟨⟨h3, h4, h5, h6, hn6.1, hn6.2⟩, gen, ?_, ?_⟩
  · intro k p b n _ _ hp2 hk hn
    have h := core_odd hp2 b n hk hn
    exact ⟨h.1, (rot_isPGroup b n hk).2, h.2.1, h.2.2⟩
  · intro k a m _ hk hm _ ha
    exact core_two_not a m hk hm ha

end Arche.Lessons.Sol.L5.C15
