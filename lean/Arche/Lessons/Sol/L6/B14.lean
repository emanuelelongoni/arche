import Mathlib

/-! Witnesses of false claims in the cluster `grp.nilpotent`. -/

namespace Arche.Lessons.Sol.L6.B14

open Subgroup
open scoped commutatorElement IsMulCommutative

/-! ### Shared lemmas -/

/-- In a finite group the subgroups are the finsets that contain `1` and are closed
under multiplication. -/
theorem card_subgroup_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup G) =
      (Finset.univ.filter fun S : Finset G => 1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S).card := by
  classical
  have key : ∀ S : Finset G, (1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      ∃ H : Subgroup G, ∀ x, x ∈ H ↔ x ∈ S := by
    intro S hS
    let M : Submonoid G :=
      { carrier := S
        mul_mem' := fun ha hb => hS.2 _ ha _ hb
        one_mem' := hS.1 }
    refine ⟨{ M with inv_mem' := fun {x} hx => ?_ }, fun x => Iff.rfl⟩
    have h1 : x ^ (orderOf x - 1) ∈ M := pow_mem (show x ∈ M from hx) _
    have h2 : x ^ (orderOf x - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rwa [h2] at h1
  let f : Subgroup G → {S : Finset G // 1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S} := fun H =>
    ⟨Finset.univ.filter (· ∈ H), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨H.one_mem, fun a ha b hb => H.mul_mem ha hb⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro H K h
      ext x
      have := Finset.ext_iff.mp (congrArg Subtype.val h) x
      simpa [f] using this
    · rintro ⟨S, hS⟩
      obtain ⟨H, hH⟩ := key S hS
      refine ⟨H, Subtype.ext ?_⟩
      ext x
      simp [f, hH]
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a finite `2`-group a maximal subgroup contains all squares and all commutators. -/
theorem coatom_two {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) (M : Subgroup G)
    (hM : IsCoatom M) : (∀ x : G, x ^ 2 ∈ M) ∧ commutator G ≤ M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  have : M.Normal := NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have htop : ∀ q : G ⧸ M, q ≠ 1 → zpowers q = ⊤ := by
    intro q hq
    have h1 : M < (zpowers q).comap (QuotientGroup.mk' M) := by
      refine lt_of_le_of_ne ?_ ?_
      · intro m hm
        have : (QuotientGroup.mk' M) m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
        rw [mem_comap, this]; exact one_mem _
      · intro h
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
        have : g ∈ (zpowers (QuotientGroup.mk' M g)).comap (QuotientGroup.mk' M) :=
          mem_zpowers _
        rw [← h] at this
        exact hq ((QuotientGroup.eq_one_iff g).mpr this)
    have h2 := hM.2 _ h1
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
    have : g ∈ (zpowers q).comap (QuotientGroup.mk' M) := by rw [h2]; trivial
    exact this
  have hsq : ∀ q : G ⧸ M, q ^ 2 = 1 := by
    intro q
    by_cases hq : q = 1
    · simp [hq]
    by_contra h2
    have hmem : q ∈ zpowers (q ^ 2) := by rw [htop _ h2]; trivial
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (hG.to_quotient M) q
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hq (orderOf_eq_one_iff.mp (by simpa using hk))
    have hle : orderOf q ∣ orderOf (q ^ 2) := orderOf_dvd_of_mem_zpowers hmem
    have h3 : (q ^ 2) ^ (2 ^ (k - 1)) = 1 := by
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), ← hk,
        pow_orderOf_eq_one]
    have h4 : orderOf q ∣ 2 ^ (k - 1) := hle.trans (orderOf_dvd_of_pow_eq_one h3)
    rw [hk, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h4
    omega
  refine ⟨fun x => ?_, ?_⟩
  · exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow]; exact hsq _)
  · rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    apply (QuotientGroup.eq_one_iff _).mp
    have hc : ∀ x y : G ⧸ M, x * y = y * x := by
      intro x y
      by_cases hx : x = 1
      · simp [hx]
      have : y ∈ zpowers x := by rw [htop x hx]; trivial
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp this
      exact (Commute.self_zpow x n).eq
    show (QuotientGroup.mk' M) ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hc _ _

theorem sq_mem_frattini {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) (x : G) :
    x ^ 2 ∈ frattini G := by
  unfold frattini Order.radical
  simp only [mem_iInf]
  intro M hM
  exact (coatom_two hG M hM).1 x

theorem commutator_le_frattini {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    commutator G ≤ frattini G := by
  intro x hx
  unfold frattini Order.radical
  simp only [mem_iInf]
  intro M hM
  exact (coatom_two hG M hM).2 hx

/-! ### Subgroups of a direct product -/

abbrev C2 := Multiplicative (ZMod 2)

/-- The diagonal of `C₂ × C₂`. -/
def diagonal : Subgroup (C2 × C2) where
  carrier := {x | x.1 = x.2}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at *
    rw [ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv] at *
    rw [ha]

/-- grp.nilpotent.false-subgroup-of-product-is-product.witness -/
theorem subgroup_of_product :
    (∀ x : C2 × C2, x ∈ diagonal ↔ x = (1, 1) ∨
        x = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)) ∧
    diagonal ⊓ (⊤ : Subgroup C2).prod (⊥ : Subgroup C2) = ⊥ ∧
    diagonal ⊓ (⊥ : Subgroup C2).prod (⊤ : Subgroup C2) = ⊥ ∧
    (¬ ∃ A B : Subgroup C2, diagonal = A.prod B) ∧
    Nat.card (Subgroup (C2 × C2)) = 5 ∧
    Nat.card (Subgroup C2) * Nat.card (Subgroup C2) = 4 ∧
    (orderOf (Multiplicative.ofAdd 1 : C2) = 2 ∧ ¬ Nat.Coprime 2 2) ∧
    (∀ n : ℤ, ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C2 × C2) ^ n ≠
        (Multiplicative.ofAdd 1, 1)) ∧
    ¬ (∀ (P Q : Type) [Group P] [Group Q] (H : Subgroup (P × Q)),
        ∃ (A : Subgroup P) (B : Subgroup Q), H = A.prod B) := by
  have hmem : ∀ x : C2 × C2, x ∈ diagonal ↔ x.1 = x.2 := fun _ => Iff.rfl
  have hnot : ¬ ∃ A B : Subgroup C2, diagonal = A.prod B := by
    rintro ⟨A, B, h⟩
    have h1 : ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C2 × C2) ∈ A.prod B := by
      rw [← h, hmem]
    have h2 : ((Multiplicative.ofAdd 1, 1) : C2 × C2) ∈ A.prod B :=
      mem_prod.mpr ⟨(mem_prod.mp h1).1, one_mem _⟩
    rw [← h, hmem] at h2
    exact absurd h2 (by decide)
  refine ⟨?_, ?_, ?_, hnot, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hmem]
    revert x
    decide
  · rw [eq_bot_iff]
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    have h1' : a = b := h1
    have h2' : b = 1 := by simpa [mem_prod] using h2
    rw [mem_bot, h1', h2']; rfl
  · rw [eq_bot_iff]
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    have h1' : a = b := h1
    have h2' : a = 1 := by simpa [mem_prod] using h2
    rw [mem_bot, ← h1', h2']; rfl
  · rw [card_subgroup_eq]; decide
  · rw [card_subgroup_eq]; decide
  · exact ⟨orderOf_eq_prime (by decide) (by decide), by decide⟩
  · intro n h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.pow_fst, Prod.pow_snd] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · intro h
    exact hnot (h C2 C2 diagonal)

/-! ### A non-normal subgroup of `D₄` -/

open DihedralGroup in
/-- grp.nilpotent.false-subgroups-of-nilpotent-normal.witness -/
theorem subgroups_of_nilpotent_normal :
    Group.IsNilpotent (DihedralGroup 4) ∧
    (∀ _ : Group.IsNilpotent (DihedralGroup 4), Group.nilpotencyClass (DihedralGroup 4) = 2) ∧
    (r 1)⁻¹ * sr 0 * r 1 = (r 1) ^ 2 * (sr 0 : DihedralGroup 4) ∧
    (r 1) ^ 2 * (sr 0 : DihedralGroup 4) ∉ zpowers (sr 0 : DihedralGroup 4) ∧
    ¬ (zpowers (sr 0 : DihedralGroup 4)).Normal ∧
    zpowers (sr 0 : DihedralGroup 4) ≤ closure {sr 0, (r 1) ^ 2} ∧
    ((zpowers (sr 0 : DihedralGroup 4)).subgroupOf (closure {sr 0, (r 1) ^ 2})).Normal ∧
    (closure {sr 0, (r 1 : DihedralGroup 4) ^ 2}).Normal ∧
    ¬ (∀ (G : Type) [Group G] [Group.IsNilpotent G] (H : Subgroup G), H.Normal) := by
  have hp : IsPGroup 2 (DihedralGroup 4) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent (DihedralGroup 4) := hp.isNilpotent
  have hz : ∀ x : DihedralGroup 4, x ∈ zpowers (sr 0 : DihedralGroup 4) ↔ x = 1 ∨ x = sr 0 := by
    intro x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd n
      · left
        have h2 : (sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1 := by
          rw [zpow_two]; exact sr_mul_self 0
        show (sr 0 : DihedralGroup 4) ^ (k + k) = 1
        rw [← two_mul, zpow_mul, h2, one_zpow]
      · right
        have h2 : (sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1 := by
          rw [zpow_two]; exact sr_mul_self 0
        show (sr 0 : DihedralGroup 4) ^ (2 * k + 1) = sr 0
        rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  have hnm : (r 1) ^ 2 * (sr 0 : DihedralGroup 4) ∉ zpowers (sr 0 : DihedralGroup 4) := by
    rw [hz]; decide
  have hconj : (r 1)⁻¹ * sr 0 * r 1 = (r 1) ^ 2 * (sr 0 : DihedralGroup 4) := by decide
  have hnn : ¬ (zpowers (sr 0 : DihedralGroup 4)).Normal := by
    intro h
    have := h.conj_mem (sr 0) (mem_zpowers _) (r 1)⁻¹
    rw [inv_inv, hconj] at this
    exact hnm this
  -- the Klein four-group `⟨s, r²⟩`
  let V : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = 1 ∨ x = sr 0 ∨ x = r 2 ∨ x = sr 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = sr 0 ∨ a = r 2 ∨ a = sr 2) →
            (b = 1 ∨ b = sr 0 ∨ b = r 2 ∨ b = sr 2) →
            (a * b = 1 ∨ a * b = sr 0 ∨ a * b = r 2 ∨ a * b = sr 2) := by decide
        exact this a b ha hb
      inv_mem' := by
        intro a ha
        have : ∀ a : DihedralGroup 4, (a = 1 ∨ a = sr 0 ∨ a = r 2 ∨ a = sr 2) →
            (a⁻¹ = 1 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 2) := by decide
        exact this a ha }
  have hr : (r 1 : DihedralGroup 4) ^ 2 = r 2 := by decide
  have hV : closure {sr 0, (r 1 : DihedralGroup 4) ^ 2} = V := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hr))
    · intro x hx
      have h1 : (sr 0 : DihedralGroup 4) ∈ closure {sr 0, (r 1 : DihedralGroup 4) ^ 2} :=
        subset_closure (Set.mem_insert _ _)
      have h2 : (r 2 : DihedralGroup 4) ∈ closure {sr 0, (r 1 : DihedralGroup 4) ^ 2} :=
        hr ▸ subset_closure (Set.mem_insert_of_mem _ rfl)
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact h1
      · exact h2
      · have : (sr 2 : DihedralGroup 4) = r 2 * sr 0 := by decide
        rw [this]; exact mul_mem h2 h1
  refine ⟨hnil, fun _ => ?_, hconj, hnm, hnn, ?_, ?_, ?_, ?_⟩
  · have hc : ∀ a b : DihedralGroup 4, ∀ c, (a * b * a⁻¹ * b⁻¹) * c = c * (a * b * a⁻¹ * b⁻¹) := by
      decide
    have h2 : upperCentralSeries (DihedralGroup 4) 2 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_upperCentralSeries_succ_iff]
      intro y
      rw [upperCentralSeries_one, mem_center_iff]
      intro g
      exact (hc x y g).symm
    have hle : Group.nilpotencyClass (DihedralGroup 4) ≤ 2 :=
      upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp h2
    have hgt : ¬ Group.nilpotencyClass (DihedralGroup 4) ≤ 1 := by
      intro h
      have h1 := upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h
      rw [upperCentralSeries_one] at h1
      have : (sr 0 : DihedralGroup 4) ∈ center (DihedralGroup 4) := by rw [h1]; trivial
      rw [mem_center_iff] at this
      exact absurd (this (r 1)) (by decide)
    omega
  · rw [hV, zpowers_le]; exact Or.inr (Or.inl rfl)
  · rw [hV]
    refine ⟨fun n hn g => ?_⟩
    rw [mem_subgroupOf] at hn ⊢
    rw [hz] at hn ⊢
    have key : ∀ g n : DihedralGroup 4, (g = 1 ∨ g = sr 0 ∨ g = r 2 ∨ g = sr 2) →
        (n = 1 ∨ n = sr 0) → (g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = sr 0) := by decide
    exact key g n g.2 hn
  · rw [hV]
    refine ⟨fun n hn g => ?_⟩
    have key : ∀ g n : DihedralGroup 4, (n = 1 ∨ n = sr 0 ∨ n = r 2 ∨ n = sr 2) →
        (g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = sr 0 ∨ g * n * g⁻¹ = r 2 ∨ g * n * g⁻¹ = sr 2) := by
      decide
    exact key g n hn
  · intro h
    exact hnn (h (DihedralGroup 4) _)

/-! ### A supplement of the derived subgroup of `S₃` -/

abbrev S3 := Equiv.Perm (Fin 3)

theorem commutator_S3 : commutator S3 = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, mul_comm]
  · intro x hx
    rw [Equiv.Perm.mem_alternatingGroup] at hx
    have key : ∀ x : S3, Equiv.Perm.sign x = 1 → ∃ a b : S3, a * b * a⁻¹ * b⁻¹ = x := by decide
    obtain ⟨a, b, h⟩ := key x hx
    rw [← h, _root_.commutator_def]
    exact commutator_mem_commutator (mem_top a) (mem_top b)

theorem mem_zpowers_two {G : Type*} [Group G] {t x : G} (ht : t * t = 1) :
    x ∈ zpowers t ↔ x = 1 ∨ x = t := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ht
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd n
    · left
      show t ^ (k + k) = 1
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      show t ^ (2 * k + 1) = t
      rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
  · rintro (rfl | rfl)
    exacts [one_mem _, mem_zpowers _]

/-- grp.nilpotent.false-supplement-of-derived-without-nilpotent.witness -/
theorem supplement_of_derived :
    let H : Subgroup S3 := zpowers (Equiv.swap 0 1)
    commutator S3 = alternatingGroup (Fin 3) ∧
    (∀ g : S3, ∃ h ∈ H, ∃ c ∈ commutator S3, h * c = g) ∧
    H ⊔ commutator S3 = ⊤ ∧
    H ≠ ⊤ ∧
    (⊤ : Subgroup S3).lowerCentralSeries 1 = alternatingGroup (Fin 3) ∧
    ⁅alternatingGroup (Fin 3), (⊤ : Subgroup S3)⁆ = alternatingGroup (Fin 3) ∧
    (⊤ : Subgroup S3).lowerCentralSeries 2 = alternatingGroup (Fin 3) ∧
    normalClosure (H : Set S3) = ⊤ ∧
    (∀ M : Subgroup S3, M.Normal → H ≤ M → M = ⊤) ∧
    ¬ H.IsSubnormal ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H ⊔ commutator G = ⊤ → H = ⊤) := by
  intro H
  have hH : ∀ x : S3, x ∈ H ↔ x = 1 ∨ x = Equiv.swap 0 1 :=
    fun x => mem_zpowers_two (by decide)
  have hmul : ∀ g : S3, ∃ h ∈ H, ∃ c ∈ commutator S3, h * c = g := by
    intro g
    rw [commutator_S3]
    have key : ∀ g : S3, ∃ h : S3, (h = 1 ∨ h = Equiv.swap 0 1) ∧
        Equiv.Perm.sign (h⁻¹ * g) = 1 := by decide
    obtain ⟨h, hh, hs⟩ := key g
    exact ⟨h, (hH h).mpr hh, h⁻¹ * g, Equiv.Perm.mem_alternatingGroup.mpr hs,
      mul_inv_cancel_left h g⟩
  have hsup : H ⊔ commutator S3 = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh, c, hc, rfl⟩ := hmul g
    exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hc)
  have hne : H ≠ ⊤ := by
    intro h
    have : (Equiv.swap 1 2 : S3) ∈ H := by rw [h]; trivial
    rw [hH] at this
    exact absurd this (by decide)
  have h1 : (⊤ : Subgroup S3).lowerCentralSeries 1 = alternatingGroup (Fin 3) := by
    rw [← commutator_S3, _root_.commutator_def]
    rfl
  have h3 : ⁅alternatingGroup (Fin 3), (⊤ : Subgroup S3)⁆ = alternatingGroup (Fin 3) := by
    apply le_antisymm
    · rw [commutator_le]
      intro a ha b _
      rw [Equiv.Perm.mem_alternatingGroup] at ha ⊢
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    · intro x hx
      rw [Equiv.Perm.mem_alternatingGroup] at hx
      have key : ∀ x : S3, Equiv.Perm.sign x = 1 →
          ∃ a b : S3, Equiv.Perm.sign a = 1 ∧ a * b * a⁻¹ * b⁻¹ = x := by decide
      obtain ⟨a, b, ha, h⟩ := key x hx
      rw [← h]
      exact commutator_mem_commutator (Equiv.Perm.mem_alternatingGroup.mpr ha) (mem_top b)
  have h2 : (⊤ : Subgroup S3).lowerCentralSeries 2 = alternatingGroup (Fin 3) := by
    have : (⊤ : Subgroup S3).lowerCentralSeries 2 =
        ⁅(⊤ : Subgroup S3).lowerCentralSeries 1, (⊤ : Subgroup S3)⁆ := rfl
    rw [this, h1, h3]
  have hnormal : ∀ M : Subgroup S3, M.Normal → H ≤ M → M = ⊤ := by
    intro M hM hHM
    have ht : (Equiv.swap 0 1 : S3) ∈ M := hHM ((hH _).mpr (Or.inr rfl))
    have ha : (Equiv.swap 1 2 : S3) ∈ M := by
      have := hM.conj_mem _ ht (Equiv.swap 0 2)
      have e : (Equiv.swap 0 2 : S3) * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ =
          Equiv.swap 1 2 := by decide
      rwa [e] at this
    rw [eq_top_iff]
    intro g _
    have key : ∀ g : S3, g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rcases key g with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, ht, ha, mul_mem ht ha, mul_mem ha ht, mul_mem (mul_mem ht ha) ht]
  have hsub : ¬ H.IsSubnormal := by
    have key : ∀ K : Subgroup S3, K.IsSubnormal → H ≤ K → K = ⊤ := by
      intro K hK
      induction hK with
      | top => exact fun _ => rfl
      | step A B hle _ hN ih =>
        intro hHA
        have hB : B = ⊤ := ih (hHA.trans hle)
        subst hB
        have : A.Normal := by
          refine ⟨fun n hn g => ?_⟩
          have := hN.conj_mem ⟨n, mem_top n⟩ (mem_subgroupOf.mpr hn) ⟨g, mem_top g⟩
          exact mem_subgroupOf.mp this
        exact hnormal A this hHA
    intro h
    exact hne (key H h le_rfl)
  refine ⟨commutator_S3, hmul, hsup, hne, h1, h3, h2, ?_, hnormal, hsub, ?_⟩
  · exact hnormal _ inferInstance (fun x hx => subset_normalClosure hx)
  · intro h
    exact hne (h S3 H hsup)

/-! ### Three subgroups without normality -/

abbrev S4 := Equiv.Perm (Fin 4)

/-- The Hall--Witt identity, with `c x y = x⁻¹ y⁻¹ x y` and `x ^ y = y⁻¹ x y`. -/
theorem hall_witt {G : Type*} [Group G] (h k l : G) :
    let c : G → G → G := fun x y => x⁻¹ * y⁻¹ * x * y
    let p : G → G → G := fun x y => y⁻¹ * x * y
    p (c (c l h⁻¹) k) h = (p (c (c h k⁻¹) l) k * p (c (c k l⁻¹) h) l)⁻¹ := by
  intro c p
  simp only [c, p]
  group

theorem commutator_zpowers_two {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    ⁅zpowers a, zpowers b⁆ = zpowers ⁅a, b⁆ := by
  apply le_antisymm
  · rw [commutator_le]
    intro x hx y hy
    rcases (mem_zpowers_two ha).mp hx with rfl | rfl
    · rw [commutatorElement_one_left]; exact one_mem _
    rcases (mem_zpowers_two hb).mp hy with rfl | rfl
    · rw [commutatorElement_one_right]; exact one_mem _
    exact mem_zpowers _
  · rw [zpowers_le]
    exact commutator_mem_commutator (mem_zpowers _) (mem_zpowers _)

/-- The Klein four-group in `S₄`. -/
def V4 : Subgroup S4 where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- grp.nilpotent.false-three-subgroups-without-normality.witness -/
theorem three_subgroups :
    let H : Subgroup S4 := zpowers (Equiv.swap 0 1)
    let K : Subgroup S4 := zpowers (Equiv.swap 0 3 * Equiv.swap 1 2)
    let L : Subgroup S4 := zpowers (Equiv.swap 1 2)
    ⁅H, K⁆ = zpowers (Equiv.swap 0 1 * Equiv.swap 2 3) ∧
    ⁅⁅H, K⁆, L⁆ = K ∧
    ⁅K, L⁆ = ⊥ ∧ ⁅⁅K, L⁆, H⁆ ≤ K ∧
    ⁅L, H⁆ = zpowers (Equiv.swap 0 1 * Equiv.swap 1 2) ∧
    ⁅⁅L, H⁆, K⁆ = V4 ∧ ¬ ⁅⁅L, H⁆, K⁆ ≤ K ∧
    ¬ K.Normal ∧
    K.map (MulAut.conj (Equiv.swap 0 1 : S4)).toMonoidHom =
      zpowers (Equiv.swap 0 2 * Equiv.swap 1 3) ∧
    ¬ (∀ (G : Type) [Group G] (H K L N : Subgroup G),
        ⁅⁅H, K⁆, L⁆ ≤ N → ⁅⁅K, L⁆, H⁆ ≤ N → ⁅⁅L, H⁆, K⁆ ≤ N) := by
  intro H K L
  have h01 : (Equiv.swap 0 1 : S4) * Equiv.swap 0 1 = 1 := by decide
  have h12 : (Equiv.swap 1 2 : S4) * Equiv.swap 1 2 = 1 := by decide
  have hk : (Equiv.swap 0 3 * Equiv.swap 1 2 : S4) * (Equiv.swap 0 3 * Equiv.swap 1 2) = 1 := by
    decide
  have ha : (Equiv.swap 0 1 * Equiv.swap 2 3 : S4) * (Equiv.swap 0 1 * Equiv.swap 2 3) = 1 := by
    decide
  have c1 : ⁅(Equiv.swap 0 1 : S4), (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ =
      Equiv.swap 0 1 * Equiv.swap 2 3 := by decide
  have c2 : ⁅(Equiv.swap 0 1 * Equiv.swap 2 3 : S4), (Equiv.swap 1 2 : S4)⁆ =
      Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
  have c3 : ⁅(Equiv.swap 0 3 * Equiv.swap 1 2 : S4), (Equiv.swap 1 2 : S4)⁆ = 1 := by decide
  have eHK : ⁅H, K⁆ = zpowers (Equiv.swap 0 1 * Equiv.swap 2 3) := by
    simp only [H, K]; rw [commutator_zpowers_two h01 hk, c1]
  have eHKL : ⁅⁅H, K⁆, L⁆ = K := by
    rw [eHK]; simp only [L, K]; rw [commutator_zpowers_two ha h12, c2]
  have eKL : ⁅K, L⁆ = ⊥ := by
    simp only [K, L]; rw [commutator_zpowers_two hk h12, c3, zpowers_one_eq_bot]
  have eKLH : ⁅⁅K, L⁆, H⁆ ≤ K := by
    rw [eKL, commutator_bot_left]; exact bot_le
  -- the subgroup of three-cycles
  let t : S4 := Equiv.swap 0 1 * Equiv.swap 1 2
  have ht3 : t ^ 3 = 1 := by decide
  have htmem : ∀ x : S4, x ∈ zpowers t ↔ x = 1 ∨ x = t ∨ x = t ^ 2 := by
    intro x
    constructor
    · rintro ⟨n, rfl⟩
      have h3 : t ^ (3 : ℤ) = 1 := by exact_mod_cast ht3
      have e : t ^ n = t ^ (n % 3) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv n 3]
        rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
      show t ^ n = 1 ∨ t ^ n = t ∨ t ^ n = t ^ 2
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [e, h]
      · exact Or.inl (zpow_zero t)
      · exact Or.inr (Or.inl (zpow_one t))
      · exact Or.inr (Or.inr (zpow_natCast t 2))
    · rintro (rfl | rfl | rfl)
      exacts [one_mem _, mem_zpowers _, pow_mem (mem_zpowers _) _]
  have eLH : ⁅L, H⁆ = zpowers t := by
    apply le_antisymm
    · rw [commutator_le]
      intro x hx y hy
      rw [htmem]
      rcases (mem_zpowers_two h12).mp hx with rfl | rfl <;>
        rcases (mem_zpowers_two h01).mp hy with rfl | rfl <;> decide
    · rw [zpowers_le]
      have e : ⁅(Equiv.swap 1 2 : S4), (Equiv.swap 0 1 : S4)⁆ = t := by decide
      rw [← e]
      exact commutator_mem_commutator (mem_zpowers _) (mem_zpowers _)
  have eLHK : ⁅⁅L, H⁆, K⁆ = V4 := by
    rw [eLH]
    apply le_antisymm
    · rw [commutator_le]
      intro x hx y hy
      show ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        ⁅x, y⁆ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ ⁅x, y⁆ = Equiv.swap 0 3 * Equiv.swap 1 2
      rcases (htmem x).mp hx with rfl | rfl | rfl <;>
        rcases (mem_zpowers_two hk).mp hy with rfl | rfl <;> decide
    · have m1 : ⁅t, (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ ∈ ⁅zpowers t, K⁆ :=
        commutator_mem_commutator (mem_zpowers _) (mem_zpowers _)
      have m2 : ⁅t ^ 2, (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ ∈ ⁅zpowers t, K⁆ :=
        commutator_mem_commutator (pow_mem (mem_zpowers _) _) (mem_zpowers _)
      have m3 := mul_mem m1 m2
      have all : ∀ x : S4, x ∈ V4 → x = 1 ∨
          x = ⁅t, (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ ∨
          x = ⁅t ^ 2, (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ ∨
          x = ⁅t, (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ *
            ⁅t ^ 2, (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)⁆ := by
        intro x hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      intro x hx
      rcases all x hx with h | h | h | h <;> rw [h]
      exacts [one_mem _, m1, m2, m3]
  have hnot : ¬ ⁅⁅L, H⁆, K⁆ ≤ K := by
    rw [eLHK]
    intro h
    have : (Equiv.swap 0 1 * Equiv.swap 2 3 : S4) ∈ K := h (Or.inr (Or.inl rfl))
    rw [mem_zpowers_two hk] at this
    exact absurd this (by decide)
  have emap : K.map (MulAut.conj (Equiv.swap 0 1 : S4)).toMonoidHom =
      zpowers (Equiv.swap 0 2 * Equiv.swap 1 3) := by
    simp only [K]
    rw [MonoidHom.map_zpowers]
    congr 1
    decide
  have hnn : ¬ K.Normal := by
    intro h
    have := h.conj_mem _ (mem_zpowers (Equiv.swap 0 3 * Equiv.swap 1 2 : S4)) (Equiv.swap 0 1)
    rw [mem_zpowers_two hk] at this
    exact absurd this (by decide)
  refine ⟨eHK, eHKL, eKL, eKLH, eLH, eLHK, hnot, hnn, emap, ?_⟩
  intro h
  exact hnot (h S4 H K L K eHKL.le eKLH)

/-! ### An automorphism of order 3 of `Q₈` -/

abbrev Q8 := QuaternionGroup 2

open QuaternionGroup in
def tauFun : Q8 → Q8
  | a i => if i = 0 then a 0 else if i = 1 then xa 0 else if i = 2 then a 2 else xa 2
  | xa i => if i = 0 then xa 3 else if i = 1 then a 3 else if i = 2 then xa 1 else a 1

def tau : MulAut Q8 where
  toFun := tauFun
  invFun := fun x => tauFun (tauFun x)
  left_inv := by
    have : ∀ x : Q8, tauFun (tauFun (tauFun x)) = x := by decide
    exact this
  right_inv := by
    have : ∀ x : Q8, tauFun (tauFun (tauFun x)) = x := by decide
    exact this
  map_mul' := by
    have : ∀ x y : Q8, tauFun (x * y) = tauFun x * tauFun y := by decide
    exact this

open QuaternionGroup in
/-- grp.nilpotent.false-trivial-on-centre-coprime.witness -/
theorem trivial_on_centre :
    -- here `i = a 1`, `j = xa 0`, `k = i * j`, `-1 = a 2`
    IsPGroup 2 Q8 ∧ Nat.card Q8 = 8 ∧
    tau (a 1) = xa 0 ∧ tau (xa 0) = a 1 * xa 0 ∧ tau (a 1 * xa 0) = a 1 ∧
    orderOf tau = 3 ∧ tau (a 2) = a 2 ∧
    (∀ z : Q8, z ∈ center Q8 ↔ z = 1 ∨ z = a 2) ∧
    (∀ z ∈ center Q8, tau z = z) ∧ tau ≠ 1 ∧
    (a 1 : Q8)⁻¹ * tau (a 1) ∉ center Q8 ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G → ∀ f : MulAut G, Odd (orderOf f) →
        (∀ z ∈ center G, f z = z) → f = 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card Q8 = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hp : IsPGroup 2 Q8 := IsPGroup.of_card (n := 3) (by rw [hcard]; norm_num)
  have hne : tau ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h (a 1)
    exact absurd this (by decide)
  have h3 : tau ^ 3 = 1 := by
    apply DFunLike.ext
    have : ∀ x : Q8, tauFun (tauFun (tauFun x)) = x := by decide
    exact this
  have hord : orderOf tau = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime h3 hne
  have hZ : ∀ z : Q8, z ∈ center Q8 ↔ z = 1 ∨ z = a 2 := by
    intro z
    rw [mem_center_iff]
    revert z
    decide
  have hfix : ∀ z ∈ center Q8, tau z = z := by
    intro z hz
    rcases (hZ z).mp hz with rfl | rfl
    · exact map_one _
    · decide
  refine ⟨hp, hcard, by decide, by decide, by decide, hord, by decide, hZ, hfix, hne, ?_, ?_⟩
  · rw [hZ]; decide
  · intro h
    exact hne (h Q8 hp tau (by rw [hord]; decide) hfix)

/-! ### Automorphisms that are trivial on the Frattini quotient -/

abbrev C4 := Multiplicative (ZMod 4)

theorem isPGroup_C4 : IsPGroup 2 C4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsPGroup.of_card (n := 2) (by simp)

/-- `{0, 2}` in `C₄`. -/
def N4 : Subgroup C4 where
  carrier := {x | x = 1 ∨ x = Multiplicative.ofAdd 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl <;> decide

theorem mem_N4 (x : C4) : x ∈ N4 ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 := Iff.rfl

theorem N4_index : N4.index = 2 := by
  have h1 : Nat.card N4 * N4.index = Nat.card C4 := N4.card_mul_index
  have h2 : Nat.card N4 = 2 := by
    have : Nat.card N4 = Nat.card {x : C4 // x = 1 ∨ x = Multiplicative.ofAdd 2} := rfl
    rw [this, Nat.card_eq_fintype_card]
    decide
  have h3 : Nat.card C4 = 4 := by simp
  rw [h2, h3] at h1
  omega

theorem frattini_C4 : frattini C4 = N4 := by
  have hco : IsCoatom N4 := by
    refine ⟨?_, fun K hK => index_eq_one.mp ?_⟩
    · intro h
      have := N4_index
      rw [h, index_top] at this
      omega
    · have h1 := index_dvd_of_le hK.le
      rw [N4_index] at h1
      rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
      · exact h
      · exfalso
        have h2 := relIndex_mul_index hK.le
        rw [h, N4_index] at h2
        have h3 : N4.relIndex K = 1 := by omega
        exact hK.not_ge (relIndex_eq_one.mp h3)
  apply le_antisymm (frattini_le_coatom hco)
  intro x hx
  rcases (mem_N4 x).mp hx with rfl | rfl
  · exact one_mem _
  · have : (Multiplicative.ofAdd 2 : C4) = (Multiplicative.ofAdd 1) ^ 2 := by decide
    rw [this]
    exact sq_mem_frattini isPGroup_C4 _

theorem inv_C4_trivial_mod (x : C4) : x⁻¹ * (MulEquiv.inv C4) x ∈ N4 := by
  rw [mem_N4]
  revert x
  decide

/-- grp.nilpotent.false-trivial-on-frattini-quotient.witness -/
theorem trivial_on_frattini :
    (frattini C4 = N4 ∧ (frattini C4).index = 2 ∧
      (∀ (f : MulAut C4) (x : C4), x⁻¹ * f x ∈ frattini C4) ∧
      (MulEquiv.inv C4 : MulAut C4) ≠ 1) ∧
    (commutator (DihedralGroup 4) ≤ frattini (DihedralGroup 4) ∧
      (∀ g x : DihedralGroup 4, x⁻¹ * (MulAut.conj g) x ∈ commutator (DihedralGroup 4) ∧
        x⁻¹ * (MulAut.conj g) x ∈ frattini (DihedralGroup 4)) ∧
      ∃ g : DihedralGroup 4, MulAut.conj g ≠ 1) ∧
    ¬ (∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P], IsPGroup p P →
        ∀ f : MulAut P, (∀ x, x⁻¹ * f x ∈ frattini P) → f = 1) := by
  have h1 : ∀ (f : MulAut C4) (x : C4), x⁻¹ * f x ∈ frattini C4 := by
    intro f x
    rw [frattini_C4, mul_mem_iff_of_index_two N4_index, inv_mem_iff]
    have hfix : f (Multiplicative.ofAdd 2) = Multiplicative.ofAdd 2 := by
      have e : (Multiplicative.ofAdd 2 : C4) = (Multiplicative.ofAdd 1) ^ 2 := by decide
      have key : ∀ y : C4, y ^ 2 = 1 ∨ y ^ 2 = Multiplicative.ofAdd 2 := by decide
      have hne : f (Multiplicative.ofAdd 2) ≠ 1 := by
        intro h
        rw [← map_one f] at h
        exact absurd (f.injective h) (by decide)
      rw [e, map_pow] at hne ⊢
      rw [← e]
      exact (key _).resolve_left hne
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (map_one f)
      · exact Or.inr hfix
    · rintro (h | h)
      · exact Or.inl (f.injective (h.trans (map_one f).symm))
      · exact Or.inr (f.injective (h.trans hfix.symm))
  have hne : (MulEquiv.inv C4 : MulAut C4) ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    exact absurd this (by decide)
  have hD : IsPGroup 2 (DihedralGroup 4) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
  have hDc := commutator_le_frattini hD
  refine ⟨⟨frattini_C4, frattini_C4 ▸ N4_index, h1, hne⟩, ⟨hDc, ?_, ?_⟩, ?_⟩
  · intro g x
    have h : x⁻¹ * (MulAut.conj g) x ∈ commutator (DihedralGroup 4) := by
      have e : x⁻¹ * (MulAut.conj g) x = ⁅x⁻¹, g⁆ := by
        rw [MulAut.conj_apply, commutatorElement_def]; group
      rw [e, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    exact ⟨h, hDc h⟩
  · refine ⟨DihedralGroup.r 1, fun h => ?_⟩
    have := DFunLike.congr_fun h (DihedralGroup.sr 0)
    rw [MulAut.conj_apply] at this
    exact absurd this (by decide)
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hne (h 2 C4 isPGroup_C4 _ (h1 _))

/-! ### Trivial on `N` and on `G/N` -/

/-- An automorphism that is the identity on `N` and on `G/N`, of order prime to `|G|`,
is the identity. -/
theorem eq_one_of_coprime {G : Type*} [Group G] (N : Subgroup G) (f : MulAut G)
    (h1 : ∀ n ∈ N, f n = n) (h2 : ∀ x, x⁻¹ * f x ∈ N)
    (hc : Nat.Coprime (orderOf f) (Nat.card G)) : f = 1 := by
  apply DFunLike.ext
  intro x
  show f x = x
  set z := x⁻¹ * f x with hz
  have hfx : f x = x * z := by rw [hz, mul_inv_cancel_left]
  have hpow : ∀ m : ℕ, (f ^ m) x = x * z ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h1 z (h2 x), hfx, mul_assoc,
        ← pow_succ']
  have hzm : z ^ orderOf f = 1 := by
    have := hpow (orderOf f)
    rw [pow_orderOf_eq_one, MulAut.one_apply] at this
    exact mul_eq_left.mp this.symm
  have hz1 : z = 1 := by
    have hd1 : orderOf z ∣ orderOf f := orderOf_dvd_of_pow_eq_one hzm
    have hd2 : orderOf z ∣ Nat.card G := orderOf_dvd_natCard z
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc hd1 hd2)
  rw [hfx, hz1, mul_one]

abbrev V := Multiplicative (ZMod 2 × ZMod 2)

def shear : MulAut V where
  toFun x := Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2, x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2, x.toAdd.2)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

/-- `C₂ × 0`. -/
def N2 : Subgroup V where
  carrier := {x | x.toAdd.2 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.snd_add] at *
    rw [ha, hb, add_zero]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.snd_neg] at *
    rw [ha, neg_zero]

/-- grp.nilpotent.false-trivial-on-n-and-quotient-is-trivial.witness -/
theorem trivial_on_n_and_quotient :
    let a : MulAut C4 := MulEquiv.inv C4
    let x : C4 := Multiplicative.ofAdd 1
    zpowers x = ⊤ ∧ N4 = zpowers (x ^ 2) ∧
    N4.Normal ∧ (∀ n ∈ N4, a n = n) ∧ (∀ y, y⁻¹ * a y ∈ N4) ∧ N4.index = 2 ∧
    a x = x ^ 3 ∧ a x ≠ x ∧ a x = x * x ^ 2 ∧ x ^ 2 ∈ N4 ∧ x ^ 2 ≠ 1 ∧
    orderOf a = 2 ∧ orderOf (x ^ 2) = 2 ∧
    (N2.Normal ∧ (∀ n ∈ N2, shear n = n) ∧ (∀ y, y⁻¹ * shear y ∈ N2) ∧ shear ≠ 1) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) (f : MulAut G), (∀ n ∈ N, f n = n) →
        (∀ y, y⁻¹ * f y ∈ N) → Nat.Coprime (orderOf f) (Nat.card G) → f = 1) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (f : MulAut G), (∀ n ∈ N, f n = n) →
        (∀ y, y⁻¹ * f y ∈ N) → f = 1) := by
  intro a x
  have hgen : zpowers x = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have key : ∀ y : C4, y = x ^ 0 ∨ y = x ^ 1 ∨ y = x ^ 2 ∨ y = x ^ 3 := by decide
    rcases key y with h | h | h | h <;> rw [h] <;> exact pow_mem (mem_zpowers _) _
  have hN : N4 = zpowers (x ^ 2) := by
    ext y
    rw [mem_zpowers_two (show x ^ 2 * x ^ 2 = 1 by decide), mem_N4]
    revert y
    decide
  have hfix : ∀ n ∈ N4, a n = n := by
    intro n hn
    rcases (mem_N4 n).mp hn with rfl | rfl <;> decide
  have hne : a x ≠ x := by decide
  have ha1 : a ≠ 1 := fun h => hne (by rw [h]; rfl)
  have ha2 : a ^ 2 = 1 := by
    apply DFunLike.ext
    intro y
    show (y⁻¹)⁻¹ = y
    exact inv_inv y
  have hsne : shear ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd (0, 1))
    exact absurd this (by decide)
  have hsfix : ∀ n ∈ N2, shear n = n := by
    intro n hn
    have key : ∀ n : V, n.toAdd.2 = 0 → shear n = n := by unfold shear; decide
    exact key n hn
  have hsq : ∀ y : V, y⁻¹ * shear y ∈ N2 := by
    intro y
    have key : ∀ y : V, (y⁻¹ * shear y).toAdd.2 = 0 := by unfold shear; decide
    exact key y
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hgen, hN, inferInstance, hfix, inv_C4_trivial_mod, N4_index, by decide, hne,
    by decide, Or.inr (by decide), by decide, orderOf_eq_prime ha2 ha1,
    orderOf_eq_prime (by decide) (by decide), ⟨inferInstance, hsfix, hsq, hsne⟩, ?_, ?_⟩
  · intro G _ N f h1 h2 hc
    exact eq_one_of_coprime N f h1 h2 hc
  · intro h
    exact ha1 (h C4 N4 a hfix inv_C4_trivial_mod)

/-! ### Two steps need not give homomorphisms -/

/-- The stability group of `G ≥ N ≥ 1`. -/
def stab {G : Type*} [Group G] (N : Subgroup G) : Subgroup (MulAut G) where
  carrier := {f | (∀ n ∈ N, f n = n) ∧ ∀ g, g⁻¹ * f g ∈ N}
  one_mem' := ⟨fun _ _ => rfl, fun g => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun n hn => by rw [MulAut.mul_apply, hb.1 n hn, ha.1 n hn], fun g => ?_⟩
    have e : g⁻¹ * (a * b) g = (g⁻¹ * a g) * ((a g)⁻¹ * a (b g)) := by
      rw [MulAut.mul_apply]; group
    rw [e]
    refine N.mul_mem (ha.2 g) ?_
    have : (a g)⁻¹ * a (b g) = g⁻¹ * b g := by
      rw [← map_inv, ← map_mul, ha.1 _ (hb.2 g)]
    rw [this]
    exact hb.2 g
  inv_mem' := by
    intro a ha
    have hinv : ∀ n ∈ N, a⁻¹ n = n := by
      intro n hn
      conv_lhs => rw [← ha.1 n hn]
      exact a.symm_apply_apply n
    refine ⟨hinv, fun g => ?_⟩
    have h := ha.2 (a⁻¹ g)
    have e : a (a⁻¹ g) = g := a.apply_symm_apply g
    rw [e] at h
    have := N.inv_mem h
    rwa [mul_inv_rev, inv_inv] at this

theorem displacement {G : Type*} [Group G] (f : MulAut G) (x y : G) :
    f (x * y) * (x * y)⁻¹ = (f x * x⁻¹) * (x * (f y * y⁻¹) * x⁻¹) := by
  rw [map_mul]; group

/-- grp.nilpotent.false-two-steps-are-homomorphisms.witness -/
theorem two_steps :
    let N : Subgroup S3 := alternatingGroup (Fin 3)
    Nat.card N = 3 ∧ center N = ⊤ ∧
    (∀ v ∈ N, MulAut.conj v ∈ stab N) ∧
    (∀ f ∈ stab N, ∃ v ∈ N, f = MulAut.conj v) ∧
    Nat.card (stab N) = 3 ∧
    Nat.card (S3 ⧸ N) = 2 ∧
    (∀ φ : (S3 ⧸ N) →* center N, φ = 1) ∧
    (∀ φ : C2 →* Multiplicative (ZMod 3), φ = 1) ∧
    (∀ (f : MulAut S3) (x y : S3),
        f (x * y) * (x * y)⁻¹ = (f x * x⁻¹) * (x * (f y * y⁻¹) * x⁻¹)) ∧
    (∀ g ∉ N, ∀ v ∈ N, g * v * g⁻¹ = v⁻¹) ∧
    (∀ d : S3 → S3, ((∀ g, d g ∈ N) ∧ (∀ g, ∀ n ∈ N, d (g * n) = d g) ∧
        (∀ x y, d (x * y) = d x * (x * d y * x⁻¹))) ↔
      ∃ v ∈ N, d = fun g => if Equiv.Perm.sign g = 1 then 1 else v) ∧
    IsEmpty (stab N ≃* ((S3 ⧸ N) →* center N)) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
        Nonempty (stab N ≃* ((G ⧸ N) →* center N))) := by
  intro N
  have hNmem : ∀ x : S3, x ∈ N ↔ Equiv.Perm.sign x = 1 := fun x => Equiv.Perm.mem_alternatingGroup
  have hNcard : Nat.card N = 3 := by
    rw [show N = alternatingGroup (Fin 3) from rfl, nat_card_alternatingGroup]
    simp [Nat.factorial]
  have hcen : center N = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_center_iff]
    intro y
    have key : ∀ a b : S3, Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by
      decide
    exact Subtype.ext (key _ _ ((hNmem _).mp y.2) ((hNmem _).mp x.2))
  have hconj : ∀ v ∈ N, MulAut.conj v ∈ stab N := by
    intro v hv
    rw [hNmem] at hv
    refine ⟨fun n hn => ?_, fun g => ?_⟩
    · have key : ∀ v n : S3, Equiv.Perm.sign v = 1 → Equiv.Perm.sign n = 1 →
          v * n * v⁻¹ = n := by decide
      rw [MulAut.conj_apply]
      exact key v n hv ((hNmem n).mp hn)
    · rw [hNmem, MulAut.conj_apply]
      simp [map_mul, hv]
  have hdec : ∀ g : S3, g ∈ N ∨ ∃ n ∈ N, g = Equiv.swap 0 1 * n := by
    intro g
    have key : ∀ g : S3, Equiv.Perm.sign g = 1 ∨
        Equiv.Perm.sign ((Equiv.swap 0 1)⁻¹ * g) = 1 := by decide
    rcases key g with h | h
    · exact Or.inl ((hNmem g).mpr h)
    · exact Or.inr ⟨_, (hNmem _).mpr h, (mul_inv_cancel_left _ _).symm⟩
  have honly : ∀ f ∈ stab N, ∃ v ∈ N, f = MulAut.conj v := by
    intro f hf
    have h2 := hf.2 (Equiv.swap 0 1)
    rw [hNmem] at h2
    have key : ∀ w : S3, Equiv.Perm.sign w = 1 → ∃ v : S3, Equiv.Perm.sign v = 1 ∧
        v * Equiv.swap 0 1 * v⁻¹ = Equiv.swap 0 1 * w := by decide
    obtain ⟨v, hv, e⟩ := key _ h2
    rw [mul_inv_cancel_left] at e
    have hvN : v ∈ N := (hNmem v).mpr hv
    refine ⟨v, hvN, ?_⟩
    have hc := hconj v hvN
    apply DFunLike.ext
    intro g
    rcases hdec g with h | ⟨n, hn, rfl⟩
    · rw [hf.1 g h, hc.1 g h]
    · rw [map_mul, map_mul, hf.1 n hn, hc.1 n hn, MulAut.conj_apply, e]
  have hcard : Nat.card (stab N) = 3 := by
    let F : N → stab N := fun v => ⟨MulAut.conj (v : S3), hconj _ v.2⟩
    have hF : Function.Bijective F := by
      constructor
      · intro v w h
        have h' := DFunLike.congr_fun (congrArg Subtype.val h) (Equiv.swap 0 1)
        have key : ∀ v w : S3, Equiv.Perm.sign v = 1 → Equiv.Perm.sign w = 1 →
            v * Equiv.swap 0 1 * v⁻¹ = w * Equiv.swap 0 1 * w⁻¹ → v = w := by decide
        exact Subtype.ext (key _ _ ((hNmem _).mp v.2) ((hNmem _).mp w.2) h')
      · rintro ⟨f, hf⟩
        obtain ⟨v, hv, e⟩ := honly f hf
        exact ⟨⟨v, hv⟩, Subtype.ext e.symm⟩
    rw [← Nat.card_eq_of_bijective F hF, hNcard]
  have hQ : Nat.card (S3 ⧸ N) = 2 := by
    have h := N.card_eq_card_quotient_mul_card_subgroup
    have h6 : Nat.card S3 = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [h6, hNcard] at h
    omega
  have hZ3 : Nat.card (center N) = 3 := by rw [hcen, card_top, hNcard]
  have hom1 : ∀ (A B : Type) [Group A] [Group B], Nat.card A = 2 → Nat.card B = 3 →
      ∀ φ : A →* B, φ = 1 := by
    intro A B _ _ hA hB φ
    ext x
    have h1 : orderOf (φ x) ∣ 2 := (orderOf_map_dvd φ x).trans (hA ▸ orderOf_dvd_natCard x)
    have h2 : orderOf (φ x) ∣ 3 := hB ▸ orderOf_dvd_natCard (φ x)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by norm_num) h1 h2)
  have hhom : ∀ φ : (S3 ⧸ N) →* center N, φ = 1 := hom1 _ _ hQ hZ3
  have hempty : IsEmpty (stab N ≃* ((S3 ⧸ N) →* center N)) := by
    refine ⟨fun e => ?_⟩
    have h := Nat.card_congr e.toEquiv
    have : Unique ((S3 ⧸ N) →* center N) := ⟨⟨1⟩, hhom⟩
    rw [hcard, Nat.card_unique] at h
    omega
  have hact : ∀ g ∉ N, ∀ v ∈ N, g * v * g⁻¹ = v⁻¹ := by
    intro g hg v hv
    have key : ∀ g v : S3, ¬ Equiv.Perm.sign g = 1 → Equiv.Perm.sign v = 1 →
        g * v * g⁻¹ = v⁻¹ := by decide
    exact key g v (mt (hNmem g).mpr hg) ((hNmem v).mp hv)
  have hcross : ∀ d : S3 → S3, ((∀ g, d g ∈ N) ∧ (∀ g, ∀ n ∈ N, d (g * n) = d g) ∧
        (∀ x y, d (x * y) = d x * (x * d y * x⁻¹))) ↔
      ∃ v ∈ N, d = fun g => if Equiv.Perm.sign g = 1 then 1 else v := by
    intro d
    constructor
    · rintro ⟨hdN, hcos, hcoc⟩
      have hd1 : d 1 = 1 := by
        have := hcoc 1 1
        simp only [one_mul, inv_one, mul_one] at this
        exact mul_eq_left.mp this.symm
      refine ⟨d (Equiv.swap 0 1), hdN _, funext fun g => ?_⟩
      by_cases hg : g ∈ N
      · rw [ite_eq_left ((hNmem g).mp hg), ← one_mul g, hcos 1 g hg, hd1]
      · rw [ite_eq_right (mt (hNmem g).mpr hg)]
        rcases hdec g with h | ⟨n, hn, rfl⟩
        · exact absurd h hg
        · exact hcos _ n hn
    · rintro ⟨v, hv, rfl⟩
      rw [hNmem] at hv
      refine ⟨fun g => ?_, fun g n hn => ?_, fun x y => ?_⟩
      · dsimp only
        split
        · exact one_mem _
        · exact (hNmem v).mpr hv
      · simp [map_mul, (hNmem n).mp hn]
      · have key : ∀ v x y : S3, Equiv.Perm.sign v = 1 →
            (if Equiv.Perm.sign (x * y) = 1 then 1 else v) =
              (if Equiv.Perm.sign x = 1 then 1 else v) *
                (x * (if Equiv.Perm.sign y = 1 then 1 else v) * x⁻¹) := by decide
        exact key v x y hv
  have hC2 : ∀ φ : C2 →* Multiplicative (ZMod 3), φ = 1 := hom1 _ _ (by simp) (by simp)
  refine ⟨hNcard, hcen, hconj, honly, hcard, hQ, hhom, hC2, displacement, hact, hcross, hempty,
    ?_⟩
  intro h
  obtain ⟨e⟩ := h S3 (alternatingGroup (Fin 3))
  exact hempty.false e

end Arche.Lessons.Sol.L6.B14
