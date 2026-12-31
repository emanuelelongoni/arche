import Mathlib

namespace Trial

open Multiplicative Subgroup

structure SubgroupQuotient (G : Type*) [Group G] where
  num : Subgroup G
  den : Subgroup G
  den_le_num : den ≤ num
  den_normal : (den.subgroupOf num).Normal

instance {G : Type*} [Group G] (q : SubgroupQuotient G) :
    (q.den.subgroupOf q.num).Normal :=
  q.den_normal

abbrev SubgroupQuotient.Quot {G : Type*} [Group G] (q : SubgroupQuotient G) :=
  q.num ⧸ q.den.subgroupOf q.num

def SubgroupQuotient.diag {G : Type*} [Group G] (A : Subgroup G) : SubgroupQuotient G :=
  ⟨A, A, le_rfl, by rw [subgroupOf_self]; infer_instance⟩

def SubgroupQuotient.one (G : Type*) [Group G] : SubgroupQuotient G :=
  ⟨⊥, ⊥, bot_le, by rw [subgroupOf_self]; infer_instance⟩

def Perspective {G : Type*} [Group G] (q r : SubgroupQuotient G) : Prop :=
  (r.num ≤ q.num ∧ q.num = q.den ⊔ r.num ∧ r.den = q.den ⊓ r.num) ∨
    (q.num ≤ r.num ∧ q.den = r.den ⊓ q.num ∧ r.num = r.den ⊔ q.num)

def Projective {G : Type*} [Group G] (q r : SubgroupQuotient G) : Prop :=
  Relation.ReflTransGen Perspective q r

abbrev C4 : Type := Multiplicative (ZMod 4)
def g : C4 := ofAdd 1
def qC4 : SubgroupQuotient C4 := ⟨⊤, zpowers (g ^ 2), le_top, inferInstance⟩
def qSq : SubgroupQuotient C4 := ⟨zpowers (g ^ 2), ⊥, bot_le, inferInstance⟩

abbrev C1 : Type := Multiplicative (ZMod 1)
abbrev C2 : Type := Multiplicative (ZMod 2)
abbrev C3 : Type := Multiplicative (ZMod 3)
abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def SubgroupQuotient.topBot (G : Type*) [Group G] : SubgroupQuotient G :=
  ⟨⊤, ⊥, bot_le, inferInstance⟩

lemma SubgroupQuotient.ext {G : Type*} [Group G] {q r : SubgroupQuotient G}
    (hA : q.num = r.num) (hB : q.den = r.den) : q = r := by
  cases q; cases r; cases hA; cases hB; rfl

lemma perspective_refl {G : Type*} [Group G] (q : SubgroupQuotient G) : Perspective q q :=
  Or.inl ⟨le_rfl, (sup_of_le_right q.den_le_num).symm, (inf_of_le_left q.den_le_num).symm⟩

lemma perspective_symm {G : Type*} [Group G] {q r : SubgroupQuotient G}
    (h : Perspective q r) : Perspective r q := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h3, h2⟩
  · exact Or.inl ⟨h1, h3, h2⟩

lemma projective_refl {G : Type*} [Group G] (q : SubgroupQuotient G) : Projective q q :=
  Relation.ReflTransGen.refl

lemma projective_single {G : Type*} [Group G] {q r : SubgroupQuotient G}
    (h : Perspective q r) : Projective q r :=
  Relation.ReflTransGen.single h

lemma projective_trans {G : Type*} [Group G] {q r s : SubgroupQuotient G}
    (hqr : Projective q r) (hrs : Projective r s) : Projective q s :=
  Relation.ReflTransGen.trans hqr hrs

lemma projective_symm {G : Type*} [Group G] {q r : SubgroupQuotient G}
    (h : Projective q r) : Projective r q := by
  induction h with
  | refl => exact projective_refl _
  | tail _ hp ih => exact projective_trans (projective_single (perspective_symm hp)) ih

lemma chain_sup_inf {G : Type*} [Group G] (H K : Subgroup G) :
    (H ≤ K → H ⊔ K = K ∧ H ⊓ K = H) ∧ (K ≤ H → H ⊔ K = H ∧ H ⊓ K = K) :=
  ⟨fun h => ⟨sup_of_le_right h, inf_of_le_left h⟩,
    fun h => ⟨sup_of_le_left h, inf_of_le_right h⟩⟩

lemma perspective_eq_of_chain {G : Type*} [Group G]
    (hchain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H)
    {q r : SubgroupQuotient G} (hne : q.den ≠ q.num) (h : Perspective q r) : q = r := by
  rcases h with ⟨_, hprod, hinf⟩ | ⟨_, hmeet, hjoin⟩
  · rcases hchain q.den r.num with hle | hle
    · exact SubgroupQuotient.ext (hprod.trans (sup_of_le_right hle))
        (hinf.trans (inf_of_le_left hle)).symm
    · exact (hne (hprod.trans (sup_of_le_left hle)).symm).elim
  · rcases hchain r.den q.num with hle | hle
    · exact SubgroupQuotient.ext (hjoin.trans (sup_of_le_right hle)).symm
        (hmeet.trans (inf_of_le_left hle))
    · exact (hne (hmeet.trans (inf_of_le_right hle))).elim

lemma card_Quot {G : Type*} [Group G] (q : SubgroupQuotient G) [Finite q.num] :
    Nat.card q.Quot * Nat.card q.den = Nat.card q.num := by
  have h := card_eq_card_quotient_mul_card_subgroup (q.den.subgroupOf q.num)
  have hc : Nat.card (q.den.subgroupOf q.num) = Nat.card q.den :=
    Nat.card_congr (subgroupOfEquivOfLe q.den_le_num).toEquiv
  rw [hc] at h
  exact h.symm

lemma perspective_diag_one {G : Type*} [Group G] (A : Subgroup G) :
    Perspective (SubgroupQuotient.diag A) (SubgroupQuotient.one G) :=
  Or.inl ⟨bot_le, (sup_bot_eq (a := A)).symm, (inf_bot_eq (a := A)).symm⟩

lemma projective_diag_one {G : Type*} [Group G] (A : Subgroup G) :
    Projective (SubgroupQuotient.diag A) (SubgroupQuotient.one G) :=
  projective_single (perspective_diag_one A)

lemma card_C4 : Nat.card C4 = 4 := by
  rw [Nat.card_eq_fintype_card]; simp

lemma order_g : orderOf g = 4 := by
  simp [g, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma g_pow_two : g ^ 2 = ofAdd (2 : ZMod 4) := by
  simp [g, pow_two]
  rfl

lemma g_pow_three : g ^ 3 = ofAdd (3 : ZMod 4) := by
  simp [g, pow_three]
  rfl

lemma order_gsq : orderOf (g ^ 2) = 2 := by
  rw [g_pow_two, orderOf_ofAdd_eq_addOrderOf]
  rw [show (2 : ZMod 4) = (2 : ℕ) from rfl, ZMod.addOrderOf_coe 2 (by norm_num)]
  norm_num

lemma card_zpowers_gsq : Nat.card (zpowers (g ^ 2)) = 2 := by
  rw [Nat.card_zpowers, order_gsq]

lemma card_qC4 : Nat.card qC4.Quot = 2 := by
  have h := card_Quot qC4
  change Nat.card qC4.Quot * Nat.card (zpowers (g ^ 2)) = Nat.card (⊤ : Subgroup C4) at h
  rw [card_top, card_C4, card_zpowers_gsq] at h
  omega

lemma card_qSq : Nat.card qSq.Quot = 2 := by
  have h := card_Quot qSq
  change Nat.card qSq.Quot * Nat.card (⊥ : Subgroup C4) = Nat.card (zpowers (g ^ 2)) at h
  rw [card_zpowers_gsq, card_bot] at h
  omega

lemma c4_chain_strict :
    (⊥ : Subgroup C4) < zpowers (g ^ 2) ∧ zpowers (g ^ 2) < (⊤ : Subgroup C4) := by
  constructor
  · rw [bot_lt_iff_ne_bot, ne_eq, eq_bot_iff_card, card_zpowers_gsq]; norm_num
  · rw [lt_top_iff_ne_top, ne_eq, ← card_eq_iff_eq_top, card_zpowers_gsq, card_C4]; norm_num

lemma qC4_ne_qSq : qC4 ≠ qSq := by
  intro h
  exact c4_chain_strict.2.ne (congrArg SubgroupQuotient.num h).symm

lemma card_C1 : Nat.card C1 = 1 := by rw [Nat.card_eq_fintype_card]; simp
lemma card_C2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; simp
lemma card_C3 : Nat.card C3 = 3 := by rw [Nat.card_eq_fintype_card]; simp

lemma c4_univ : (Set.univ : Set C4) = {1, g, g ^ 2, g ^ 3} := by sorry

lemma dvd_four {k : ℕ} (h : k ∣ 4) : k = 1 ∨ k = 2 ∨ k = 4 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd h (by decide : ¬(0 ∣ 4))
  have hle : k ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) h
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by decide : ¬(3 ∣ 4))
  · exact Or.inr (Or.inr rfl)

lemma dvd_of_dvd_four {m n : ℕ} (hm : m ∣ 4) (hn : n ∣ 4) (hle : m ≤ n) : m ∣ n := by
  rcases dvd_four hm with rfl | rfl | rfl
  · exact one_dvd n
  · rcases dvd_four hn with rfl | rfl | rfl
    · exact (Nat.not_succ_le_self 1 hle).elim
    · exact dvd_rfl
    · exact ⟨2, rfl⟩
  · rcases dvd_four hn with rfl | rfl | rfl
    · exact (by decide : ¬(4 ≤ 1)).elim hle
    · exact (by decide : ¬(4 ≤ 2)).elim hle
    · exact dvd_rfl

lemma c4_subgroups_comparable (H K : Subgroup C4) : H ≤ K ∨ K ≤ H := by sorry

lemma perspective_eq_c4 {q r : SubgroupQuotient C4} (hne : q.den ≠ q.num)
    (h : Perspective q r) : q = r :=
  perspective_eq_of_chain c4_subgroups_comparable hne h

lemma projective_eq_c4 {q r : SubgroupQuotient C4} (hne : q.den ≠ q.num)
    (h : Projective q r) : q = r := by
  induction h with
  | refl => rfl
  | tail _ hp ih =>
    cases ih
    exact perspective_eq_c4 hne hp

lemma not_projective_qC4_qSq : ¬ Projective qC4 qSq := by
  intro h
  exact qC4_ne_qSq (projective_eq_c4 (fun hden => c4_chain_strict.2.ne hden) h)

lemma qC4_iso_qSq : Nonempty (qC4.Quot ≃* qSq.Quot) := by sorry

lemma card_one_eq_bot {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 1)
    (H : Subgroup G) : H = ⊥ :=
  (eq_bot_iff_card H).2 <| Nat.eq_one_of_dvd_one <| by
    have := H.card_subgroup_dvd_card; rwa [hG] at this

lemma c1_no_nontrivial (q : SubgroupQuotient C1) : q.den = q.num := by
  rw [card_one_eq_bot card_C1 q.num, card_one_eq_bot card_C1 q.den]

lemma dvd_two {k : ℕ} (h : k ∣ 2) : k = 1 ∨ k = 2 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd h (by decide : ¬(0 ∣ 2))
  have hle : k ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

lemma dvd_three {k : ℕ} (h : k ∣ 3) : k = 1 ∨ k = 3 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd h (by decide : ¬(0 ∣ 3))
  have hle : k ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) h
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd h (by decide : ¬(2 ∣ 3))
  · exact Or.inr rfl

lemma unique_nontrivial_of_prime {G : Type*} [Group G]
    (hp : (Nat.card G).Prime) {q : SubgroupQuotient G} (hne : q.den ≠ q.num) :
    q.num = ⊤ ∧ q.den = ⊥ := by sorry

lemma c2_unique_nontrivial {q : SubgroupQuotient C2} (hne : q.den ≠ q.num) :
    q.num = ⊤ ∧ q.den = ⊥ := by
  have hA : Nat.card q.num ∣ 2 := by
    have := q.num.card_subgroup_dvd_card; rwa [card_C2] at this
  have hB : Nat.card q.den ∣ 2 := by
    have := q.den.card_subgroup_dvd_card; rwa [card_C2] at this
  rcases dvd_two hA with hA | hA
  · have hn : q.num = ⊥ := (eq_bot_iff_card q.num).2 hA
    have hd : q.den = ⊥ := le_bot_iff.1 (hn ▸ q.den_le_num)
    exact (hne (hd.trans hn.symm)).elim
  · have hn : q.num = ⊤ := card_eq_iff_eq_top.1 (hA.trans card_C2.symm)
    rcases dvd_two hB with hB | hB
    · exact ⟨hn, (eq_bot_iff_card q.den).2 hB⟩
    · have hd : q.den = ⊤ := card_eq_iff_eq_top.1 (hB.trans card_C2.symm)
      exact (hne (hd.trans hn.symm)).elim

lemma c3_unique_nontrivial {q : SubgroupQuotient C3} (hne : q.den ≠ q.num) :
    q.num = ⊤ ∧ q.den = ⊥ := by
  have hA : Nat.card q.num ∣ 3 := by
    have := q.num.card_subgroup_dvd_card; rwa [card_C3] at this
  have hB : Nat.card q.den ∣ 3 := by
    have := q.den.card_subgroup_dvd_card; rwa [card_C3] at this
  rcases dvd_three hA with hA | hA
  · have hn : q.num = ⊥ := (eq_bot_iff_card q.num).2 hA
    have hd : q.den = ⊥ := le_bot_iff.1 (hn ▸ q.den_le_num)
    exact (hne (hd.trans hn.symm)).elim
  · have hn : q.num = ⊤ := card_eq_iff_eq_top.1 (hA.trans card_C3.symm)
    rcases dvd_three hB with hB | hB
    · exact ⟨hn, (eq_bot_iff_card q.den).2 hB⟩
    · have hd : q.den = ⊤ := card_eq_iff_eq_top.1 (hB.trans card_C3.symm)
      exact (hne (hd.trans hn.symm)).elim

lemma small_groups_projective {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 4)
    (q r : SubgroupQuotient G) (hiso : Nonempty (q.Quot ≃* r.Quot)) :
    Projective q r := by sorry

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] (q r : SubgroupQuotient G),
    Nonempty (q.Quot ≃* r.Quot) → Projective q r

lemma false_claim_fails : ¬ falseClaim := fun h =>
  not_projective_qC4_qSq (h C4 qC4 qSq qC4_iso_qSq)

lemma projective_v4_order_two (q r : SubgroupQuotient V4)
    (hq : Nat.card q.Quot = 2) (hr : Nat.card r.Quot = 2) : Projective q r := by
  sorry

theorem main :
    (Set.univ : Set C4) = {1, g, g ^ 2, g ^ 3} ∧
    Nat.card qC4.Quot = 2 ∧
    Nat.card qSq.Quot = 2 ∧
    Nonempty (qC4.Quot ≃* qSq.Quot) ∧
    (⊥ : Subgroup C4) < zpowers (g ^ 2) ∧
    zpowers (g ^ 2) < (⊤ : Subgroup C4) ∧
    (∀ H K : Subgroup C4, H ≤ K ∨ K ≤ H) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H ≤ K → H ⊔ K = K ∧ H ⊓ K = H) ∧
        (K ≤ H → H ⊔ K = H ∧ H ⊓ K = K)) ∧
    (∀ q r : SubgroupQuotient C4, q.den ≠ q.num → Perspective q r → q = r) ∧
    (∀ q r : SubgroupQuotient C4, q.den ≠ q.num → Projective q r → q = r) ∧
    qC4 ≠ qSq ∧
    ¬ Projective qC4 qSq ∧
    (∀ q : SubgroupQuotient C1, q.den = q.num) ∧
    (∀ q : SubgroupQuotient C2, q.den ≠ q.num → q.num = ⊤ ∧ q.den = ⊥) ∧
    (∀ q : SubgroupQuotient C3, q.den ≠ q.num → q.num = ⊤ ∧ q.den = ⊥) ∧
    (∀ (G : Type*) [Group G] (A : Subgroup G),
      Projective (SubgroupQuotient.diag A) (SubgroupQuotient.one G)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 →
      ∀ q r : SubgroupQuotient G, Nonempty (q.Quot ≃* r.Quot) → Projective q r) ∧
    (∀ q r : SubgroupQuotient V4,
      Nat.card q.Quot = 2 → Nat.card r.Quot = 2 → Projective q r) ∧
    ¬ falseClaim :=
  ⟨c4_univ, card_qC4, card_qSq, qC4_iso_qSq, c4_chain_strict.1, c4_chain_strict.2,
    c4_subgroups_comparable, fun _ _ => chain_sup_inf,
    fun _ _ => perspective_eq_c4, fun _ _ => projective_eq_c4,
    qC4_ne_qSq, not_projective_qC4_qSq,
    c1_no_nontrivial, fun _ => c2_unique_nontrivial, fun _ => c3_unique_nontrivial,
    fun _ _ => projective_diag_one, fun _ _ _ => small_groups_projective,
    projective_v4_order_two, false_claim_fails⟩

end Trial
