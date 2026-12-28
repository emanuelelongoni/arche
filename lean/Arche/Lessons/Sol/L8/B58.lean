import Mathlib

/-! Solutions of the exercises on comparing sizes to force equality (02 to 09). -/

namespace Arche.Lessons.Sol.L8.B58

open Equiv
open scoped Pointwise

/-! ### 02 -/

private abbrev G2 := Perm (Fin 5) × Multiplicative (ZMod 7)

private def c3 : Perm (Fin 5) := swap 0 1 * swap 1 2
private def t2 : Perm (Fin 5) := swap 0 1
private def s2 : Perm (Fin 5) := swap 3 4
private def H0 : Subgroup (Perm (Fin 5)) := Subgroup.closure {c3, t2, s2}
private def H2 : Subgroup G2 := H0.prod ⊥
private def K2 : Subgroup G2 := (Subgroup.zpowers (finRotate 5)).prod ⊤

private def stab : Subgroup (Perm (Fin 5)) where
  carrier := {σ | ∀ x : Fin 5, (σ x).val < 3 ↔ x.val < 3}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  inv_mem' := fun {a} ha x => by
    have := ha (a⁻¹ x)
    simp at this
    exact this.symm

private instance : DecidablePred (· ∈ stab) := fun σ =>
  inferInstanceAs (Decidable (∀ x : Fin 5, (σ x).val < 3 ↔ x.val < 3))

set_option maxRecDepth 100000 in
private lemma H0_eq : H0 = stab := by
  apply le_antisymm
  · rw [H0, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · show c3 ∈ stab
      decide
    · show t2 ∈ stab
      decide
    · show s2 ∈ stab
      decide
  · intro x hx
    have key : ∀ y : Perm (Fin 5), y ∈ stab →
        ∃ i : Fin 3, ∃ j : Fin 2, ∃ k : Fin 2, y = c3 ^ i.val * t2 ^ j.val * s2 ^ k.val := by
      decide +kernel
    obtain ⟨i, j, k, rfl⟩ := key x hx
    have h1 : c3 ∈ H0 := Subgroup.subset_closure (by simp)
    have h2 : t2 ∈ H0 := Subgroup.subset_closure (by simp)
    have h3 : s2 ∈ H0 := Subgroup.subset_closure (by simp)
    exact mul_mem (mul_mem (pow_mem h1 _) (pow_mem h2 _)) (pow_mem h3 _)

private lemma card_prod_sub {A B : Type*} [Group A] [Group B] (H : Subgroup A) (K : Subgroup B) :
    Nat.card (H.prod K) = Nat.card H * Nat.card K := by
  rw [Nat.card_congr (H.prodEquiv K).toEquiv, Nat.card_prod]

private lemma card_H2 : Nat.card H2 = 12 := by
  rw [H2, card_prod_sub, H0_eq, Subgroup.card_bot, mul_one, Nat.card_eq_fintype_card]
  decide

private lemma card_K2 : Nat.card K2 = 35 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : orderOf (finRotate 5) = 5 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [K2, card_prod_sub, Subgroup.card_top, Nat.card_zpowers, h5]
  simp

private lemma part02 {G : Type*} [Group G] (hG : Nat.card G = 840) (H K : Subgroup G)
    (hH : Nat.card H = 12) (hK : Nat.card K = 35) :
    Nat.card (H ⊓ K : Subgroup G) = 1 ∧ Nat.card ((H : Set G) * (K : Set G) : Set G) = 420 ∧
      2 * Nat.card ((H : Set G) * (K : Set G) : Set G) = Nat.card G := by
  have h1 : Nat.card (H ⊓ K : Subgroup G) = 1 := by
    have a := Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
    have b := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ K ≤ K)
    rw [hH] at a
    rw [hK] at b
    exact Nat.dvd_one.mp (by simpa using Nat.dvd_gcd a b)
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h2 : Nat.card ((H : Set G) * (K : Set G) : Set G) = 420 := by
    have hinj : Function.Injective (fun p : H × K => (p.1 : G) * (p.2 : G)) := by
      apply Subgroup.mul_injective_of_disjoint
      rw [disjoint_iff]
      exact Subgroup.card_eq_one.mp h1
    have hr : ((H : Set G) * (K : Set G)) = Set.range (fun p : H × K => (p.1 : G) * (p.2 : G)) := by
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩
        exact ⟨a, a.2, b, b.2, rfl⟩
    rw [hr, Nat.card_range_of_injective hinj, Nat.card_prod, hH, hK]
  exact ⟨h1, h2, by rw [h2, hG]⟩

/-- x.tech.compare-sizes-to-force-equality.02.solution -/
theorem sol02 :
    (∀ (G : Type*) [Group G], Nat.card G = 840 → ∀ H K : Subgroup G,
      Nat.card H = 12 → Nat.card K = 35 →
      Nat.card (H ⊓ K : Subgroup G) = 1 ∧ Nat.card ((H : Set G) * (K : Set G) : Set G) = 420 ∧
        2 * Nat.card ((H : Set G) * (K : Set G) : Set G) = Nat.card G) ∧
    ((∃ H K : AddSubgroup (ZMod 840), Nat.card H = 12 ∧ Nat.card K = 35) ∧
      ∀ H K : AddSubgroup (ZMod 840), ∃ L : AddSubgroup (ZMod 840),
        (L : Set (ZMod 840)) = (H : Set (ZMod 840)) + (K : Set (ZMod 840))) ∧
    (∃ H K : Subgroup (Perm (Fin 5) × Multiplicative (ZMod 7)),
      Nat.card (Perm (Fin 5) × Multiplicative (ZMod 7)) = 840 ∧
      H = (Subgroup.closure {swap 0 1 * swap 1 2, swap 0 1, swap 3 4}).prod ⊥ ∧
      K = (Subgroup.zpowers (finRotate 5)).prod ⊤ ∧
      Nat.card H = 12 ∧ Nat.card K = 35 ∧
      (∀ L : Subgroup (Perm (Fin 5) × Multiplicative (ZMod 7)), Nat.card L = 420 →
        L = (alternatingGroup (Fin 5)).prod ⊤) ∧
      ¬ ∃ L : Subgroup (Perm (Fin 5) × Multiplicative (ZMod 7)),
        (L : Set (Perm (Fin 5) × Multiplicative (ZMod 7))) =
          (H : Set (Perm (Fin 5) × Multiplicative (ZMod 7))) * (K : Set _)) := by
  refine ⟨fun G _ hG H K hH hK => part02 hG H K hH hK, ⟨?_, ?_⟩, H2, K2, ?_, rfl, rfl,
    card_H2, card_K2, ?_⟩
  · refine ⟨AddSubgroup.zmultiples 70, AddSubgroup.zmultiples 24, ?_, ?_⟩
    · rw [Nat.card_zmultiples, show (70 : ZMod 840) = ((70 : ℕ) : ZMod 840) by norm_num,
        ZMod.addOrderOf_coe _ (by norm_num)]
      decide +kernel
    · rw [Nat.card_zmultiples, show (24 : ZMod 840) = ((24 : ℕ) : ZMod 840) by norm_num,
        ZMod.addOrderOf_coe _ (by norm_num)]
      decide +kernel
  · intro H K
    exact ⟨H ⊔ K, AddSubgroup.add_normal H K⟩
  · simp [Fintype.card_perm, Nat.factorial]
  have hcardG : Nat.card G2 = 840 := by
    simp [Fintype.card_perm, Nat.factorial]
  have hA : Nat.card ((alternatingGroup (Fin 5)).prod (⊤ : Subgroup (Multiplicative (ZMod 7))))
      = 420 := by
    rw [card_prod_sub, Subgroup.card_top, nat_card_alternatingGroup]
    simp [Nat.factorial]
  have huniq : ∀ L : Subgroup G2, Nat.card L = 420 →
      L = (alternatingGroup (Fin 5)).prod ⊤ := by
    intro L hL
    have hidx : L.index = 2 := by
      have := L.card_mul_index
      rw [hL, hcardG] at this
      omega
    have hsq : ∀ x : G2, x * x ∈ L := fun x => by
      rw [Subgroup.mul_mem_iff_of_index_two hidx]
    have h3 : alternatingGroup (Fin 5) ≤ L.comap (MonoidHom.inl _ _) := by
      rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
      intro c hc
      have hc3 : c ^ 3 = 1 := by
        rw [← (Equiv.Perm.IsThreeCycle.orderOf hc)]
        exact pow_orderOf_eq_one c
      have e : c = (c * c) * (c * c) := by
        have : (c * c) * (c * c) = c ^ 3 * c := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [this, hc3, one_mul]
      show ((c, 1) : G2) ∈ L
      have e' : ((c, 1) : G2) = (c * c, 1) * (c * c, 1) := by
        rw [Prod.mk_mul_mk, ← e, one_mul]
      rw [e']
      exact hsq _
    have h7 : ∀ z : Multiplicative (ZMod 7), ((1, z) : G2) ∈ L := by
      intro z
      have hz : ∀ z : Multiplicative (ZMod 7), z = z ^ 4 * z ^ 4 := by decide
      have e' : ((1, z) : G2) = (1, z ^ 4) * (1, z ^ 4) := by
        rw [Prod.mk_mul_mk, ← hz z, one_mul]
      rw [e']
      exact hsq _
    have hle : (alternatingGroup (Fin 5)).prod ⊤ ≤ L := by
      rintro ⟨a, z⟩ ⟨ha, -⟩
      have : ((a, z) : G2) = (a, 1) * (1, z) := by simp
      rw [this]
      exact mul_mem (h3 ha) (h7 z)
    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hL, hA])).symm
  refine ⟨huniq, ?_⟩
  rintro ⟨L, hL⟩
  have h420 : Nat.card L = 420 := by
    have := (part02 hcardG H2 K2 card_H2 card_K2).2.1
    rw [← hL] at this
    exact this
  have hmem : ((t2, 1) : G2) ∈ (L : Set G2) := by
    rw [hL]
    refine ⟨(t2, 1), ⟨?_, rfl⟩, 1, one_mem _, mul_one _⟩
    exact Subgroup.subset_closure (by simp)
  rw [huniq L h420] at hmem
  have ht : t2 ∈ alternatingGroup (Fin 5) := hmem.1
  rw [Equiv.Perm.mem_alternatingGroup] at ht
  revert ht
  decide

/-! ### 03 -/

/-- x.tech.compare-sizes-to-force-equality.03.solution -/
theorem sol03 :
    (∀ y : ZMod 11, ∃ x : ZMod 11, x ^ 3 = y) ∧
    (¬ ∀ y : ZMod 13, ∃ x : ZMod 13, x ^ 3 = y) ∧
    (Finset.univ.filter (fun y : ZMod 13 => y ≠ 0 ∧ ∃ x : ZMod 13, x ^ 3 = y)
      = {1, 5, 8, 12}) ∧
    ({1, 5, 8, 12} : Finset (ZMod 13)).card = 4 ∧
    (Finset.univ.filter (fun y : ZMod 13 => y ≠ 0)).card = 12 ∧
    (∀ x : ZMod 11, x ^ 3 = 1 ↔ x = 1) ∧
    (∀ x : ZMod 13, x ^ 3 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 9) ∧
    ((1 : ZMod 13) ^ 3 = 1 ∧ (2 : ZMod 13) ^ 3 = 8 ∧ (4 : ZMod 13) ^ 3 = 12 ∧
      (7 : ZMod 13) ^ 3 = 5) := by
  decide

/-! ### 04 -/

/-- x.tech.compare-sizes-to-force-equality.04.solution -/
theorem sol04 :
    (∀ x : ℝˣ, x ∈ Subgroup.zpowers (-1 : ℝˣ) ↔ x = 1 ∨ x = -1) ∧
    (∃ f : ℝˣ →* Units.posSubgroup ℝ, (∀ x : ℝˣ, ((f x : ℝˣ) : ℝ) = |(x : ℝ)|) ∧
      Function.Surjective f ∧ f.ker = Subgroup.zpowers (-1 : ℝˣ)) ∧
    Nonempty (ℝˣ ⧸ Subgroup.zpowers (-1 : ℝˣ) ≃* Units.posSubgroup ℝ) := by
  have hmem : ∀ x : ℝˣ, x ∈ Subgroup.zpowers (-1 : ℝˣ) ↔ x = 1 ∨ x = -1 := by
    intro x
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with h | h
      · left; simp [h.neg_one_zpow]
      · right; simp [h.neg_one_zpow]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  let f : ℝˣ →* Units.posSubgroup ℝ :=
    { toFun := fun x => ⟨Units.mk0 |(x : ℝ)| (abs_ne_zero.mpr x.ne_zero), by
        show (0 : ℝ) < |(x : ℝ)|
        exact abs_pos.mpr x.ne_zero⟩
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        apply Units.ext
        simp [abs_mul] }
  have hf : ∀ x : ℝˣ, ((f x : ℝˣ) : ℝ) = |(x : ℝ)| := fun _ => rfl
  have hs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [hf]
    exact abs_of_pos hy
  have hk : f.ker = Subgroup.zpowers (-1 : ℝˣ) := by
    ext x
    rw [MonoidHom.mem_ker, hmem]
    constructor
    · intro h
      have h1 : |(x : ℝ)| = 1 := by
        rw [← hf, h]
        simp
      rcases (abs_eq (zero_le_one' ℝ)).mp h1 with h2 | h2
      · left; exact Units.ext h2
      · right; exact Units.ext (by simpa using h2)
    · intro h
      apply Subtype.ext
      apply Units.ext
      rw [hf]
      rcases h with rfl | rfl <;> simp
  exact ⟨hmem, ⟨f, hf, hs, hk⟩, ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)⟩⟩

/-! ### 05 -/

private lemma key05 {G : Type*} [Group G] (n : ℕ) (hG : Nat.card G = n) (φ : G →* Perm (Fin 4)) :
    Nat.card φ.range ∣ Nat.gcd n 24 := by
  have h24 : Nat.card (Perm (Fin 4)) = 24 := by
    simp [Fintype.card_perm, Nat.factorial]
  refine Nat.dvd_gcd ?_ ?_
  · rw [← hG]
    exact Subgroup.card_range_dvd φ
  · rw [← h24]
    exact Subgroup.card_subgroup_dvd_card _

private lemma h21_05 {G : Type*} [Group G] (hG : Nat.card G = 21) (φ : G →* Perm (Fin 4)) :
    Nat.card φ.range = 1 ∨ Nat.card φ.range = 3 := by
  have h := key05 21 hG φ
  rw [show Nat.gcd 21 24 = 3 by decide +kernel] at h
  exact (Nat.dvd_prime Nat.prime_three).mp h

/-- x.tech.compare-sizes-to-force-equality.05.solution -/
theorem sol05 :
    (∀ (G : Type*) [Group G], Nat.card G = 35 → ∀ φ : G →* Perm (Fin 4), φ = 1) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 21 → ∀ φ : G →* Perm (Fin 4),
      Nat.card φ.range = 1 ∨ Nat.card φ.range = 3) ∧
    Nat.card (Multiplicative (ZMod 21)) = 21 ∧
    (∃ φ : Multiplicative (ZMod 21) →* Perm (Fin 4),
      (∀ k : ℕ, φ (Multiplicative.ofAdd (k : ZMod 21)) = (swap 0 1 * swap 1 2) ^ k) ∧
      φ ≠ 1 ∧ Nat.card φ.range = 3) := by
  refine ⟨?_, fun _ _ hG φ => h21_05 hG φ, by simp, ?_⟩
  · intro G _ hG φ
    have h := key05 35 hG φ
    rw [show Nat.gcd 35 24 = 1 by decide +kernel, Nat.dvd_one, Subgroup.card_eq_one,
      MonoidHom.range_eq_bot_iff] at h
    exact h
  set c : Perm (Fin 4) := swap 0 1 * swap 1 2 with hc
  have hc3 : c ^ 3 = 1 := by decide
  have hc1 : c ≠ 1 := by decide
  have hc21 : c ^ 21 = 1 := by
    rw [show (21 : ℕ) = 3 * 7 from rfl, pow_mul, hc3, one_pow]
  have hmod : ∀ m : ℕ, c ^ (m % 21) = c ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m 21, pow_add, pow_mul, hc21, one_pow, mul_one]
  let φ : Multiplicative (ZMod 21) →* Perm (Fin 4) :=
    { toFun := fun k => c ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        show c ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
        rw [ZMod.val_add, hmod, pow_add] }
  have hφ : ∀ k : ℕ, φ (Multiplicative.ofAdd (k : ZMod 21)) = c ^ k := by
    intro k
    show c ^ (k : ZMod 21).val = c ^ k
    rw [ZMod.val_natCast, hmod]
  have hne : φ ≠ 1 := by
    intro h
    have := hφ 1
    rw [h, pow_one] at this
    exact hc1 this.symm
  refine ⟨φ, hφ, hne, ?_⟩
  rcases h21_05 (G := Multiplicative (ZMod 21)) (by simp) φ with h | h
  · rw [Subgroup.card_eq_one, MonoidHom.range_eq_bot_iff] at h
    exact absurd h hne
  · exact h

/-! ### 06 -/

private def rels6 : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 13, FreeGroup.of 1 ^ 3,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 3)⁻¹}

private def mulThree : Perm (ZMod 13) where
  toFun t := 3 * t
  invFun t := 9 * t
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- x.tech.compare-sizes-to-force-equality.06.solution -/
theorem sol06 :
    let rels : Set (FreeGroup (Fin 2)) :=
      {FreeGroup.of 0 ^ 13, FreeGroup.of 1 ^ 3,
        FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 3)⁻¹}
    let a : PresentedGroup rels := PresentedGroup.of 0
    let b : PresentedGroup rels := PresentedGroup.of 1
    (∀ i : ℕ, b * a ^ i = a ^ (3 * i) * b) ∧
    (∀ g : PresentedGroup rels, ∃ i < 13, ∃ j < 3, g = a ^ i * b ^ j) ∧
    Finite (PresentedGroup rels) ∧ Nat.card (PresentedGroup rels) ≤ 39 ∧
    Nat.card (PresentedGroup rels) = 39 ∧
    (∃ A B : Perm (ZMod 13), (∀ t, A t = t + 1) ∧ (∀ t, B t = 3 * t) ∧
      A ^ 13 = 1 ∧ B ^ 3 = 1 ∧ B * A * B⁻¹ = A ^ 3 ∧
      Nat.card (Subgroup.closure {A, B}) = 39) := by
  intro rels a b
  have ha : a ^ 13 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 0 ^ 13) (by simp [rels])
    rwa [map_pow] at this
  have hb : b ^ 3 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 1 ^ 3) (by simp [rels])
    rwa [map_pow] at this
  have hab : b * a * b⁻¹ = a ^ 3 := by
    have := PresentedGroup.one_of_mem (rels := rels)
      (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 3)⁻¹)
      (by simp [rels])
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at this
    exact mul_inv_eq_one.mp this
  have hmove : ∀ i : ℕ, b * a ^ i = a ^ (3 * i) * b := by
    intro i
    have : (b * a * b⁻¹) ^ i = b * a ^ i * b⁻¹ := conj_pow
    rw [hab, ← pow_mul] at this
    rw [this, inv_mul_cancel_right]
  have red : ∀ i j : ℕ, ∃ i' < 13, ∃ j' < 3, a ^ i * b ^ j = a ^ i' * b ^ j' := by
    intro i j
    exact ⟨i % 13, Nat.mod_lt _ (by norm_num), j % 3, Nat.mod_lt _ (by norm_num),
      by rw [← pow_eq_pow_mod i ha, ← pow_eq_pow_mod j hb]⟩
  let P : PresentedGroup rels → Prop := fun g => ∃ i j : ℕ, g = a ^ i * b ^ j
  have Pa : ∀ g, P g → P (a * g) := by
    rintro g ⟨i, j, rfl⟩
    exact ⟨i + 1, j, by rw [pow_succ', mul_assoc]⟩
  have Pb : ∀ g, P g → P (b * g) := by
    rintro g ⟨i, j, rfl⟩
    exact ⟨3 * i, j + 1, by rw [← mul_assoc, hmove, mul_assoc, ← pow_succ']⟩
  have Ppow : ∀ x : PresentedGroup rels, (∀ g, P g → P (x * g)) → ∀ n g, P g → P (x ^ n * g) := by
    intro x hx n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih =>
      intro g hg
      rw [pow_succ', mul_assoc]
      exact hx _ (ih g hg)
  have hgen : ∀ x ∈ Set.range (PresentedGroup.of (rels := rels)),
      (∀ g, P g → P (x * g)) ∧ (∀ g, P g → P (x⁻¹ * g)) := by
    rintro x ⟨k, rfl⟩
    fin_cases k
    · refine ⟨Pa, fun g hg => ?_⟩
      have e : a⁻¹ = a ^ 12 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact ha)
      show P (a⁻¹ * g)
      rw [e]
      exact Ppow a Pa 12 g hg
    · refine ⟨Pb, fun g hg => ?_⟩
      have e : b⁻¹ = b ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hb)
      show P (b⁻¹ * g)
      rw [e]
      exact Ppow b Pb 2 g hg
  have hall : ∀ g, P g := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left x hx y _ ih => exact (hgen x hx).1 y ih
    | inv_mul_cancel x hx y _ ih => exact (hgen x hx).2 y ih
  have hnf : ∀ g : PresentedGroup rels, ∃ i < 13, ∃ j < 3, g = a ^ i * b ^ j := by
    intro g
    obtain ⟨i, j, h⟩ := hall g
    obtain ⟨i', hi, j', hj, h'⟩ := red i j
    exact ⟨i', hi, j', hj, h.trans h'⟩
  let w : Fin 13 × Fin 3 → PresentedGroup rels := fun p => a ^ p.1.val * b ^ p.2.val
  have hw : Function.Surjective w := by
    intro g
    obtain ⟨i, hi, j, hj, h⟩ := hnf g
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), h.symm⟩
  have hfin : Finite (PresentedGroup rels) := Finite.of_surjective w hw
  have hle : Nat.card (PresentedGroup rels) ≤ 39 := by
    have := Nat.card_le_card_of_surjective w hw
    simpa using this
  suffices h : Nat.card (PresentedGroup rels) = 39 ∧
      (∃ A B : Perm (ZMod 13), (∀ t, A t = t + 1) ∧ (∀ t, B t = 3 * t) ∧
        A ^ 13 = 1 ∧ B ^ 3 = 1 ∧ B * A * B⁻¹ = A ^ 3 ∧
        Nat.card (Subgroup.closure {A, B}) = 39) from ⟨hmove, hnf, hfin, hle, h⟩
  let A : Perm (ZMod 13) := Equiv.addRight 1
  let B : Perm (ZMod 13) := mulThree
  let gen : Fin 2 → Perm (ZMod 13) := ![A, B]
  have hA13 : A ^ 13 = 1 := Equiv.ext (by decide)
  have hB3 : B ^ 3 = 1 := Equiv.ext (by decide)
  have hBA : B * A = A ^ 3 * B := Equiv.ext (by decide)
  have hr : ∀ r ∈ rels, FreeGroup.lift gen r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [gen] using hA13
    · simpa [gen] using hB3
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      show B * A * B⁻¹ * (A ^ 3)⁻¹ = 1
      rw [hBA, mul_inv_cancel_right, mul_inv_cancel]
  let f := PresentedGroup.toGroup hr
  have hfa : f a = A := PresentedGroup.toGroup.of hr
  have hfb : f b = B := PresentedGroup.toGroup.of hr
  have hoA : orderOf (f a) = 13 := by
    rw [hfa]
    have hn : ¬ (0 : ZMod 13) + 1 = 0 := by decide
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    refine orderOf_eq_prime hA13 (fun h => ?_)
    have := Equiv.congr_fun h 0
    change (0 : ZMod 13) + 1 = 0 at this
    exact hn this
  have hoB : orderOf (f b) = 3 := by
    rw [hfb]
    have hn : ¬ (3 : ZMod 13) * 1 = 1 := by decide
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine orderOf_eq_prime hB3 (fun h => ?_)
    have := Equiv.congr_fun h 1
    change (3 : ZMod 13) * 1 = 1 at this
    exact hn this
  have hd : ∀ x : PresentedGroup rels, orderOf (f x) ∣ Nat.card f.range := by
    intro x
    have h := orderOf_dvd_natCard (⟨f x, x, rfl⟩ : f.range)
    rw [← Subgroup.orderOf_coe] at h
    exact h
  have h39 : 39 ∣ Nat.card f.range :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 13 3 by norm_num)
      (by have := hd a; rwa [hoA] at this) (by have := hd b; rwa [hoB] at this)
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have h1 : Nat.card f.range ≤ Nat.card (PresentedGroup rels) :=
    Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
  have h2 : 39 ≤ Nat.card f.range := Nat.le_of_dvd hpos h39
  have hcard : Nat.card (PresentedGroup rels) = 39 := le_antisymm hle (h2.trans h1)
  have hrange : f.range = Subgroup.closure {A, B} := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of rels, MonoidHom.map_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      fin_cases k
      · exact Or.inl hfa
      · exact Or.inr hfb
    · rintro (rfl | rfl)
      · exact ⟨a, ⟨0, rfl⟩, hfa⟩
      · exact ⟨b, ⟨1, rfl⟩, hfb⟩
  refine ⟨hcard, A, B, fun _ => rfl, fun _ => rfl, hA13, hB3,
    by rw [hBA, mul_inv_cancel_right], ?_⟩
  rw [← hrange]
  exact le_antisymm (h1.trans hcard.le) h2

/-! ### 07 -/

private lemma card_sylow7 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 56)
    (Q : Sylow 7 G) : Nat.card Q = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [Q.card_eq_multiplicity, hG]
  have : (56 : ℕ).factorization 7 = 1 := by
    rw [show (56 : ℕ) = 7 * 8 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rw [this, pow_one]

private lemma card_sylow2 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 56)
    (Q : Sylow 2 G) : Nat.card Q = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Q.card_eq_multiplicity, hG]
  have : (56 : ℕ).factorization 2 = 3 := by
    rw [show (56 : ℕ) = 2 ^ 3 * 7 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (n := 7) (by norm_num)]
    simp
  rw [this]
  norm_num

private lemma part07 {G : Type*} [Group G] (hG : Nat.card G = 56)
    (h8 : Nat.card (Sylow 7 G) = 8) :
    (∀ Q Q' : Sylow 7 G, Q ≠ Q' → (Q : Subgroup G) ⊓ (Q' : Subgroup G) = ⊥) ∧
    Nat.card {g : G // orderOf g = 7} = 48 ∧
    Nat.card {g : G // orderOf g ≠ 7} = 8 ∧
    (∀ P : Sylow 2 G, (P : Set G) = {g | orderOf g ≠ 7}) ∧
    Nat.card (Sylow 2 G) = 1 ∧
    (∀ P : Sylow 2 G, (P : Subgroup G).Normal) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h7p : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 : ∀ Q Q' : Sylow 7 G, Q ≠ Q' → (Q : Subgroup G) ⊓ (Q' : Subgroup G) = ⊥ := by
    intro Q Q' hne
    have hd := Subgroup.card_dvd_of_le
      (inf_le_left : (Q : Subgroup G) ⊓ (Q' : Subgroup G) ≤ Q)
    rw [card_sylow7 hG Q] at hd
    rcases (Nat.dvd_prime h7p.out).mp hd with h | h
    · exact Subgroup.card_eq_one.mp h
    · exfalso
      apply hne
      have e : (Q : Subgroup G) ⊓ (Q' : Subgroup G) = Q :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, card_sylow7 hG Q])
      have le : (Q : Subgroup G) ≤ Q' := e ▸ inf_le_right
      apply Sylow.ext
      exact Subgroup.eq_of_le_of_card_ge le (by rw [card_sylow7 hG Q, card_sylow7 hG Q'])
  have hord : ∀ (Q : Sylow 7 G) (g : G), g ∈ (Q : Subgroup G) → g ≠ 1 → orderOf g = 7 := by
    intro Q g hg hg1
    have hd := orderOf_dvd_natCard (⟨g, hg⟩ : (Q : Subgroup G))
    rw [Subgroup.orderOf_mk, card_sylow7 hG Q] at hd
    rcases (Nat.dvd_prime h7p.out).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hg1
    · exact h
  have h48 : Nat.card {g : G // orderOf g = 7} = 48 := by
    let f : (Σ Q : Sylow 7 G, {x : (Q : Subgroup G) // x ≠ 1}) → {g : G // orderOf g = 7} :=
      fun p => ⟨(p.2.1 : G), hord p.1 _ p.2.1.2 (fun h => p.2.2 (Subtype.ext h))⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨Q, x, hx⟩ ⟨Q', y, hy⟩ h
        have hxy : (x : G) = (y : G) := congrArg Subtype.val h
        have hQ : Q = Q' := by
          by_contra hne
          have : (x : G) ∈ (Q : Subgroup G) ⊓ (Q' : Subgroup G) := ⟨x.2, hxy ▸ y.2⟩
          rw [h1 Q Q' hne, Subgroup.mem_bot] at this
          exact hx (Subtype.ext this)
        subst hQ
        have : x = y := Subtype.ext hxy
        subst this
        rfl
      · rintro ⟨g, hg⟩
        have hp : IsPGroup 7 (Subgroup.zpowers g) :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
        obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
        have hgQ : g ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers g)
        have hg1 : g ≠ 1 := by
          rintro rfl
          simp at hg
        exact ⟨⟨Q, ⟨g, hgQ⟩, fun h => hg1 (congrArg Subtype.val h)⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    have : Fintype (Sylow 7 G) := Fintype.ofFinite _
    have h6 : ∀ Q : Sylow 7 G, Nat.card {x : (Q : Subgroup G) // x ≠ 1} = 6 := by
      intro Q
      classical
      have : Fintype (Q : Subgroup G) := Fintype.ofFinite _
      have hc : Fintype.card (Q : Subgroup G) = 7 := by
        rw [← Nat.card_eq_fintype_card]; exact card_sylow7 hG Q
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]
    rw [Nat.card_sigma]
    simp only [h6, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, h8, smul_eq_mul]
  have hR : Nat.card {g : G // orderOf g ≠ 7} = 8 := by
    classical
    have : Fintype G := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hG, h48]
  have hP : ∀ P : Sylow 2 G, (P : Set G) = {g | orderOf g ≠ 7} := by
    intro P
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro g hg h7
      have hd := orderOf_dvd_natCard (⟨g, hg⟩ : (P : Subgroup G))
      rw [Subgroup.orderOf_mk, card_sylow2 hG P, h7] at hd
      omega
    · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact le_of_eq (hR.trans (card_sylow2 hG P).symm)
  have hsub : Subsingleton (Sylow 2 G) := by
    refine ⟨fun P P' => ?_⟩
    apply Sylow.ext
    apply SetLike.coe_injective
    exact (hP P).trans (hP P').symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1' : Nat.card (Sylow 2 G) = 1 := Nat.card_of_subsingleton default
  refine ⟨h1, h48, hR, hP, h1', fun P => ?_⟩
  exact Sylow.normal_of_subsingleton P

private def aff (F : Type*) [Field F] : Subgroup (Perm F) where
  carrier := {σ | ∃ u : Fˣ, ∃ c : F, ∀ x, σ x = u * x + c}
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro a b ⟨u, c, ha⟩ ⟨v, d, hb⟩
    refine ⟨u * v, u * d + c, fun x => ?_⟩
    rw [Perm.mul_apply, ha, hb, Units.val_mul]
    ring
  inv_mem' := by
    rintro a ⟨u, c, ha⟩
    refine ⟨u⁻¹, -(↑u⁻¹ * c), fun x => ?_⟩
    apply a.injective
    rw [Perm.coe_inv, Equiv.apply_symm_apply, ha, mul_add, mul_neg, ← mul_assoc, ← mul_assoc,
      Units.mul_inv, one_mul, one_mul, neg_add_cancel_right]

private def affMap {F : Type*} [Field F] (u : Fˣ) (c : F) : Perm F :=
  (Units.mulLeft u).trans (Equiv.addRight c)

private lemma aff_exists : ∃ (F : Type) (_ : Field F), Nat.card F = 8 ∧
    ∃ A : Subgroup (Perm F),
      (∀ σ : Perm F, σ ∈ A ↔ ∃ u : Fˣ, ∃ c : F, ∀ x, σ x = u * x + c) ∧
      Nat.card A = 56 ∧ Nat.card (Sylow 7 A) = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h7p : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let F := GaloisField 2 3
  have hF : Nat.card F = 8 := by
    rw [GaloisField.card 2 3 (by norm_num)]
    norm_num
  refine ⟨F, inferInstance, hF, aff F, fun σ => Iff.rfl, ?_⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have hU : Nat.card Fˣ = 7 := by
    rw [Nat.card_units, hF]
  let e : Fˣ × F → aff F := fun p => ⟨affMap p.1 p.2, p.1, p.2, fun _ => rfl⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨u, c⟩ ⟨v, d⟩ h
      have h' : ∀ x : F, (u : F) * x + c = v * x + d := fun x =>
        Equiv.congr_fun (congrArg Subtype.val h) x
      have h0 := h' 0
      have h1 := h' 1
      simp only [mul_zero, zero_add, mul_one] at h0 h1
      subst h0
      have : u = v := Units.ext (add_right_cancel h1)
      rw [this]
    · rintro ⟨σ, u, c, hσ⟩
      exact ⟨(u, c), Subtype.ext (Equiv.ext fun x => (hσ x).symm)⟩
  have hA : Nat.card (aff F) = 56 := by
    rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_prod, hU, hF]
  refine ⟨hA, ?_⟩
  have hmod := card_sylow_modEq_one 7 (aff F)
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 7 (aff F)))
  have hidx : (Q : Subgroup (aff F)).index = 8 := by
    have := (Q : Subgroup (aff F)).card_mul_index
    rw [card_sylow7 hA Q, hA] at this
    omega
  have hdvd : Nat.card (Sylow 7 (aff F)) ∣ 8 := hidx ▸ Q.card_dvd_index
  have hne1 : Nat.card (Sylow 7 (aff F)) ≠ 1 := by
    intro h
    have : Subsingleton (Sylow 7 (aff F)) := (Nat.card_eq_one_iff_unique.mp h).1
    have hQn : (Q : Subgroup (aff F)).Normal := Sylow.normal_of_subsingleton Q
    obtain ⟨u, hu⟩ : ∃ u : Fˣ, u ≠ 1 := by
      have : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne 1
    have hu7 : u ^ 7 = 1 := by
      rw [← hU]; exact pow_card_eq_one'
    let m : aff F := e (u, 0)
    let t : aff F := e (1, 1)
    have hmpow : ∀ (n : ℕ) (x : F), ((m ^ n : aff F) : Perm F) x = (u : F) ^ n * x := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ, Subgroup.coe_mul, Perm.mul_apply, ih]
        show (u : F) ^ n * ((u : F) * x + 0) = _
        rw [add_zero, pow_succ, mul_assoc]
    have hm7 : m ^ 7 = 1 := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      rw [hmpow, ← Units.val_pow_eq_pow_val, hu7]
      simp
    have hm1 : m ≠ 1 := by
      intro h1
      apply hu
      apply Units.ext
      have := Equiv.congr_fun (congrArg Subtype.val h1) 1
      change (u : F) * 1 + 0 = 1 at this
      simpa using this
    have hom : orderOf m = 7 := orderOf_eq_prime hm7 hm1
    have hp : IsPGroup 7 (Subgroup.zpowers m) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hom, pow_one])
    obtain ⟨Q', hQ'⟩ := hp.exists_le_sylow
    have hmQ : m ∈ (Q : Subgroup (aff F)) := by
      rw [Subsingleton.elim Q Q']
      exact hQ' (Subgroup.mem_zpowers m)
    have hZ : Subgroup.zpowers m = (Q : Subgroup (aff F)) :=
      Subgroup.eq_of_le_of_card_ge (by rwa [Subgroup.zpowers_le])
        (by rw [Nat.card_zpowers, hom, card_sylow7 hA Q])
    have hc := hQn.conj_mem m hmQ t
    rw [← hZ] at hc
    have hfix : ∀ y ∈ Subgroup.zpowers m, (y : Perm F) 0 = 0 := by
      intro y hy
      have : Subgroup.zpowers m ≤
          (MulAction.stabilizer (Perm F) (0 : F)).comap (aff F).subtype := by
        rw [Subgroup.zpowers_le]
        show (u : F) * 0 + 0 = 0
        simp
      exact this hy
    have h0 := hfix _ hc
    have ht0 : ((t⁻¹ : aff F) : Perm F) 0 = -1 := by
      apply (t : Perm F).injective
      rw [Subgroup.coe_inv, Perm.coe_inv, Equiv.apply_symm_apply]
      show (0 : F) = ((1 : Fˣ) : F) * (-1) + 1
      simp
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Perm.mul_apply, Perm.mul_apply, ht0] at h0
    change ((1 : Fˣ) : F) * ((u : F) * (-1) + 0) + 1 = 0 at h0
    rw [Units.val_one, one_mul, add_zero, mul_neg_one, neg_add_eq_zero] at h0
    exact hu (Units.ext h0)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  unfold Nat.ModEq at hmod
  interval_cases h : Nat.card (Sylow 7 (aff F)) <;> omega

/-- x.tech.compare-sizes-to-force-equality.07.solution -/
theorem sol07 :
    (∀ (G : Type*) [Group G], Nat.card G = 56 → Nat.card (Sylow 7 G) = 8 →
      (∀ Q Q' : Sylow 7 G, Q ≠ Q' → (Q : Subgroup G) ⊓ (Q' : Subgroup G) = ⊥) ∧
      Nat.card {g : G // orderOf g = 7} = 48 ∧
      Nat.card {g : G // orderOf g ≠ 7} = 8 ∧
      (∀ P : Sylow 2 G, (P : Set G) = {g | orderOf g ≠ 7}) ∧
      Nat.card (Sylow 2 G) = 1 ∧
      (∀ P : Sylow 2 G, (P : Subgroup G).Normal)) ∧
    (∃ (F : Type) (_ : Field F), Nat.card F = 8 ∧
      ∃ A : Subgroup (Perm F),
        (∀ σ : Perm F, σ ∈ A ↔ ∃ u : Fˣ, ∃ c : F, ∀ x, σ x = u * x + c) ∧
        Nat.card A = 56 ∧ Nat.card (Sylow 7 A) = 8) :=
  ⟨fun _ _ hG h8 => part07 hG h8, aff_exists⟩

/-! ### 08 -/

private lemma comm_of_card_le_five {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    ∀ a b : G, a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
    intro p hp hc a b
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hc
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  intro a b
  interval_cases hn : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hn).1
    exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two rfl a b
  · exact cyc 3 Nat.prime_three rfl a b
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [hn]; norm_num)
    exact mul_comm' a b
  · exact cyc 5 (by norm_num) rfl a b

/-- x.tech.compare-sizes-to-force-equality.08.solution -/
theorem sol08 :
    (∃ H K : Subgroup (Perm (Fin 3)), H = alternatingGroup (Fin 3) ∧
      K = Subgroup.zpowers (swap 0 1) ∧
      H ⊓ K = ⊥ ∧ Nat.card H = 3 ∧ Nat.card K = 2 ∧
      Nat.card H * Nat.card K = Nat.card (Perm (Fin 3)) ∧
      (∀ x y : H × K, x * y = y * x) ∧
      ¬ Nonempty (Perm (Fin 3) ≃* H × K) ∧
      (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) = Set.univ ∧
      (¬ ∃ f : H × K →* Perm (Fin 3), ∀ x, f x = (x.1 : Perm (Fin 3)) * x.2) ∧
      ¬ K.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ H K : Subgroup G,
      H ⊓ K = ⊥ → Nat.card H * Nat.card K = Nat.card G →
      (∀ a b : G, a * b = b * a) ∧ H.Normal ∧ K.Normal ∧ Nonempty (G ≃* H × K)) := by
  constructor
  swap
  · intro G _ _ h5 H K hi hc
    have comm := comm_of_card_le_five h5
    have nor : ∀ L : Subgroup G, L.Normal := fun L =>
      ⟨fun n hn g => by rw [comm g n, mul_inv_cancel_right]; exact hn⟩
    refine ⟨comm, nor H, nor K, ?_⟩
    let f : H × K →* G :=
      { toFun := fun x => (x.1 : G) * x.2
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
          rw [mul_assoc, mul_assoc, ← mul_assoc (y.1 : G), comm (y.1 : G), mul_assoc] }
    have hinj : Function.Injective f :=
      Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hi)
    have hbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Nat.card_prod, hc]⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  set H := alternatingGroup (Fin 3)
  set K := Subgroup.zpowers (swap (0 : Fin 3) 1)
  have hH : Nat.card H = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hK : Nat.card K = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hS : Nat.card (Perm (Fin 3)) = 6 := by
    simp [Fintype.card_perm, Nat.factorial]
  have hi : H ⊓ K = ⊥ := by
    refine disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard ?_)
    rw [hH, hK]
    norm_num
  have hc : Nat.card H * Nat.card K = Nat.card (Perm (Fin 3)) := by rw [hH, hK, hS]
  have hcomm : ∀ x y : H × K, x * y = y * x := by
    intro x y
    have h1 := comm_of_card_le_five (G := H) (by omega) x.1 y.1
    have h2 := comm_of_card_le_five (G := K) (by omega) x.2 y.2
    exact Prod.ext h1 h2
  have hnc : ¬ ∀ a b : Perm (Fin 3), a * b = b * a := by decide
  refine ⟨H, K, rfl, rfl, hi, hH, hK, hc, hcomm, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    apply hnc
    intro a b
    apply e.injective
    rw [map_mul, map_mul, hcomm]
  · have hinj : Function.Injective (fun x : H × K => (x.1 : Perm (Fin 3)) * x.2) :=
      Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hi)
    have hbij := (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Nat.card_prod, hc]⟩
    rw [Set.eq_univ_iff_forall]
    intro g
    obtain ⟨⟨a, b⟩, h⟩ := hbij.2 g
    exact ⟨a, a.2, b, b.2, h⟩
  · rintro ⟨f, hf⟩
    have hinj : Function.Injective f := by
      have : (f : H × K → Perm (Fin 3)) = fun x => (x.1 : Perm (Fin 3)) * x.2 := funext hf
      rw [this]
      exact Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hi)
    have hbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Nat.card_prod, hc]⟩
    apply hnc
    intro a b
    obtain ⟨x, rfl⟩ := hbij.2 a
    obtain ⟨y, rfl⟩ := hbij.2 b
    rw [← map_mul, ← map_mul, hcomm]
  · intro hn
    have h := hn.conj_mem (swap 0 1) (Subgroup.mem_zpowers _) (swap 1 2)
    have h2 : ∀ y ∈ K, y = 1 ∨ y = swap 0 1 := by
      intro y hy
      obtain ⟨n, rfl⟩ := hy
      have hs : (swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
      show (swap (0 : Fin 3) 1) ^ n = 1 ∨ (swap (0 : Fin 3) 1) ^ n = swap 0 1
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left
        rw [zpow_mul, hs, one_zpow]
      · right
        rw [zpow_add, zpow_mul, hs, one_zpow, one_mul, zpow_one]
    rcases h2 _ h with h3 | h3 <;> revert h3 <;> decide

/-! ### 09 -/

/-- x.tech.compare-sizes-to-force-equality.09.solution -/
theorem sol09 :
    (∀ (G : Type*) [Group G] (φ : G →* G), φ.comp φ = φ →
      φ.ker ⊓ φ.range = ⊥ ∧
      (φ.ker : Set G) * (φ.range : Set G) = Set.univ ∧
      (∀ g : G, g * (φ g)⁻¹ ∈ φ.ker ∧ φ g ∈ φ.range ∧ g = (g * (φ g)⁻¹) * φ g) ∧
      (Finite G → Nat.card φ.ker * Nat.card φ.range = Nat.card G)) ∧
    (∃ φ : Perm (Fin 3) →* Perm (Fin 3),
      (∀ σ, φ σ = if Perm.sign σ = 1 then 1 else swap 0 1) ∧ φ.comp φ = φ ∧
      φ.ker = alternatingGroup (Fin 3) ∧ φ.range = Subgroup.zpowers (swap 0 1)) := by
  constructor
  · intro G _ φ hφ
    have hid : ∀ y, φ (φ y) = φ y := fun y => DFunLike.congr_fun hφ y
    have h1 : φ.ker ⊓ φ.range = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hk, y, rfl⟩
      rw [Subgroup.mem_bot, ← hid y]
      exact hk
    have h3 : ∀ g : G, g * (φ g)⁻¹ ∈ φ.ker ∧ φ g ∈ φ.range ∧ g = (g * (φ g)⁻¹) * φ g := by
      intro g
      refine ⟨?_, ⟨g, rfl⟩, by group⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hid, mul_inv_cancel]
    refine ⟨h1, ?_, h3, fun _ => ?_⟩
    · rw [Set.eq_univ_iff_forall]
      intro g
      exact ⟨_, (h3 g).1, _, (h3 g).2.1, (h3 g).2.2.symm⟩
    · rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  · let φ : Perm (Fin 3) →* Perm (Fin 3) :=
      { toFun := fun σ => if Perm.sign σ = 1 then 1 else swap 0 1
        map_one' := by simp
        map_mul' := by decide }
    have hφ : ∀ σ, φ σ = if Perm.sign σ = 1 then 1 else swap 0 1 := fun _ => rfl
    have h01 : (swap (0 : Fin 3) 1) ≠ 1 := by decide
    refine ⟨φ, hφ, ?_, ?_, ?_⟩
    · apply MonoidHom.ext
      show ∀ σ, φ (φ σ) = φ σ
      decide
    · ext σ
      rw [MonoidHom.mem_ker, Perm.mem_alternatingGroup, hφ]
      split_ifs with h
      · simp [h]
      · simp [h, h01]
    · apply le_antisymm
      · rintro x ⟨σ, rfl⟩
        rw [hφ]
        split_ifs
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      · rw [Subgroup.zpowers_le]
        refine ⟨swap 0 1, ?_⟩
        rw [hφ, ite_eq_right (by decide)]

end Arche.Lessons.Sol.L8.B58
