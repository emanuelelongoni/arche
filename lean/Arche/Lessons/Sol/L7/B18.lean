import Arche.Lessons.Astra.ClassificationListUpTo1.Assembly
import Mathlib

/-!
Witnesses of ten false claims on the classification of small groups.
-/

namespace Arche.Lessons.Sol.L7.B18

universe u v

open Subgroup
open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ
open Arche.Lessons.Astra.ClassificationListUpTo1 Arche.Lessons.Astra.ZooPlan1.Statistics

/-- `grp.classification.false-nonabelian-order-30-centreless.witness` -/
theorem order30_centre :
    (Nat.card (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)) = 30 ∧
      (¬ ∀ x y : Multiplicative (ZMod 5) × Equiv.Perm (Fin 3), x * y = y * x) ∧
      center (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)) = (⊤ : Subgroup _).prod ⊥ ∧
      Nat.card (center (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3))) = 5) ∧
    (Nat.card (Multiplicative (ZMod 3) × DihedralGroup 5) = 30 ∧
      (¬ ∀ x y : Multiplicative (ZMod 3) × DihedralGroup 5, x * y = y * x) ∧
      center (Multiplicative (ZMod 3) × DihedralGroup 5) = (⊤ : Subgroup _).prod ⊥ ∧
      Nat.card (center (Multiplicative (ZMod 3) × DihedralGroup 5)) = 3) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G], Nat.card G = 30 →
      (¬ ∀ x y : G, x * y = y * x) → center G = ⊥ := by
  have c1 : Nat.card (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)) = 30 := by
    rw [Nat.card_eq_fintype_card]; decide
  have n1 : ¬ ∀ x y : Multiplicative (ZMod 5) × Equiv.Perm (Fin 3), x * y = y * x := by decide
  have z1 : center (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)) = (⊤ : Subgroup _).prod ⊥ := by
    have key : ∀ x : Multiplicative (ZMod 5) × Equiv.Perm (Fin 3),
        (∀ g, g * x = x * g) ↔ x.2 = 1 := by decide
    ext x
    rw [mem_center_iff, mem_prod, mem_bot, key]; simp
  have k1 : Nat.card (center (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3))) = 5 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card (Multiplicative (ZMod 3) × DihedralGroup 5) = 30 := by
    rw [Nat.card_eq_fintype_card]; decide
  have n2 : ¬ ∀ x y : Multiplicative (ZMod 3) × DihedralGroup 5, x * y = y * x := by decide
  have z2 : center (Multiplicative (ZMod 3) × DihedralGroup 5) = (⊤ : Subgroup _).prod ⊥ := by
    have key : ∀ x : Multiplicative (ZMod 3) × DihedralGroup 5,
        (∀ g, g * x = x * g) ↔ x.2 = 1 := by decide
    ext x
    rw [mem_center_iff, mem_prod, mem_bot, key]; simp
  have k2 : Nat.card (center (Multiplicative (ZMod 3) × DihedralGroup 5)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨c1, n1, z1, k1⟩, ⟨c2, n2, z2, k2⟩, fun h => ?_⟩
  have := h _ c1 n1
  rw [this] at k1
  simp at k1

/-- The subgroups of the quaternion group of order 8. -/
lemma q8_subgroups (H : Subgroup (QuaternionGroup 2)) :
    H = ⊥ ∨ H = zpowers (.a 2) ∨ H = zpowers (.a 1) ∨ H = zpowers (.xa 0) ∨
      H = zpowers (.xa 1) ∨ H = ⊤ := by
  have top : ∀ x y : QuaternionGroup 2, x ∈ H → y ∈ H →
      (∀ z : QuaternionGroup 2, ∃ m n : Fin 4, z = x ^ (m : ℕ) * y ^ (n : ℕ)) → H = ⊤ := by
    intro x y hx hy gen
    refine (eq_top_iff' H).2 fun z => ?_
    obtain ⟨m, n, rfl⟩ := gen z
    exact H.mul_mem (H.pow_mem hx _) (H.pow_mem hy _)
  have cyc : ∀ x : QuaternionGroup 2, x ∈ H → (∀ z ∈ H, ∃ n : Fin 4, z = x ^ (n : ℕ)) →
      H = zpowers x := by
    intro x hx h
    refine le_antisymm (fun z hz => ?_) (zpowers_le.2 hx)
    obtain ⟨n, rfl⟩ := h z hz
    exact pow_mem (mem_zpowers x) _
  have inv3 : ∀ x y : QuaternionGroup 2, y = x ^ 3 → x ∈ H → y ∈ H :=
    fun x y e hx => e ▸ H.pow_mem hx 3
  have kinds : ∀ z : QuaternionGroup 2, z = 1 ∨ z = .a 2 ∨
      (z = .a 1 ∨ .a 1 = z ^ 3) ∨ (z = .xa 0 ∨ .xa 0 = z ^ 3) ∨
      (z = .xa 1 ∨ .xa 1 = z ^ 3) := by decide
  have mem : ∀ x z : QuaternionGroup 2, z ∈ H → (z = x ∨ x = z ^ 3) → x ∈ H := by
    rintro x z hz (rfl | e)
    · exact hz
    · exact inv3 z x e hz
  by_cases hi : (.a 1 : QuaternionGroup 2) ∈ H
  · by_cases hj : (.xa 0 : QuaternionGroup 2) ∈ H
    · exact .inr (.inr (.inr (.inr (.inr (top _ _ hi hj (by decide))))))
    by_cases hk : (.xa 1 : QuaternionGroup 2) ∈ H
    · exact .inr (.inr (.inr (.inr (.inr (top _ _ hi hk (by decide))))))
    refine .inr (.inr (.inl (cyc _ hi fun z hz => ?_)))
    have : ∀ z : QuaternionGroup 2, (∃ n : Fin 4, z = (.a 1) ^ (n : ℕ)) ∨
        (z = .xa 0 ∨ .xa 0 = z ^ 3) ∨ (z = .xa 1 ∨ .xa 1 = z ^ 3) := by decide
    rcases this z with h | h | h
    · exact h
    · exact absurd (mem _ _ hz h) hj
    · exact absurd (mem _ _ hz h) hk
  by_cases hj : (.xa 0 : QuaternionGroup 2) ∈ H
  · by_cases hk : (.xa 1 : QuaternionGroup 2) ∈ H
    · exact .inr (.inr (.inr (.inr (.inr (top _ _ hj hk (by decide))))))
    refine .inr (.inr (.inr (.inl (cyc _ hj fun z hz => ?_))))
    have : ∀ z : QuaternionGroup 2, (∃ n : Fin 4, z = (.xa 0) ^ (n : ℕ)) ∨
        (z = .a 1 ∨ .a 1 = z ^ 3) ∨ (z = .xa 1 ∨ .xa 1 = z ^ 3) := by decide
    rcases this z with h | h | h
    · exact h
    · exact absurd (mem _ _ hz h) hi
    · exact absurd (mem _ _ hz h) hk
  by_cases hk : (.xa 1 : QuaternionGroup 2) ∈ H
  · refine .inr (.inr (.inr (.inr (.inl (cyc _ hk fun z hz => ?_)))))
    have : ∀ z : QuaternionGroup 2, (∃ n : Fin 4, z = (.xa 1) ^ (n : ℕ)) ∨
        (z = .a 1 ∨ .a 1 = z ^ 3) ∨ (z = .xa 0 ∨ .xa 0 = z ^ 3) := by decide
    rcases this z with h | h | h
    · exact h
    · exact absurd (mem _ _ hz h) hi
    · exact absurd (mem _ _ hz h) hj
  have small : ∀ z ∈ H, z = 1 ∨ z = .a 2 := by
    intro z hz
    rcases kinds z with h | h | h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd (mem _ _ hz h) hi
    · exact absurd (mem _ _ hz h) hj
    · exact absurd (mem _ _ hz h) hk
  by_cases h2 : (.a 2 : QuaternionGroup 2) ∈ H
  · refine .inr (.inl (cyc _ h2 fun z hz => ?_))
    rcases small z hz with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  refine .inl ((eq_bot_iff_forall H).2 fun z hz => ?_)
  rcases small z hz with h | rfl
  · exact h
  · exact absurd hz h2

/-- A group of order 6 which is not commutative is the symmetric group on three letters. -/
lemma six {G : Type*} [Group G] [Finite G] (h6 : Nat.card G = 6)
    (nc : ¬ ∀ x y : G, x * y = y * x) :
    ∃ b : G, ¬ (zpowers b).Normal ∧ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h6]; decide)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; decide)
  have hH : Nat.card (zpowers b) = 2 := by rw [Nat.card_zpowers, hb]
  have nn : ¬ (zpowers b).Normal := by
    intro N
    apply nc
    have central : ∀ g : G, Commute g b := by
      intro g
      have m := N.conj_mem b (mem_zpowers b) g
      have e : ∀ x ∈ zpowers b, x = 1 ∨ x = b := by
        intro x hx
        by_contra c
        push Not at c
        have s : ({1, b, x} : Set G) ⊆ (zpowers b : Set G) := by
          rintro y (rfl | rfl | rfl)
          exacts [one_mem _, mem_zpowers _, hx]
        have le := Set.ncard_le_ncard s (Set.toFinite _)
        have b1 : b ≠ 1 := by
          intro h; rw [h, orderOf_one] at hb; omega
        have three : ({1, b, x} : Set G).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm c.2)]
          simp [Ne.symm b1, Ne.symm c.1]
        rw [three, ← Nat.card_coe_set_eq] at le
        change 3 ≤ Nat.card (zpowers b) at le
        omega
      rcases e _ m with h | h
      · have : b = 1 := by
          have := congrArg (fun z => g⁻¹ * z * g) h
          simpa [mul_assoc] using this
        rw [this, orderOf_one] at hb; omega
      · exact mul_inv_eq_iff_eq_mul.1 h
    have o : orderOf (a * b) = 6 := by
      rw [(central a).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide), ha, hb]
    have : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (by rw [o, h6])
    exact fun x y => (IsCyclic.commGroup (α := G)).mul_comm x y
  refine ⟨b, nn, ?_⟩
  set H := zpowers b with hHdef
  have idx : Nat.card (G ⧸ H) = 3 := by
    have := H.card_mul_index
    rw [hH, h6, index] at this; omega
  have inj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← normalCore_eq_ker]
    have d : Nat.card H.normalCore ∣ 2 := hH ▸ card_dvd_of_le H.normalCore_le
    rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
    · exact card_eq_one.1 h
    · have : H.normalCore = H := eq_of_le_of_card_ge H.normalCore_le (by rw [hH, h])
      exact absurd (this ▸ H.normalCore_normal) nn
  have bij : Function.Bijective (MulAction.toPermHom G (G ⧸ H)) :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨inj, by rw [h6, Nat.card_perm, idx]; rfl⟩
  exact ⟨(MulEquiv.ofBijective _ bij).trans (Finite.equivFinOfCardEq idx).permCongrHom⟩

/-- `grp.classification.false-normal-subgroups-force-abelian.witness` -/
theorem q8_all_normal :
    (∀ H : Subgroup (QuaternionGroup 2), H = ⊥ ∨ H = zpowers (.a 2) ∨ H = zpowers (.a 1) ∨
      H = zpowers (.xa 0) ∨ H = zpowers (.xa 1) ∨ H = ⊤) ∧
    (center (QuaternionGroup 2) = zpowers (.a 2) ∧
      (zpowers (.a 1 : QuaternionGroup 2)).index = 2 ∧
      (zpowers (.xa 0 : QuaternionGroup 2)).index = 2 ∧
      (zpowers (.xa 1 : QuaternionGroup 2)).index = 2) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
    ((.a 1 : QuaternionGroup 2) * .xa 0 ≠ .xa 0 * .a 1) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → (∀ H : Subgroup G, H.Normal) →
      ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → (¬ ∀ x y : G, x * y = y * x) →
      Nonempty (G ≃* Equiv.Perm (Fin 3))) ∧
    (¬ (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).Normal) ∧
    (¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal) ∧
    ¬ ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ x y : G, x * y = y * x := by
  have normal : ∀ H : Subgroup (QuaternionGroup 2), H.Normal := by
    intro H
    refine ⟨fun x hx g => ?_⟩
    have : ∀ x g : QuaternionGroup 2, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x ^ 3 := by decide
    rcases this x g with h | h
    · rwa [h]
    · rw [h]; exact H.pow_mem hx 3
  have small : ∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → Nat.card G ≠ 6 →
      ∀ x y : G, x * y = y * x := by
    intro G _ _ lt ne6 x y
    have pos : 0 < Nat.card G := Nat.card_pos
    have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → x * y = y * x := by
      intro p hp h
      have : Fact p.Prime := ⟨hp⟩
      have := isCyclic_of_prime_card h
      exact (IsCyclic.commGroup (α := G)).mul_comm x y
    obtain h | h | h | h | h | h : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
        Nat.card G = 4 ∨ Nat.card G = 5 ∨ Nat.card G = 7 := by omega
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
      exact Subsingleton.elim _ _
    · exact cyc 2 Nat.prime_two h
    · exact cyc 3 Nat.prime_three h
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [h]; rfl)).mul_comm x y
    · exact cyc 5 Nat.prime_five h
    · exact cyc 7 (by decide) h
  have swapnn : ¬ (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).Normal := by
    intro N
    have m := N.conj_mem _ (mem_zpowers _) (Equiv.swap 1 2)
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 m)
    have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ 2 = 1 := by decide
    rw [← Nat.div_add_mod n 2] at hn
    simp only [pow_add, pow_mul, h2, one_pow, one_mul] at hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at hn <;> revert hn <;> decide
  have d4nn : ¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal := by
    intro N
    have m := N.conj_mem _ (mem_zpowers _) (.r 1)
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 m)
    have h2 : (.sr 0 : DihedralGroup 4) ^ 2 = 1 := by decide
    rw [← Nat.div_add_mod n 2] at hn
    simp only [pow_add, pow_mul, h2, one_pow, one_mul] at hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at hn <;> revert hn <;> decide
  refine ⟨q8_subgroups, ⟨?_, ?_, ?_, ?_⟩, normal, by decide, ?_, ?_, swapnn, d4nn, ?_⟩
  · have key : ∀ x : QuaternionGroup 2, (∀ g, g * x = x * g) → x = 1 ∨ x = .a 2 := by decide
    have c : ∀ g : QuaternionGroup 2, g * .a 2 = .a 2 * g := by decide
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 (mem_center_iff.2 c))
    rcases key x (mem_center_iff.1 hx) with rfl | rfl
    exacts [one_mem _, mem_zpowers _]
  · have o : orderOf (.a 1 : QuaternionGroup 2) = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have := (zpowers (.a 1 : QuaternionGroup 2)).card_mul_index
    rw [Nat.card_zpowers, o, Nat.card_eq_fintype_card (α := QuaternionGroup 2),
      QuaternionGroup.card] at this
    omega
  · have o : orderOf (.xa 0 : QuaternionGroup 2) = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have := (zpowers (.xa 0 : QuaternionGroup 2)).card_mul_index
    rw [Nat.card_zpowers, o, Nat.card_eq_fintype_card (α := QuaternionGroup 2),
      QuaternionGroup.card] at this
    omega
  · have o : orderOf (.xa 1 : QuaternionGroup 2) = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have := (zpowers (.xa 1 : QuaternionGroup 2)).card_mul_index
    rw [Nat.card_zpowers, o, Nat.card_eq_fintype_card (α := QuaternionGroup 2),
      QuaternionGroup.card] at this
    omega
  · intro G _ _ lt normals x y
    by_cases h6 : Nat.card G = 6
    · by_contra c
      obtain ⟨b, nn, _⟩ := six h6 (fun h => c (h x y))
      exact nn (normals _)
    · exact small G lt h6 x y
  · intro G _ _ lt nc
    by_cases h6 : Nat.card G = 6
    · exact (six h6 nc).choose_spec.2
    · exact absurd (small G lt h6) nc
  · intro h
    exact absurd (h (QuaternionGroup 2) normal (.a 1) (.xa 0)) (by decide)

/-- Every group of order 15 is cyclic. -/
lemma cyc15 (G : Type*) [Group G] (h : Nat.card G = 15) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨i, ⟨e⟩, -⟩ := Assembly.certificate.2.1 G (by omega)
  have s : Shared.size i = 15 := by
    rw [← Shared.card, ← Nat.card_congr e.toEquiv, h]
  have : i = 27 := (by decide : ∀ i, Shared.size i = 15 → i = 27) i s
  subst this
  have : IsCyclic (Shared.M 27) := by
    change IsCyclic (Multiplicative (ZMod 15))
    infer_instance
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- `grp.classification.false-one-group-iff-prime.witness` -/
theorem fifteen :
    ¬ Nat.Prime 15 ∧
    (∀ (G : Type*) [Group G], Nat.card G = 15 → IsCyclic G) ∧
    (∀ n : ℕ, 1 < n → n < 15 → ¬ n.Prime → ∃ (G H : GrpCat.{0}),
      Nat.card G = n ∧ Nat.card H = n ∧ ¬ Nonempty (G ≃* H)) ∧
    (∀ a b : ℕ, a.Coprime b →
      Nonempty (Multiplicative (ZMod a) × Multiplicative (ZMod b) ≃*
        Multiplicative (ZMod (a * b)))) ∧
    ¬ ∀ n : ℕ, 1 < n →
      (∀ (G H : Type) [Group G] [Group H], Nat.card G = n → Nat.card H = n → Nonempty (G ≃* H)) →
      n.Prime := by
  refine ⟨by norm_num, fun G _ h => cyc15 G h, ?_, ?_, ?_⟩
  · intro n h1 h15 np
    have two : ∀ i j : Fin 28, Shared.size i = n → Shared.size j = n → i ≠ j →
        ∃ (G H : GrpCat.{0}), Nat.card G = n ∧ Nat.card H = n ∧ ¬ Nonempty (G ≃* H) :=
      fun i j hi hj ne => ⟨Shared.M i, Shared.M j, (Shared.card i).trans hi,
        (Shared.card j).trans hj, fun ⟨e⟩ => ne (Assembly.distinct e)⟩
    have p2 : n ≠ 2 := fun h => np (h ▸ Nat.prime_two)
    have p3 : n ≠ 3 := fun h => np (h ▸ Nat.prime_three)
    have p5 : n ≠ 5 := fun h => np (h ▸ Nat.prime_five)
    have p7 : n ≠ 7 := fun h => np (h ▸ by norm_num)
    have p11 : n ≠ 11 := fun h => np (h ▸ by norm_num)
    have p13 : n ≠ 13 := fun h => np (h ▸ by norm_num)
    obtain h | h | h | h | h | h | h : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨
        n = 14 := by omega
    all_goals subst n
    all_goals first
      | exact two 3 4 rfl rfl (by decide)
      | exact two 6 7 rfl rfl (by decide)
      | exact two 9 10 rfl rfl (by decide)
      | exact two 14 15 rfl rfl (by decide)
      | exact two 16 17 rfl rfl (by decide)
      | exact two 19 20 rfl rfl (by decide)
      | exact two 25 26 rfl rfl (by decide)
  · intro a b h
    exact ⟨(MulEquiv.prodMultiplicative (G := ZMod a) (H := ZMod b)).symm.trans
      (ZMod.chineseRemainder h).symm.toAddEquiv.toMultiplicative⟩
  · intro h
    have : Nat.Prime 15 := by
      refine h 15 (by norm_num) fun G H _ _ hG hH => ?_
      have := cyc15 G hG
      have := cyc15 H hH
      exact ⟨mulEquivOfCyclicCardEq (hG.trans hH.symm)⟩
    norm_num at this

section S5

private abbrev c3 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev t2 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
private abbrev u2 : Equiv.Perm (Fin 5) := Equiv.swap 3 4

private def f6 : DihedralGroup 6 →* Equiv.Perm (Fin 5) :=
  MonoidHom.mk' (fun x => match x with
    | .r i => (c3 * u2) ^ i.val
    | .sr i => t2 * (c3 * u2) ^ i.val) (by set_option maxRecDepth 20000 in decide)

private def f3 : DihedralGroup 3 →* Equiv.Perm (Fin 5) :=
  MonoidHom.mk' (fun x => match x with
    | .r i => c3 ^ i.val
    | .sr i => t2 * c3 ^ i.val) (by set_option maxRecDepth 20000 in decide)

/-- `grp.classification.false-order-12-in-s5-is-a4.witness` -/
theorem s5_order12 :
    let K : Subgroup (Equiv.Perm (Fin 5)) := closure {c3, t2, u2}
    let S : Subgroup (Equiv.Perm (Fin 5)) := closure {c3, t2}
    (Nat.card S = 6 ∧ Commute u2 c3 ∧ Commute u2 t2 ∧ u2 ∉ S) ∧
    Nat.card K = 12 ∧ c3 * u2 ∈ K ∧ orderOf (c3 * u2) = 6 ∧
    (∀ x : alternatingGroup (Fin 4), orderOf x ≠ 6) ∧
    Nonempty (DihedralGroup 6 ≃* K) ∧
    ¬ Nonempty (K ≃* alternatingGroup (Fin 4)) ∧
    ¬ ∀ H : Subgroup (Equiv.Perm (Fin 5)), Nat.card H = 12 →
      Nonempty (H ≃* alternatingGroup (Fin 4)) := by
  intro K S
  have hc : c3 ∈ K := subset_closure (by simp)
  have ht : t2 ∈ K := subset_closure (by simp)
  have hu : u2 ∈ K := subset_closure (by simp)
  have r6 : f6.range = K := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      cases x with
      | r i => exact pow_mem (mul_mem hc hu) _
      | sr i => exact mul_mem ht (pow_mem (mul_mem hc hu) _)
    · refine (closure_le _).2 ?_
      have : ∀ g ∈ [c3, t2, u2], ∃ x, f6 x = g := by
        set_option maxRecDepth 20000 in decide
      rintro g (rfl | rfl | rfl)
      exacts [this _ (by simp), this _ (by simp), this _ (by simp)]
  have r3 : f3.range = S := by
    have hc' : c3 ∈ S := subset_closure (by simp)
    have ht' : t2 ∈ S := subset_closure (by simp)
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      cases x with
      | r i => exact pow_mem hc' _
      | sr i => exact mul_mem ht' (pow_mem hc' _)
    · refine (closure_le _).2 ?_
      have : ∀ g ∈ [c3, t2], ∃ x, f3 x = g := by
        set_option maxRecDepth 20000 in decide
      rintro g (rfl | rfl)
      exacts [this _ (by simp), this _ (by simp)]
  have i6 : Function.Injective f6 := by
    set_option maxRecDepth 20000 in unfold Function.Injective; decide
  have i3 : Function.Injective f3 := by
    unfold Function.Injective; decide
  have e6 : DihedralGroup 6 ≃* K :=
    (MonoidHom.ofInjective i6).trans (MulEquiv.subgroupCongr r6)
  have e3 : DihedralGroup 3 ≃* S :=
    (MonoidHom.ofInjective i3).trans (MulEquiv.subgroupCongr r3)
  have cardK : Nat.card K = 12 := by
    rw [← Nat.card_congr e6.toEquiv, DihedralGroup.nat_card]
  have o : orderOf (c3 * u2) = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  have no6 : ∀ x : alternatingGroup (Fin 4), orderOf x ≠ 6 := by
    intro x h
    have test : ∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide
    rcases test x with p | p <;>
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one p) <;> omega
  have niso : ¬ Nonempty (K ≃* alternatingGroup (Fin 4)) := by
    rintro ⟨e⟩
    apply no6 (e ⟨c3 * u2, mul_mem hc hu⟩)
    rw [e.orderOf_eq, orderOf_mk, o]
  refine ⟨⟨?_, by unfold Commute SemiconjBy; decide, by unfold Commute SemiconjBy; decide, ?_⟩,
    cardK, mul_mem hc hu, o, no6, ⟨e6⟩, niso, fun h => niso (h K cardK)⟩
  · rw [← Nat.card_congr e3.toEquiv, DihedralGroup.nat_card]
  · rw [← r3]
    rintro ⟨x, hx⟩
    revert x
    decide

end S5

/-- A Sylow 3-subgroup of a group of order 12 has order 3. -/
lemma syl {G : Type*} [Group G] (h : Nat.card G = 12) (P : Sylow 3 G) : Nat.card P = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have fac : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]
  rw [P.card_eq_multiplicity, h, fac, pow_one]

/-- `grp.classification.false-order-12-normal-sylow-3.witness` -/
theorem a4_sylow :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} = 4 ∧
      ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 3 → ¬ H.Normal) ∧
    (∀ (G : Type v) [Group G], Nat.card G = 12 →
      (¬ ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3) →
      Nonempty (G ≃* alternatingGroup (Fin 4))) ∧
    (∀ (p q : ℕ), p.Prime → q.Prime → q < p → ∀ (G : Type*) [Group G], Nat.card G = p * q →
      Nat.card (Sylow p G) = 1) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have nonormal : ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 3 → ¬ H.Normal := by
    intro H h3 N
    have test : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ≠ 1 →
        ∃ g, ({1, x, x ^ 2, g * x * g⁻¹} : Finset (alternatingGroup (Fin 4))).card = 4 := by
      decide
    have ne : H ≠ ⊥ := by
      intro h; rw [h, card_bot] at h3; omega
    obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one H).resolve_left ne
    have x3 : x ^ 3 = 1 := by
      have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
      rw [h3] at this
      exact congrArg Subtype.val this
    obtain ⟨g, hg⟩ := test x x3 x1
    have s : (({1, x, x ^ 2, g * x * g⁻¹} : Finset (alternatingGroup (Fin 4))) :
        Set (alternatingGroup (Fin 4))) ⊆ (H : Set (alternatingGroup (Fin 4))) := by
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [one_mem _, hx, pow_mem hx _, N.conj_mem _ hx _]
    have le := Set.ncard_le_ncard s (Set.toFinite _)
    rw [Set.ncard_coe_finset, hg, ← Nat.card_coe_set_eq] at le
    change 4 ≤ Nat.card H at le
    omega
  have fac : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]
  have only : ∀ (G : Type v) [Group G], Nat.card G = 12 →
      (¬ ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3) →
      Nonempty (G ≃* alternatingGroup (Fin 4)) := by
    intro G _ h no
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hP := syl h P
    set H : Subgroup G := P.toSubgroup with hH
    have idx : Nat.card (G ⧸ H) = 4 := by
      have := H.card_mul_index
      rw [hP, h, index] at this; omega
    have inj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← normalCore_eq_ker]
      have d : Nat.card H.normalCore ∣ 3 := hP ▸ card_dvd_of_le H.normalCore_le
      rcases (Nat.dvd_prime Nat.prime_three).1 d with k | k
      · exact card_eq_one.1 k
      · have : H.normalCore = H := eq_of_le_of_card_ge H.normalCore_le (by rw [hP, k])
        exact absurd ⟨H, this ▸ H.normalCore_normal, hP⟩ no
    let φ : G →* Equiv.Perm (Fin 4) :=
      (Finite.equivFinOfCardEq idx).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
    have iφ : Function.Injective φ := (Finite.equivFinOfCardEq idx).permCongrHom.injective.comp inj
    have rc : Nat.card φ.range = 12 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective iφ).toEquiv, h]
    have i2 : φ.range.index = 2 := by
      have := φ.range.card_mul_index
      rw [rc, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 from rfl] at this
      omega
    exact ⟨(MonoidHom.ofInjective iφ).trans
      (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two i2))⟩
  have four : Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} = 4 := by
    have e : Sylow 3 (alternatingGroup (Fin 4)) ≃
        {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} :=
      { toFun := fun P => ⟨P.toSubgroup, syl c12 P⟩
        invFun := fun H => Sylow.ofCard H.1 (by
          obtain ⟨P⟩ : Nonempty (Sylow 3 (alternatingGroup (Fin 4))) := inferInstance
          rw [H.2]
          exact (syl c12 P).symm.trans P.card_eq_multiplicity)
        left_inv := fun P => Sylow.ext rfl
        right_inv := fun H => Subtype.ext rfl }
    rw [← Nat.card_congr e]
    obtain ⟨P⟩ : Nonempty (Sylow 3 (alternatingGroup (Fin 4))) := inferInstance
    have d : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ∣ 4 := by
      have i : P.toSubgroup.index = 4 := by
        have := P.toSubgroup.card_mul_index
        rw [syl c12 P, c12] at this; omega
      have := P.card_dvd_index
      rw [i] at this
      exact this
    have m := card_sylow_modEq_one 3 (alternatingGroup (Fin 4))
    have le := Nat.le_of_dvd (by norm_num) d
    have n1 : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ≠ 1 := by
      intro h
      have : Subsingleton (Sylow 3 (alternatingGroup (Fin 4))) := (Nat.card_eq_one_iff_unique.1 h).1
      exact nonormal _ (syl c12 P) (P.normal_of_subsingleton)
    unfold Nat.ModEq at m
    generalize Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = n at *
    interval_cases n <;> omega
  refine ⟨⟨c12, four, nonormal⟩, only, ?_, fun h => ?_⟩
  · intro p q hp hq lt G _ h
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact (Nat.mul_pos hp.pos hq.pos).ne')
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hP : Nat.card P = p := by
      have cop : ¬ p ∣ q := fun d => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).1 d; omega
      rw [P.card_eq_multiplicity, h, Nat.factorization_mul hp.ne_zero hq.ne_zero]
      simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd cop]
    have idx : P.toSubgroup.index = q := by
      have := P.toSubgroup.card_mul_index
      rw [hP, h] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have d := idx ▸ P.card_dvd_index
    rcases (Nat.dvd_prime hq).1 d with k | k
    · exact k
    · have m := card_sylow_modEq_one p G
      rw [k] at m
      unfold Nat.ModEq at m
      rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hp.one_lt] at m
      exact absurd m hq.one_lt.ne'
  · obtain ⟨H, N, h3⟩ := h _ c12
    exact nonormal H h3 N

section Dih

private abbrev A9 := Multiplicative (ZMod 3 × ZMod 3)

private def act2 : Multiplicative (ZMod 2) →* MulAut A9 :=
  MonoidHom.mk' (fun x => if x = 1 then 1 else MulEquiv.inv A9) (by
    have two : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have s : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    have n : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    intro x y
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
    · simp
    · simp
    · simp
    · rw [s, ite_eq_left rfl, ite_eq_right n]
      exact MulEquiv.ext fun a => (inv_inv a).symm)

private abbrev Dih9 := A9 ⋊[act2] Multiplicative (ZMod 2)

private instance : Fintype Dih9 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
private instance : DecidableEq Dih9 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun h => SemidirectProduct.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `grp.classification.false-order-18-trivial-centre-dihedral.witness` -/
theorem dih33 :
    (Nat.card Dih9 = 18 ∧ center Dih9 = ⊥ ∧ Nat.card {x : Dih9 // orderOf x = 2} = 9 ∧
      ∀ x : Dih9, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
    (Nat.card (DihedralGroup 9) = 18 ∧ center (DihedralGroup 9) = ⊥ ∧
      Nat.card {x : DihedralGroup 9 // orderOf x = 2} = 9 ∧
      ∃ x : DihedralGroup 9, orderOf x = 9) ∧
    ¬ Nonempty (Dih9 ≃* DihedralGroup 9) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 18 → center G = ⊥ →
      Nonempty (G ≃* DihedralGroup 9) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c : Nat.card Dih9 = 18 := by
    rw [Nat.card_eq_fintype_card]; set_option maxRecDepth 20000 in decide
  have z : center Dih9 = ⊥ := by
    have key : ∀ x : Dih9, (∀ g, g * x = x * g) → x = 1 := by
      set_option maxRecDepth 20000 in decide
    exact (eq_bot_iff_forall _).2 fun x hx => key x (mem_center_iff.1 hx)
  have inv : Nat.card {x : Dih9 // orderOf x = 2} = 9 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x : Dih9 =>
      (orderOf_eq_prime_iff (p := 2) (x := x))), Nat.card_eq_fintype_card]
    set_option maxRecDepth 20000 in decide
  have ords : ∀ x : Dih9, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by
    intro x
    have test : ∀ x : Dih9, x ^ 2 = 1 ∨ x ^ 3 = 1 := by
      set_option maxRecDepth 20000 in decide
    rcases test x with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h) with k | k
      · exact .inl k
      · exact .inr (.inl k)
    · rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one h) with k | k
      · exact .inl k
      · exact .inr (.inr k)
  have z9 : center (DihedralGroup 9) = ⊥ := by
    have key : ∀ x : DihedralGroup 9, (∀ g, g * x = x * g) → x = 1 := by decide
    exact (eq_bot_iff_forall _).2 fun x hx => key x (mem_center_iff.1 hx)
  have inv9 : Nat.card {x : DihedralGroup 9 // orderOf x = 2} = 9 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x : DihedralGroup 9 =>
      (orderOf_eq_prime_iff (p := 2) (x := x))), Nat.card_eq_fintype_card]
    decide
  have r9 : orderOf (.r 1 : DihedralGroup 9) = 9 := DihedralGroup.orderOf_r_one
  have niso : ¬ Nonempty (Dih9 ≃* DihedralGroup 9) := by
    rintro ⟨e⟩
    have := ords (e.symm (.r 1))
    rw [e.symm.orderOf_eq, r9] at this
    omega
  exact ⟨⟨c, z, inv, ords⟩, ⟨DihedralGroup.nat_card, z9, inv9, _, r9⟩, niso,
    fun h => niso (h _ c z)⟩

end Dih

section F20

private abbrev A5 := Multiplicative (ZMod 5)

private def mulBy (u : (ZMod 5)ˣ) : MulAut A5 :=
  AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod 5) u)

private def act5 : (ZMod 5)ˣ →* MulAut A5 :=
  MonoidHom.mk' mulBy (fun u v => MulEquiv.ext fun x =>
    congrArg Multiplicative.ofAdd (mul_smul u v x.toAdd))

private abbrev F20 := A5 ⋊[act5] (ZMod 5)ˣ

private instance : Fintype F20 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
private instance : DecidableEq F20 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun h => SemidirectProduct.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

private def fa : F20 := ⟨Multiplicative.ofAdd 1, 1⟩
private def fb : F20 := ⟨1, ⟨2, 3, by decide, by decide⟩⟩

private def g5 : DihedralGroup 5 →* F20 :=
  MonoidHom.mk' (fun x => match x with
    | .r i => fa ^ i.val
    | .sr i => fb ^ 2 * fa ^ i.val) (by set_option maxRecDepth 20000 in decide)

lemma d5_noncomm : (.r 1 : DihedralGroup 5) * .sr 0 ≠ .sr 0 * .r 1 := by decide

/-- `grp.classification.false-order-20-element-of-order-10.witness` -/
theorem f20 :
    Nat.card F20 = 20 ∧
    (∀ x : F20, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 ∨ orderOf x = 5) ∧
    (∀ x : F20, orderOf x = 2 ↔ ∃ k : Fin 5, x = fa ^ (k : ℕ) * fb ^ 2) ∧
    (∀ x y : F20, orderOf x = 2 → orderOf y = 5 → x * y * x⁻¹ = y⁻¹ ∧ ¬ Commute x y) ∧
    (Nonempty (DihedralGroup 5 ≃* (closure ({fa, fb ^ 2} : Set F20))) ∧
      Nat.card (closure ({fa, fb ^ 2} : Set F20)) = 10 ∧
      (∀ H : Subgroup F20, Nat.card H = 10 → H = closure {fa, fb ^ 2}) ∧
      ¬ IsCyclic (closure ({fa, fb ^ 2} : Set F20))) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 20 → ∃ x : G, orderOf x = 10 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have c : Nat.card F20 = 20 := by
    rw [Nat.card_eq_fintype_card]; set_option maxRecDepth 20000 in decide
  have test : ∀ x : F20, x ^ 4 = 1 ∨ x ^ 5 = 1 := by
    set_option maxRecDepth 20000 in decide
  have ords : ∀ x : F20, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 ∨ orderOf x = 5 := by
    intro x
    rcases test x with h | h
    · have d : orderOf x ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
      interval_cases k <;> simp [e]
    · rcases (Nat.dvd_prime Nat.prime_five).1 (orderOf_dvd_of_pow_eq_one h) with k | k
      · exact .inl k
      · exact .inr (.inr (.inr k))
  have o2 : ∀ x : F20, orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
  have o5 : ∀ x : F20, orderOf x = 5 ↔ x ^ 5 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
  have invs : ∀ x : F20, orderOf x = 2 ↔ ∃ k : Fin 5, x = fa ^ (k : ℕ) * fb ^ 2 := by
    intro x
    rw [o2]
    revert x
    set_option maxRecDepth 20000 in decide
  have inverts : ∀ x y : F20, orderOf x = 2 → orderOf y = 5 →
      x * y * x⁻¹ = y⁻¹ ∧ ¬ Commute x y := by
    intro x y hx hy
    rw [o2] at hx
    rw [o5] at hy
    have key : ∀ x y : F20, x ^ 2 = 1 ∧ x ≠ 1 → y ^ 5 = 1 ∧ y ≠ 1 →
        x * y * x⁻¹ = y⁻¹ ∧ x * y ≠ y * x := by
      set_option maxRecDepth 40000 in decide
    exact key x y hx hy
  have inj : Function.Injective g5 := by
    unfold Function.Injective; set_option maxRecDepth 20000 in decide
  have rg : g5.range = closure {fa, fb ^ 2} := by
    have ha : fa ∈ closure ({fa, fb ^ 2} : Set F20) := subset_closure (by simp)
    have hb : fb ^ 2 ∈ closure ({fa, fb ^ 2} : Set F20) := subset_closure (by simp)
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      cases x with
      | r i => exact pow_mem ha _
      | sr i => exact mul_mem hb (pow_mem ha _)
    · refine (closure_le _).2 ?_
      have h1 : ∃ x, g5 x = fa := by set_option maxRecDepth 20000 in decide
      have h2 : ∃ x, g5 x = fb ^ 2 := by set_option maxRecDepth 20000 in decide
      rintro g (rfl | rfl)
      exacts [h1, h2]
  have e : DihedralGroup 5 ≃* (closure ({fa, fb ^ 2} : Set F20)) :=
    (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rg)
  have c10 : Nat.card (closure ({fa, fb ^ 2} : Set F20)) = 10 := by
    rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  refine ⟨c, ords, invs, inverts, ⟨⟨e⟩, c10, ?_, ?_⟩, fun h => ?_⟩
  · intro H hH
    have idx : H.index = 2 := by
      have := H.card_mul_index
      rw [hH, c] at this; omega
    have sq : ∀ x : DihedralGroup 5, ∃ y z : F20, g5 x = y ^ 2 * z ^ 2 := by
      set_option maxRecDepth 40000 in decide
    have le : closure ({fa, fb ^ 2} : Set F20) ≤ H := by
      rw [← rg]
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, z, h⟩ := sq x
      rw [h]
      exact mul_mem (sq_mem_of_index_two idx y) (sq_mem_of_index_two idx z)
    exact (eq_of_le_of_card_ge le (by rw [hH, c10])).symm
  · intro cyc
    have : IsCyclic (DihedralGroup 5) := isCyclic_of_surjective e.symm e.symm.surjective
    have comm := (IsCyclic.commGroup (α := DihedralGroup 5)).mul_comm (.r 1) (.sr 0)
    exact d5_noncomm comm
  · obtain ⟨x, hx⟩ := h F20 c
    have := ords x
    omega

end F20

/-- `grp.classification.false-order-8-split.witness` -/
theorem q8_not_split :
    (Nat.card (QuaternionGroup 2) = 8 ∧
      ¬ ∀ x y : QuaternionGroup 2, x * y = y * x) ∧
    (∀ x : QuaternionGroup 2, orderOf x = 2 ↔ x = .a 2) ∧
    (∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 →
      (H = zpowers (.a 1) ∨ H = zpowers (.xa 0) ∨ H = zpowers (.xa 1)) ∧ .a 2 ∈ H) ∧
    ((.a 1 : QuaternionGroup 2) ^ 2 = .a 2 ∧ (.xa 0 : QuaternionGroup 2) ^ 2 = .a 2 ∧
      (.xa 1 : QuaternionGroup 2) ^ 2 = .a 2) ∧
    (∀ H K : Subgroup (QuaternionGroup 2), H ⊓ K = ⊥ → H = ⊥ ∨ K = ⊥) ∧
    (∀ (G : Type*) [Group G] (a b : G), Nat.card G = 8 → orderOf a = 4 → b ∉ zpowers a →
      b * a * b⁻¹ = a⁻¹ → b ^ 2 = a ^ 2 → ∀ x ∉ zpowers a, x ^ 2 = a ^ 2 ∧ orderOf x ≠ 2) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 8 → (¬ ∀ x y : G, x * y = y * x) →
      ∃ N K : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧ Nat.card K = 2 ∧ N ⊓ K = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have nc : ¬ ∀ x y : QuaternionGroup 2, x * y = y * x := by decide
  have inv : ∀ x : QuaternionGroup 2, orderOf x = 2 ↔ x = .a 2 := by
    intro x
    rw [orderOf_eq_prime_iff]
    revert x
    decide
  have four : ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 →
      (H = zpowers (.a 1) ∨ H = zpowers (.xa 0) ∨ H = zpowers (.xa 1)) ∧ .a 2 ∈ H := by
    intro H h
    have key : H = zpowers (.a 1) ∨ H = zpowers (.xa 0) ∨ H = zpowers (.xa 1) := by
      rcases q8_subgroups H with k | k | k | k | k | k
      · rw [k, card_bot] at h; omega
      · have o : orderOf (.a 2 : QuaternionGroup 2) = 2 := (inv _).2 rfl
        rw [k, Nat.card_zpowers, o] at h; omega
      · exact .inl k
      · exact .inr (.inl k)
      · exact .inr (.inr k)
      · rw [k, card_top, c] at h; omega
    refine ⟨key, ?_⟩
    have s : ∀ g : QuaternionGroup 2, g ^ 2 = .a 2 → .a 2 ∈ zpowers g :=
      fun g e => e ▸ pow_mem (mem_zpowers g) 2
    rcases key with rfl | rfl | rfl <;> exact s _ (by decide)
  have meet : ∀ H K : Subgroup (QuaternionGroup 2), H ⊓ K = ⊥ → H = ⊥ ∨ K = ⊥ := by
    have has : ∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → .a 2 ∈ H := by
      intro H ne
      obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one H).resolve_left ne
      have : ∀ x : QuaternionGroup 2, x ≠ 1 → x = .a 2 ∨ x ^ 2 = .a 2 := by decide
      rcases this x x1 with rfl | e
      · exact hx
      · exact e ▸ pow_mem hx 2
    intro H K h
    by_contra n
    push Not at n
    have m : (.a 2 : QuaternionGroup 2) ∈ H ⊓ K := ⟨has H n.1, has K n.2⟩
    rw [h, mem_bot] at m
    exact absurd m (by decide)
  refine ⟨⟨c, nc⟩, inv, four, by decide, meet, ?_, fun h => ?_⟩
  · intro G _ a b h oa hb conj sq x hx
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have idx : (zpowers a).index = 2 := by
      have := (zpowers a).card_mul_index
      rw [Nat.card_zpowers, oa, h] at this; omega
    have m : x * b⁻¹ ∈ zpowers a := by
      rw [mul_mem_iff_of_index_two idx, inv_mem_iff]
      exact iff_of_false hx hb
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 m
    have ex : x = a ^ k * b := by rw [hk, inv_mul_cancel_right]
    have ck : b * a ^ k * b⁻¹ = (a ^ k)⁻¹ := by
      rw [← conj_zpow, conj, inv_zpow]
    have xx : x ^ 2 = b ^ 2 := by
      have : x ^ 2 = a ^ k * (b * a ^ k * b⁻¹) * b ^ 2 := by
        rw [ex, pow_two, pow_two]; group
      rw [this, ck, mul_inv_cancel, one_mul]
    refine ⟨xx.trans sq, fun o => ?_⟩
    have p := pow_orderOf_eq_one x
    rw [o, xx, sq] at p
    have := orderOf_dvd_of_pow_eq_one p
    rw [oa] at this
    omega
  · obtain ⟨N, K, _, hN, hK, i⟩ := h _ c nc
    rcases meet N K i with e | e
    · rw [e, card_bot] at hN; omega
    · rw [e, card_bot] at hK; omega

/-- `grp.classification.false-order-pq-cyclic.witness` -/
theorem s3_not_cyclic :
    Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 ∧ ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
    ¬ ∀ (G : Type) [Group G] (p q : ℕ), p.Prime → q.Prime → p ≠ q → Nat.card G = p * q →
      IsCyclic G := by
  have c : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have n : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
    intro h
    have comm := (IsCyclic.commGroup (α := Equiv.Perm (Fin 3))).mul_comm
      (Equiv.swap 0 1) (Equiv.swap 1 2)
    exact absurd (show (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 =
      Equiv.swap 1 2 * Equiv.swap 0 1 from comm) (by decide)
  exact ⟨c, n, fun h => n (h _ 2 3 Nat.prime_two Nat.prime_three (by decide) c)⟩

/-- Orders of elements in a group of exponent dividing four. -/
lemma count4 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (h : ∀ x : G, x ^ 4 = 1) (n : ℕ) :
    Nat.card {x : G // orderOf x = n} =
      (Finset.univ.filter fun x : G => (if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4) = n).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o : ∀ x : G, orderOf x = if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4 := by
    intro x
    split_ifs with a b
    · rw [a, orderOf_one]
    · exact orderOf_eq_prime b a
    · exact orderOf_eq_prime_pow (p := 2) (n := 1) b (h x)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [o]

/-- `grp.classification.false-order-statistics-complete.witness` -/
theorem statistics :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
    let H := Multiplicative (ZMod 2) × QuaternionGroup 2
    (Nat.card G = 16 ∧ Nat.card H = 16) ∧
    (Nat.card {x : G // orderOf x = 1} = 1 ∧ Nat.card {x : G // orderOf x = 2} = 3 ∧
      Nat.card {x : G // orderOf x = 4} = 12) ∧
    (∀ n, Nat.card {x : G // orderOf x = n} = Nat.card {x : H // orderOf x = n}) ∧
    ((∀ x y : G, x * y = y * x) ∧ (¬ ∀ x y : H, x * y = y * x) ∧ ¬ Nonempty (G ≃* H)) ∧
    (∀ (A B : Type*) [Group A] [Group B] [Finite A] [Finite B], Nat.card A = Nat.card B →
      Nat.card A ≤ 15 → (∀ n, Nat.card {x : A // orderOf x = n} =
        Nat.card {x : B // orderOf x = n}) → Nonempty (A ≃* B)) ∧
    ¬ ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B],
      (∀ n, Nat.card {x : A // orderOf x = n} = Nat.card {x : B // orderOf x = n}) →
      Nonempty (A ≃* B) := by
  intro G H
  have cG : Nat.card G = 16 := by
    rw [Nat.card_eq_fintype_card]; decide
  have cH : Nat.card H = 16 := by
    rw [Nat.card_eq_fintype_card]; decide
  have gG : ∀ x : G, x ^ 4 = 1 := by unfold G; decide
  have gH : ∀ x : H, x ^ 4 = 1 := by unfold H; decide
  have vals : Nat.card {x : G // orderOf x = 1} = 1 ∧ Nat.card {x : G // orderOf x = 2} = 3 ∧
      Nat.card {x : G // orderOf x = 4} = 12 := by
    rw [count4 gG, count4 gG, count4 gG]
    unfold G
    decide
  have same : ∀ n, Nat.card {x : G // orderOf x = n} = Nat.card {x : H // orderOf x = n} := by
    intro n
    rw [count4 gG, count4 gH]
    by_cases h1 : n = 1
    · subst h1; unfold G H; decide
    by_cases h2 : n = 2
    · subst h2; unfold G H; decide
    by_cases h4 : n = 4
    · subst h4; unfold G H; decide
    have z : ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K],
        (Finset.univ.filter fun x : K =>
          (if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4) = n).card = 0 := by
      intro K _ _ _
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      split_ifs <;> omega
    rw [z G, z H]
  have ab : ∀ x y : G, x * y = y * x := fun x y => mul_comm (G := G) x y
  have nab : ¬ ∀ x y : H, x * y = y * x := by unfold H; decide
  have niso : ¬ Nonempty (G ≃* H) := by
    rintro ⟨e⟩
    apply nab
    intro x y
    apply e.symm.injective
    rw [map_mul, map_mul, ab]
  refine ⟨⟨cG, cH⟩, vals, same, ⟨ab, nab, niso⟩, ?_, fun h => niso (h G H same)⟩
  intro A B _ _ _ _ eq le counts
  obtain ⟨i, ⟨e⟩, -⟩ := Assembly.certificate.2.1 A le
  obtain ⟨j, ⟨f⟩, -⟩ := Assembly.certificate.2.1 B (eq ▸ le)
  by_cases ij : i = j
  · subst ij
    exact ⟨e.trans f.symm⟩
  have s : Shared.size i = Shared.size j := by
    rw [← Shared.card, ← Shared.card, ← Nat.card_congr e.toEquiv, ← Nat.card_congr f.toEquiv, eq]
  obtain ⟨k, hk⟩ := Rows.certificate i j ij (by rw [Shared.card, Shared.card]; exact s)
  refine absurd ?_ hk
  exact ((count_congr e k).symm.trans (counts k)).trans (count_congr f k)

end Arche.Lessons.Sol.L7.B18
