import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! The core of a subgroup is the kernel of the action on its cosets, so its index divides a
factorial. The core of a Sylow subgroup, and four sources of normal subgroups. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.CoresAndNormalSubgroups

open Subgroup

universe u v w
variable {G : Type u} [Group G]

/-- The core: the intersection of the conjugates `g H g⁻¹`. -/
def core (H : Subgroup G) : Subgroup G := ⨅ g : G, H.map (MulAut.conj g).toMonoidHom

theorem mem_core (H : Subgroup G) (x : G) : x ∈ core H ↔ ∀ g : G, g⁻¹ * x * g ∈ H := by
  rw [core, mem_iInf]
  refine forall_congr' fun g => ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    change g⁻¹ * (g * y * g⁻¹) * g ∈ H
    rwa [this]
  · change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

/-- The kernel of the action of `G` on the left cosets of `H` is the core of `H`. -/
theorem core_eq_ker (H : Subgroup G) : core H = (MulAction.toPermHom G (G ⧸ H)).ker := by
  ext x
  rw [mem_core, MonoidHom.mem_ker, Equiv.Perm.ext_iff, QuotientGroup.forall_mk]
  refine forall_congr' fun g => ?_
  change _ ↔ ((x * g : G) : G ⧸ H) = (g : G ⧸ H)
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

theorem core_le (H : Subgroup G) : core H ≤ H := fun x hx => by
  simpa using (mem_core H x).1 hx 1

theorem core_normal (H : Subgroup G) : (core H).Normal := by
  rw [core_eq_ker]; exact MonoidHom.normal_ker _

/-- `G / core H` embeds in the permutations of the cosets, so its order divides `[G : H]!`. -/
theorem index_core_dvd [Finite G] (H : Subgroup G) : (core H).index ∣ H.index.factorial := by
  rw [core_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
  exact card_subgroup_dvd_card _

/-- Atom: `grp.sylow.normal-core-of-a-sylow.proof-coset-action`. The bound `p ^ (a - e)` is a power
with an integer exponent, which may be negative. -/
theorem core_of_a_sylow [Finite G] {p a m e : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) (S : Sylow p G) (he : p ^ e ∣ m.factorial)
    (largest : ∀ i, p ^ i ∣ m.factorial → i ≤ e) :
    (⨅ g : G, (S : Subgroup G).map (MulAut.conj g).toMonoidHom).Normal ∧
      IsPGroup p (⨅ g : G, (S : Subgroup G).map (MulAut.conj g).toMonoidHom : Subgroup G) ∧
      (p : ℚ) ^ ((a : ℤ) - e) ≤
        Nat.card (⨅ g : G, (S : Subgroup G).map (MulAut.conj g).toMonoidHom : Subgroup G) ∧
      (¬ p ^ a ∣ m.factorial → ∃ K : Subgroup G, K.Normal ∧ IsPGroup p K ∧ K ≠ ⊥) ∧
      (¬ p ^ a ∣ m.factorial → 1 < m → ¬ IsSimpleGroup G) := by
  have := Fact.mk hp
  change (core (S : Subgroup G)).Normal ∧ IsPGroup p (core (S : Subgroup G)) ∧
    (p : ℚ) ^ ((a : ℤ) - e) ≤ Nat.card (core (S : Subgroup G)) ∧ _
  set K := core (S : Subgroup G) with hK
  have normal : K.Normal := core_normal _
  have le : K ≤ S := core_le _
  have pK : IsPGroup p K := S.isPGroup.to_le le
  -- S has index m
  have index : (S : Subgroup G).index = m := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup
    have mul := (S : Subgroup G).card_mul_index
    rw [show Nat.card (S : Subgroup G) = p ^ k from hk, hG] at mul
    have cop := (Nat.Prime.coprime_iff_not_dvd hp).2 S.not_dvd_index
    have cop' := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
    obtain rfl : k = a := le_antisymm
      ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
        ((cop'.pow_left k).dvd_of_dvd_mul_right ⟨_, mul.symm⟩))
      ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
        ((cop.pow_left a).dvd_of_dvd_mul_right ⟨_, mul⟩))
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) mul
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp pK
  have mul := K.card_mul_index
  rw [hc, hG] at mul
  have ca : c ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    ((((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left c).dvd_of_dvd_mul_right ⟨_, mul.symm⟩)
  -- |G / K| = p ^ (a - c) * m divides m!
  have quotient : K.index = p ^ (a - c) * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos c)
    rw [mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' ca]
  have bound : a - c ≤ e := by
    apply largest
    have := index_core_dvd (S : Subgroup G)
    rw [index, ← hK, quotient] at this
    exact (dvd_mul_right _ _).trans this
  have nontrivial : ¬ p ^ a ∣ m.factorial → K ≠ ⊥ := by
    intro h hbot
    have ae : e < a := not_le.1 fun h' => h ((pow_dvd_pow p h').trans he)
    rw [hbot, card_bot] at hc
    have : c = 0 := by
      by_contra h0
      exact (Nat.one_lt_pow h0 hp.one_lt).ne hc
    omega
  refine ⟨normal, pK, ?_, fun h => ⟨K, normal, pK, nontrivial h⟩, fun h m1 simple => ?_⟩
  · rw [hc, Nat.cast_pow, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h' | h'
    · exact nontrivial h h'
    · have : (S : Subgroup G) = ⊤ := top_le_iff.1 (h' ▸ le)
      rw [this, index_top] at index
      omega

/-- `n` is forced at `p`: `p` divides `n = p ^ a * m` with `p ∤ m`, and `1` is the only divisor of
`m` that is congruent to `1` modulo `p`. -/
def Forced (n p : ℕ) : Prop :=
  p ∣ n ∧ ∃ a m, n = p ^ a * m ∧ ¬ p ∣ m ∧ ∀ d, d ∣ m → d ≡ 1 [MOD p] → d = 1

/-- Atom: `grp.sylow.normal-subgroup-toolkit.proof-assemble`. -/
theorem four_sources [Finite G] :
    -- 1. kernels
    ((∀ (H : Type w) [Group H] (f : G →* H), f.ker.Normal) ∧
      ∀ (X : Type v) [MulAction G X], ∃ N : Subgroup G, N.Normal ∧
        ∀ g, g ∈ N ↔ ∀ x : X, g • x = x) ∧
    -- 2. unique Sylow subgroups
    (∀ p : ℕ, p.Prime →
      (Nat.card (Sylow p G) = 1 → ∀ P : Sylow p G, (P : Subgroup G).Normal) ∧
      (Forced (Nat.card G) p →
        Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, (P : Subgroup G).Normal)) ∧
    -- 3. index the smallest prime
    (∀ (H : Subgroup G) (p : ℕ), H.index = p → p.Prime → p ∣ Nat.card G →
      (∀ r : ℕ, r.Prime → r ∣ Nat.card G → p ≤ r) → H.Normal) ∧
    -- 4. cores
    (∀ (H : Subgroup G) (k : ℕ), H.index = k →
      (⨅ g : G, H.map (MulAut.conj g).toMonoidHom).Normal ∧
      (⨅ g : G, H.map (MulAut.conj g).toMonoidHom) ≤ H ∧
      (1 < k → ¬ Nat.card G ∣ k.factorial →
        (⨅ g : G, H.map (MulAut.conj g).toMonoidHom) ≠ ⊥ ∧
        (⨅ g : G, H.map (MulAut.conj g).toMonoidHom) ≠ ⊤)) := by
  refine ⟨⟨fun H _ f => f.normal_ker, fun X _ => ?_⟩, fun p hp => ?_, ?_, ?_⟩
  · refine ⟨(MulAction.toPermHom G X).ker, MonoidHom.normal_ker _, fun g => ?_⟩
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
    rfl
  · have := Fact.mk hp
    have unique : Nat.card (Sylow p G) = 1 → ∀ P : Sylow p G, (P : Subgroup G).Normal := by
      intro h P
      rw [P.card_eq_index_normalizer, index_eq_one] at h
      exact normalizer_eq_top_iff.mp h
    refine ⟨unique, ?_⟩
    rintro ⟨-, a, m, hG, -, only⟩
    have one : Nat.card (Sylow p G) = 1 := by
      obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
      have c := card_sylow_modEq_one p G
      refine only _ ?_ c
      -- n_p is prime to p and divides p ^ a * m
      have cop := (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_card_sylow p G)
      have d : Nat.card (Sylow p G) ∣ p ^ a * m :=
        hG ▸ P.card_dvd_index.trans (P : Subgroup G).index_dvd_card
      exact (cop.symm.pow_right a).dvd_of_dvd_mul_left d
    exact ⟨one, unique one⟩
  · intro H p hH hp _ least
    -- the index of the core K divides p! and |G|, hence p
    have d1 : (core H).index ∣ p * (p - 1).factorial := by
      rw [Nat.mul_factorial_pred hp.ne_zero, ← hH]
      exact index_core_dvd H
    have cop : Nat.Coprime (core H).index (p - 1).factorial := by
      by_contra h
      obtain ⟨r, hr, r1, r2⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
      have := least r hr (r1.trans (core H).index_dvd_card)
      have := (hr.dvd_factorial).1 r2
      have := hp.pos
      omega
    have d2 : (core H).index ∣ p := cop.dvd_of_dvd_mul_right d1
    have mul := relIndex_mul_index (core_le H)
    rw [hH] at mul
    have eq : (core H).index = p := Nat.dvd_antisymm d2 ⟨_, by rw [mul_comm]; exact mul.symm⟩
    rw [eq] at mul
    have one : (core H).relIndex H = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (mul.trans (one_mul p).symm)
    have same : core H = H := le_antisymm (core_le H) (relIndex_eq_one.1 one)
    rw [← same]
    exact core_normal H
  · intro H k hH
    refine ⟨core_normal H, core_le H, fun k1 hk => ⟨fun h => hk ?_, fun h => ?_⟩⟩
    · have := index_core_dvd H
      rwa [show core H = ⊥ from h, index_bot, hH] at this
    · have : H = ⊤ := top_le_iff.1 (h ▸ core_le H)
      rw [this, index_top] at hH
      omega

end Arche.Lessons.Catalogue.Sylow.CoresAndNormalSubgroups
