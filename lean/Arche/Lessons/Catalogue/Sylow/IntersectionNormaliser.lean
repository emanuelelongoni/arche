import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic

/-!
# The normaliser of the intersection of two Sylow subgroups

When two Sylow `p`-subgroups meet in a subgroup of index `p`, the normaliser of the intersection
contains both, so it has at least `p + 1` Sylow `p`-subgroups. Such a pair exists as soon as the
number of Sylow `p`-subgroups is not `1` modulo `p²`.
-/

namespace Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser

open MulAction Subgroup

variable {G : Type*} [Group G] {p : ℕ}

/-- The orbit of `R` under conjugation by `S` has `[S : S ∩ R]` elements. -/
theorem card_orbit (S R : Sylow p G) :
    Nat.card (orbit S R) = (S ⊓ R : Subgroup G).relIndex S := by
  have h : stabilizer S R = (S ⊓ R : Subgroup G).subgroupOf S := by
    ext s
    rw [mem_stabilizer_iff, mem_subgroupOf, ← S.isPGroup.inf_normalizer_sylow R, mem_inf]
    exact ⟨fun h => ⟨s.2, Sylow.smul_eq_iff_mem_normalizer.1 h⟩,
      fun h => Sylow.smul_eq_iff_mem_normalizer.2 h.2⟩
  rw [Nat.card_congr (orbitEquivQuotientStabilizer S R), h]
  rfl

/-- If `p ^ j` divides `[S : S ∩ R]` for every `R ≠ S`, then `n_p ≡ 1` modulo `p ^ j`. -/
theorem card_modEq [Finite G] (S : Sylow p G) (N : ℕ)
    (h : ∀ R : Sylow p G, R ≠ S → N ∣ (S ⊓ R : Subgroup G).relIndex S) :
    Nat.card (Sylow p G) ≡ 1 [MOD N] := by
  classical
  have : Fintype (Quotient (orbitRel S (Sylow p G))) := Fintype.ofFinite _
  let ω₀ : Quotient (orbitRel S (Sylow p G)) := Quotient.mk'' S
  have h0 : ω₀.out = S := by
    have h1 : ω₀.out ∈ orbit S S := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel S (Sylow p G)) S)
    obtain ⟨s, hs⟩ := h1
    rw [← hs]
    exact Sylow.smul_eq_iff_mem_normalizer.2 (le_normalizer s.2)
  rw [Nat.card_congr (selfEquivSigmaOrbits S (Sylow p G)), Nat.card_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀)]
  have h1 : Nat.card (orbit S ω₀.out) = 1 := by
    rw [h0, card_orbit, inf_idem, relIndex_self]
  rw [h1]
  have h2 : N ∣ ∑ ω ∈ Finset.univ.erase ω₀, Nat.card (orbit S ω.out) := by
    refine Finset.dvd_sum fun ω hω => ?_
    rw [card_orbit]
    refine h _ fun he => Finset.ne_of_mem_erase hω ?_
    rw [← ω.out_eq, he]
  exact (Nat.modEq_zero_iff_dvd.2 h2).add_left 1

/-- A subgroup of index `p` in a group of order `p ^ a` is normal, by the smallest prime index. -/
theorem normal_of_relIndex [Finite G] [hp : Fact p.Prime] (P : Sylow p G) (D : Subgroup G)
    (hD : D.relIndex P = p) : (D.subgroupOf P).Normal := by
  apply Subgroup.normal_of_index_eq_minFac_card
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 P.isPGroup
  have h1 : (D.subgroupOf P).index = p := hD
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h2 := (D.subgroupOf (P : Subgroup G)).index_dvd_card
    rw [h1, ha, pow_zero] at h2
    exact hp.out.not_dvd_one h2
  rw [h1, ha, hp.out.pow_minFac ha0]

theorem card_eq [Finite G] [Fact p.Prime] {a m : ℕ} (hG : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) (P : Sylow p G) : Nat.card P = p ^ a := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_pos hp.pos a).ne' hm0,
    add_apply, Nat.factorization_eq_zero_of_not_dvd hm,
    hp.factorization_pow]
  simp

/-- Atom: `grp.sylow.sylow-intersection-normaliser.proof-count-inside-the-normaliser`. -/
theorem sylow_intersection_normaliser [Finite G] [hp : Fact p.Prime] {a m : ℕ} (_ha : 1 ≤ a)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    (∀ (P Q : Sylow p G) (D M : Subgroup G), P ≠ Q → D = (P : Subgroup G) ⊓ Q → D.relIndex P = p →
      M = normalizer (D : Set G) →
      -- Part 1.
      (D.relIndex Q = p ∧ (D.subgroupOf P).Normal ∧ (D.subgroupOf Q).Normal) ∧
      -- Part 2.
      (∃ (hP : (P : Subgroup G) ≤ M) (hQ : (Q : Subgroup G) ≤ M),
        P.subtype hP ≠ Q.subtype hQ ∧ p + 1 ≤ Nat.card (Sylow p M) ∧
        (P : Subgroup G).relIndex M ∣ m ∧
        Nat.card (Sylow p M) ∣ (P : Subgroup G).relIndex M ∧
        (p + 1) * p ^ a ≤ Nat.card M) ∧
      -- The last paragraph.
      (2 ≤ a → D ≠ ⊥) ∧
      (IsSimpleGroup G → 2 ≤ a → M ≠ ⊤ ∧
        M.index = m / (P : Subgroup G).relIndex M ∧ M.index ≤ m / (p + 1))) ∧
    -- Part 3.
    (¬ Nat.card (Sylow p G) ≡ 1 [MOD p ^ 2] →
      ∃ P Q : Sylow p G, P ≠ Q ∧
        ((P : Subgroup G) ⊓ Q).relIndex P = p) := by
  have hppos : 0 < p := hp.out.pos
  constructor
  · rintro P Q D M hPQ hD hDP rfl
    have hDP' : D ≤ P := hD ▸ inf_le_left
    have hDQ' : D ≤ Q := hD ▸ inf_le_right
    have cP := card_eq hG hm P
    have cQ := card_eq hG hm Q
    have cD : D.relIndex P * Nat.card D = p ^ a := by
      have := D.relIndex_mul_card (P : Subgroup G)
      rwa [inf_eq_left.2 hDP', cP] at this
    have hDQ : D.relIndex Q = p := by
      have h1 := D.relIndex_mul_card (Q : Subgroup G)
      rw [inf_eq_left.2 hDQ', cQ, ← cD, hDP] at h1
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    have nP := normal_of_relIndex P D hDP
    have nQ := normal_of_relIndex Q D hDQ
    have hP : (P : Subgroup G) ≤ normalizer (D : Set G) := (normal_subgroupOf_iff_le_normalizer hDP').1 nP
    have hQ : (Q : Subgroup G) ≤ normalizer (D : Set G) := (normal_subgroupOf_iff_le_normalizer hDQ').1 nQ
    have hindex : (P : Subgroup G).index = m := by
      have h1 := (P : Subgroup G).card_mul_index
      rw [cP, hG] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hppos a) h1
    have hmul : (P : Subgroup G).relIndex (normalizer (D : Set G)) * (normalizer (D : Set G)).index
        = m := by
      rw [relIndex_mul_index hP, hindex]
    have hne : P.subtype hP ≠ Q.subtype hQ := fun h => hPQ (Sylow.subtype_injective h)
    -- More than one, and `1` modulo `p`, so at least `p + 1`.
    have hcount : p + 1 ≤ Nat.card (Sylow p (normalizer (D : Set G))) := by
      have h1 : 1 < Nat.card (Sylow p (normalizer (D : Set G))) :=
        Finite.one_lt_card_iff_nontrivial.2 ⟨_, _, hne⟩
      have h2 := (Nat.modEq_iff_dvd' h1.le).1 (card_sylow_modEq_one p (normalizer (D : Set G))).symm
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hdvd : Nat.card (Sylow p (normalizer (D : Set G))) ∣
        (P : Subgroup G).relIndex (normalizer (D : Set G)) := (P.subtype hP).card_dvd_index
    have hpos : 0 < (P : Subgroup G).relIndex (normalizer (D : Set G)) :=
      Nat.pos_of_ne_zero fun h => hm (by rw [← hmul, h, zero_mul]; exact dvd_zero p)
    have hle : p + 1 ≤ (P : Subgroup G).relIndex (normalizer (D : Set G)) :=
      hcount.trans (Nat.le_of_dvd hpos hdvd)
    have hbot : 2 ≤ a → D ≠ ⊥ := by
      rintro ha2 rfl
      rw [hDP, card_bot, mul_one] at cD
      have : p ^ 1 < p ^ a := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      rw [pow_one, ← cD] at this
      exact this.false
    refine ⟨⟨hDQ, nP, nQ⟩, ⟨hP, hQ, hne, hcount, ⟨_, hmul.symm⟩, hdvd, ?_⟩, hbot, ?_⟩
    · have h1 := (P : Subgroup G).relIndex_mul_card (normalizer (D : Set G))
      rw [inf_eq_left.2 hP, cP] at h1
      rw [← h1]
      exact Nat.mul_le_mul_right _ hle
    · intro hs ha2
      refine ⟨fun htop => ?_, ?_, ?_⟩
      · have hn : D.Normal := normalizer_eq_top_iff.1 htop
        rcases hs.eq_bot_or_eq_top_of_normal (H := D) with h | h
        · exact hbot ha2 h
        · rw [h, relIndex_top_left] at hDP
          exact hp.out.one_lt.ne hDP
      · rw [← hmul, Nat.mul_div_cancel_left _ hpos]
      · rw [Nat.le_div_iff_mul_le (by omega), ← hmul, mul_comm]
        exact Nat.mul_le_mul_right _ hle
  · intro h
    obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
    by_contra! hc
    refine h (card_modEq S _ fun R hR => ?_)
    -- The index is a power of `p`, neither `1` nor `p`.
    obtain ⟨c, -, hcp⟩ := (Nat.dvd_prime_pow hp.out).1
      (card_eq hG hm S ▸ (S ⊓ R : Subgroup G).relIndex_dvd_card (S : Subgroup G))
    rw [hcp]
    apply pow_dvd_pow
    by_contra! hc2
    interval_cases c
    · rw [pow_zero, relIndex_eq_one] at hcp
      exact hR (Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup (hcp.trans inf_le_right)))
    · exact hc S R hR.symm (by rw [hcp, pow_one])

end Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser
