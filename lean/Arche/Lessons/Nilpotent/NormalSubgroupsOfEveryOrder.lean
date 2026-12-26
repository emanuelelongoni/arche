import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-! Normal subgroups of every order in a finite nilpotent group, and the converse. -/

namespace Arche.Lessons.Nilpotent.NormalSubgroupsOfEveryOrder

open Subgroup

/-- grp.pgroups.subgroups-of-every-order, for normal subgroups: a group of order `p ^ a` has a
normal subgroup of order `p ^ b` for every `b ≤ a`. -/
theorem pGroup {P : Type*} [Group P] [Finite P] {p a : ℕ} [hp : Fact p.Prime]
    (hP : Nat.card P = p ^ a) (b : ℕ) (hb : b ≤ a) :
    ∃ N : Subgroup P, N.Normal ∧ Nat.card N = p ^ b := by
  induction b with
  | zero => exact ⟨⊥, inferInstance, by simp⟩
  | succ b ih =>
    obtain ⟨N, hN, hc⟩ := ih (by omega)
    -- a subgroup of order `p` in the centre of `P / N`
    have card := N.card_eq_card_quotient_mul_card_subgroup
    have hQ : IsPGroup p (P ⧸ N) := (IsPGroup.of_card hP).to_quotient N
    have big : 1 < Nat.card (P ⧸ N) := by
      by_contra hle
      have one : Nat.card (P ⧸ N) = 1 := le_antisymm (not_lt.mp hle) Nat.card_pos
      rw [one, one_mul, hP, hc] at card
      exact absurd (Nat.pow_right_injective hp.out.two_le card) (by omega)
    have : Nontrivial (P ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp big
    have := hQ.center_nontrivial
    have dvd : p ∣ Nat.card (center (P ⧸ N)) := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup (center (P ⧸ N)))
      have : n ≠ 0 := fun h => by
        have := Finite.one_lt_card (α := center (P ⧸ N))
        simp [hn, h] at this
      exact hn ▸ dvd_pow_self p this
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p dvd
    let Z : Subgroup (P ⧸ N) := zpowers (z : P ⧸ N)
    have hZ : Nat.card Z = p := by rw [Nat.card_zpowers, orderOf_coe, hz]
    have hZn : Z.Normal := normal_of_le_center ((zpowers_le).mpr z.2)
    refine ⟨Z.comap (QuotientGroup.mk' N), inferInstance, ?_⟩
    have h₁ := (Z.comap (QuotientGroup.mk' N)).card_mul_index
    rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), card, ← Z.card_mul_index, hZ,
      hc] at h₁
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := Z))) ?_
    rw [h₁]
    ring

/-- Part 1: multiply normal subgroups of the Sylow subgroups, inside the direct product
`G = P₁ × ⋯ × P_k`. -/
theorem exists_normal {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] {d : ℕ}
    (hd : d ∣ Nat.card G) : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d := by
  have syl : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), P.Normal := fun P => inferInstance
  let e := Sylow.directProductOfNormal syl
  have fact (p : (Nat.card G).primeFactors) : Fact (p : ℕ).Prime :=
    ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hd
  -- in each Sylow subgroup a normal subgroup of the required order
  have choice (p : (Nat.card G).primeFactors) (P : Sylow p G) :
      ∃ N : Subgroup (P : Subgroup G), N.Normal ∧ Nat.card N = (p : ℕ) ^ d.factorization p :=
    pGroup P.card_eq_multiplicity _
      ((Nat.factorization_le_iff_dvd hd0 Nat.card_pos.ne').mpr hd p)
  choose N hN hc using choice
  let M := Subgroup.pi Set.univ fun p => Subgroup.pi Set.univ (N p)
  have hM : M.Normal := ⟨fun n hn g p _ P _ => (hN p P).conj_mem _ (hn p trivial P trivial) _⟩
  have card : Nat.card M = d := by
    have e₁ : M ≃ ∀ (p : (Nat.card G).primeFactors) (P : Sylow p G), N p P :=
      (Equiv.Set.univPi _).trans (Equiv.piCongrRight fun p => Equiv.Set.univPi _)
    have one (p : (Nat.card G).primeFactors) : Nat.card (Sylow p G) = 1 := by
      have := Sylow.unique_of_normal (default : Sylow p G) (syl _)
      exact Nat.card_unique
    rw [Nat.card_congr e₁, Nat.card_pi]
    calc ∏ p : (Nat.card G).primeFactors, Nat.card (∀ P : Sylow p G, N p P)
        = ∏ p : (Nat.card G).primeFactors, (p : ℕ) ^ d.factorization p := by
          refine Finset.prod_congr rfl fun p _ => ?_
          have := Fintype.ofFinite (Sylow p G)
          rw [Nat.card_pi, Finset.prod_congr rfl fun P _ => hc p P, Finset.prod_const,
            Finset.card_univ, ← Nat.card_eq_fintype_card, one, pow_one]
      _ = ∏ p ∈ (Nat.card G).primeFactors, p ^ d.factorization p :=
          Finset.prod_coe_sort _ fun p => p ^ d.factorization p
      _ = d.factorization.prod (· ^ ·) :=
          (Finsupp.prod_of_support_subset _
            (Nat.primeFactors_mono hd Nat.card_pos.ne') _ (by simp)).symm
      _ = d := Nat.prod_factorization_pow_eq_self hd0
  exact ⟨M.map e.toMonoidHom, hM.map _ e.surjective, (card_map_of_injective e.injective).trans card⟩

/-- Part 2: a normal subgroup of order `|G|_p` is the Sylow `p`-subgroup, so all Sylow subgroups
are normal. -/
theorem nilpotent_of_normal {G : Type*} [Group G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ (Nat.card G).factorization p) :
    Group.IsNilpotent G := by
  refine Group.isNilpotent_of_product_of_sylow_group (Sylow.directProductOfNormal ?_)
  intro p hp P
  by_cases hd : p ∣ Nat.card G
  · obtain ⟨N, hN, hc⟩ := h p hp.out hd
    have := Sylow.unique_of_normal (Sylow.ofCard N hc) hN
    rw [Subsingleton.elim P (Sylow.ofCard N hc)]
    exact hN
  · have : (P : Subgroup G) = ⊥ := by
      rw [← card_eq_one, P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
    rw [this]
    infer_instance

/-- grp.nilpotent.converse-of-lagrange.proof-one-prime-at-a-time.
Parts 1 and 2 of the theorem, and the last sentence of part 2. Here `|G|_p` is
`p ^ (Nat.card G).factorization p`. -/
theorem onePrimeAtATime (G : Type*) [Group G] [Finite G] :
    (Group.IsNilpotent G → ∀ d, d ∣ Nat.card G → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d) ∧
    ((∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ (Nat.card G).factorization p) →
      Group.IsNilpotent G) ∧
    ((∀ d, d ∣ Nat.card G → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d) →
      Group.IsNilpotent G) :=
  ⟨fun _ _ hd => exists_normal hd, nilpotent_of_normal,
    fun h => nilpotent_of_normal fun p _ _ => h _ (Nat.ordProj_dvd _ p)⟩

end Arche.Lessons.Nilpotent.NormalSubgroupsOfEveryOrder
