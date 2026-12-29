import Mathlib

/-!
# Solutions of exercises on generators and Euler's function
-/

namespace Arche.Lessons.Sol.L1.B20

open Finset

/-- Atom `x.grp.foundations.generators-and-totient.02.solution`. -/
theorem cyclic_thirty {G : Type*} [Group G] (g : G) (hgen : Subgroup.zpowers g = ⊤)
    (hg : orderOf g = 30) :
    (∀ k < 30, (Subgroup.zpowers (g ^ k) = ⊤ ↔ k ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ))) ∧
    Nat.totient 30 = 8 ∧
    (∀ d ∈ Nat.divisors 30, Nat.card {x : G // orderOf x = d} = Nat.totient d) ∧
    [1, 2, 3, 5, 6, 10, 15, 30].map Nat.totient = [1, 1, 2, 4, 2, 4, 8, 8] ∧
    (∀ k < 30, (orderOf (g ^ k) = 5 ↔ k ∈ ({6, 12, 18, 24} : Finset ℕ))) ∧
    (∀ k < 30, (orderOf (g ^ k) = 6 ↔ k ∈ ({5, 25} : Finset ℕ))) ∧
    ∑ d ∈ Nat.divisors 30, Nat.card {x : G // orderOf x = d} = 30 := by
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
  have hcyc : IsCyclic G := ⟨g, fun x => by
    have : x ∈ Subgroup.zpowers g := hgen ▸ Subgroup.mem_top x
    exact this⟩
  have hcard : Nat.card G = 30 := by
    rw [← hg, ← Nat.card_zpowers, hgen, Subgroup.card_top]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype G := Fintype.ofFinite G
  have hord : ∀ k, orderOf (g ^ k) = 30 / Nat.gcd 30 k := fun k => by
    rw [hfin.orderOf_pow, hg]
  have hcount : ∀ d ∈ Nat.divisors 30, Nat.card {x : G // orderOf x = d} = Nat.totient d := by
    intro d hd
    have hd' : d ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, hcard]; exact (Nat.mem_divisors.mp hd).1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient hd'
  refine ⟨?_, by decide, hcount, by decide, ?_, ?_, ?_⟩
  · intro k hk
    have h1 : Subgroup.zpowers (g ^ k) = ⊤ ↔ orderOf (g ^ k) = 30 := by
      rw [← Nat.card_zpowers, ← hcard]
      constructor
      · intro h; rw [h, Subgroup.card_top]
      · intro h; exact Subgroup.eq_top_of_card_eq _ h
    rw [h1, hord]
    have : ∀ k < 30, (30 / Nat.gcd 30 k = 30 ↔
        k ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ)) := by decide
    exact this k hk
  · intro k hk
    rw [hord]
    have : ∀ k < 30, (30 / Nat.gcd 30 k = 5 ↔ k ∈ ({6, 12, 18, 24} : Finset ℕ)) := by decide
    exact this k hk
  · intro k hk
    rw [hord]
    have : ∀ k < 30, (30 / Nat.gcd 30 k = 6 ↔ k ∈ ({5, 25} : Finset ℕ)) := by decide
    exact this k hk
  · rw [Finset.sum_congr rfl hcount]
    exact Nat.sum_totient 30

/-- Atom `x.grp.foundations.generators-and-totient.03.solution`. -/
theorem totient_descriptions :
    (∀ n : ℕ, 1 ≤ n →
      (((Ico 1 n).filter (fun a => Nat.gcd a n = 1)).card = Nat.totient n ↔ n ≠ 1)) ∧
    (∀ n : ℕ, 1 ≤ n → (Nat.totient n = n - 1 ↔ n.Prime)) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] (n : ℕ), Nat.card G = n →
      Nat.card {g : G // Subgroup.zpowers g = ⊤} = Nat.totient n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ u : ZMod n, IsUnit u ↔
        ∃ a ∈ (Ico 1 n).filter (fun a => Nat.gcd a n = 1), (a : ZMod n) = u) ∧
      Set.InjOn (fun a : ℕ => (a : ZMod n)) ((Ico 1 n).filter (fun a => Nat.gcd a n = 1)) ∧
      ((Ico 1 n).filter (fun a => Nat.gcd a n = 1)).card = Nat.totient n ∧
      Nat.card (ZMod n)ˣ = Nat.totient n) ∧
    ((Ico 1 1).filter (fun a => Nat.gcd a 1 = 1) = ∅ ∧
      IsEmpty (Group ↥((Ico 1 1).filter (fun a => Nat.gcd a 1 = 1)))) ∧
    (Nat.card (ZMod 1)ˣ = Nat.totient 1 ∧ Nat.totient 1 = 1 ∧
      (∀ u : (ZMod 1)ˣ, (u : ZMod 1) = ((0 : ℕ) : ZMod 1)) ∧
      0 ∉ (Ico 1 1).filter (fun a => Nat.gcd a 1 = 1)) := by
  have key : ∀ n : ℕ, 2 ≤ n →
      ((Ico 1 n).filter (fun a => Nat.gcd a n = 1)).card = Nat.totient n := by
    intro n hn
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, mem_Ico, mem_range, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm n a]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨⟨?_, h⟩, h'⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h'; omega
      · exact ha
  have one : Nat.card (ZMod 1)ˣ = Nat.totient 1 ∧ Nat.totient 1 = 1 ∧
      (∀ u : (ZMod 1)ˣ, (u : ZMod 1) = ((0 : ℕ) : ZMod 1)) ∧
      0 ∉ (Ico 1 1).filter (fun a => Nat.gcd a 1 = 1) :=
    ⟨by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient], Nat.totient_one,
      fun _ => Subsingleton.elim (α := ZMod 1) _ _, by simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, one⟩
  · intro n hn
    rcases eq_or_lt_of_le hn with rfl | h
    · simp
    · exact ⟨fun _ => by omega, fun _ => key n h⟩
  · intro n hn
    rcases eq_or_lt_of_le hn with rfl | h
    · simp [Nat.not_prime_one]
    · exact Nat.totient_eq_iff_prime (by omega)
  · intro G _ _ _ n hn
    have : Fintype G := Fintype.ofFinite G
    have h1 : ∀ g : G, Subgroup.zpowers g = ⊤ ↔ orderOf g = n := by
      intro g
      rw [← Nat.card_zpowers, ← hn]
      constructor
      · intro h; rw [h, Subgroup.card_top]
      · intro h; exact Subgroup.eq_top_of_card_eq _ h
    rw [Nat.card_congr (Equiv.subtypeEquivRight h1), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, hn])
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨by omega⟩
    refine ⟨?_, ?_, key n hn, ?_⟩
    · intro u
      constructor
      · intro hu
        have hc : Nat.Coprime u.val n := by
          have := (ZMod.isUnit_iff_coprime u.val n).mp (by rwa [ZMod.natCast_zmod_val])
          exact this
        have h0 : u.val ≠ 0 := by
          rw [Ne, ZMod.val_eq_zero]; exact hu.ne_zero
        exact ⟨u.val, by
          rw [mem_filter, mem_Ico]
          exact ⟨⟨Nat.one_le_iff_ne_zero.mpr h0, ZMod.val_lt u⟩, hc⟩, ZMod.natCast_zmod_val u⟩
      · rintro ⟨a, ha, rfl⟩
        exact (ZMod.isUnit_iff_coprime a n).mpr (mem_filter.mp ha).2
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at ha hb
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_cast_of_lt ha.1.2, ZMod.val_cast_of_lt hb.1.2] at this
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · refine ⟨by simp, ⟨fun h => ?_⟩⟩
    have := h.one.2
    simp at this

/-- Atom `x.grp.foundations.generators-and-totient.04.solution`. -/
theorem missing_step :
    (∀ (G : Type*) [Group G] [Finite G] (n : ℕ), Nat.card G = n →
      (∀ x : G, ∃! d, d ∈ Nat.divisors n ∧ orderOf x = d) ∧
      n = ∑ d ∈ Nat.divisors n, Nat.card {x : G // orderOf x = d}) ∧
    (∀ (G : Type*) [Group G] (g : G), Subgroup.zpowers g = ⊤ → ∀ n : ℕ, Nat.card G = n → 1 ≤ n →
      (∀ k : ℕ, orderOf (g ^ k) = n / Nat.gcd n k ∧ orderOf (g ^ k) ∣ n) ∧
      (∀ d ∈ Nat.divisors n, Nat.card {x : G // orderOf x = d} = Nat.totient d) ∧
      n = ∑ d ∈ Nat.divisors n, Nat.totient d) ∧
    (Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 1} = 1 ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 2} = 3 ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 4} = 0 ∧
      Nat.totient 2 = 1 ∧ Nat.totient 4 = 2) := by
  have part : ∀ (G : Type _) [Group G] [Finite G] (n : ℕ), Nat.card G = n →
      (∀ x : G, ∃! d, d ∈ Nat.divisors n ∧ orderOf x = d) ∧
      n = ∑ d ∈ Nat.divisors n, Nat.card {x : G // orderOf x = d} := by
    intro G _ _ n hn
    have : Fintype G := Fintype.ofFinite G
    have hn0 : n ≠ 0 := hn ▸ Nat.card_pos.ne'
    have hmem : ∀ x : G, orderOf x ∈ Nat.divisors n := fun x =>
      Nat.mem_divisors.mpr ⟨hn ▸ orderOf_dvd_natCard x, hn0⟩
    refine ⟨fun x => ⟨orderOf x, ⟨hmem x, rfl⟩, fun d hd => hd.2.symm⟩, ?_⟩
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := Nat.divisors n)
      (f := orderOf) (fun x _ => hmem x)
    rw [card_univ, ← Nat.card_eq_fintype_card, hn] at this
    refine this.trans (Finset.sum_congr rfl fun d _ => ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨part, ?_, ?_⟩
  · intro G _ g hgen n hn hn1
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype G := Fintype.ofFinite G
    have hg : orderOf g = n := by
      rw [← hn, ← Nat.card_zpowers, hgen, Subgroup.card_top]
    have hcyc : IsCyclic G := ⟨g, fun x => by
      have : x ∈ Subgroup.zpowers g := hgen ▸ Subgroup.mem_top x
      exact this⟩
    refine ⟨fun k => ⟨?_, ?_⟩, ?_, (Nat.sum_totient n).symm⟩
    · rw [(isOfFinOrder_of_finite g).orderOf_pow, hg]
    · rw [← hn]; exact orderOf_dvd_natCard _
    · intro d hd
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_orderOf_eq_totient
        (by rw [← Nat.card_eq_fintype_card, hn]; exact (Nat.mem_divisors.mp hd).1)
  · have h1 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x = 1 ↔ x = 1 :=
      fun x => orderOf_eq_one_iff
    have hsq : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x = 2 ↔ x ≠ 1 :=
      fun x => by
        rw [orderOf_eq_prime_iff]
        exact ⟨fun h => h.2, fun h => ⟨hsq x, h⟩⟩
    have h4 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), ¬ orderOf x = 4 := by
      intro x h
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (hsq x))
      omega
    refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · rw [Nat.card_congr (Equiv.subtypeEquivRight h1)]
      simp
    · rw [Nat.card_congr (Equiv.subtypeEquivRight h2), Nat.card_eq_fintype_card]
      decide
    · have : IsEmpty {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 4} :=
        ⟨fun x => h4 x.1 x.2⟩
      exact Nat.card_of_isEmpty

private lemma v22 : ∀ x : ZMod 23, x ≠ 0 → ((x ^ 2 ≠ 1 ∧ x ^ 11 ≠ 1) ↔
    x ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21} : Finset (ZMod 23))) := by decide

private lemma v11 : ∀ x : ZMod 23, x ≠ 0 → ((x ^ 11 = 1 ∧ x ≠ 1) ↔
    x ∈ ({2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset (ZMod 23))) := by decide

private lemma v2 : ∀ x : ZMod 23, x ≠ 0 → ((x ^ 2 = 1 ∧ x ≠ 1) ↔ x = 22) := by decide

private lemma five_mem : (5 : ZMod 23) ∈
    ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21} : Finset (ZMod 23)) := by decide

/-- Atom `x.grp.foundations.generators-and-totient.06.solution`. -/
theorem units_mod_23 :
    Nat.card (ZMod 23)ˣ = 22 ∧
    (∀ u : (ZMod 23)ˣ, (u : ZMod 23) = 5 → orderOf u = 22 ∧ Subgroup.zpowers u = ⊤) ∧
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21].map (fun k => (5 : ZMod 23) ^ k) =
      [5, 10, 20, 17, 11, 22, 21, 19, 15, 7, 14] ∧
    [2, 4, 6, 8, 10, 12, 14, 16, 18, 20].map (fun k => (5 : ZMod 23) ^ k) =
      [2, 4, 8, 16, 9, 18, 13, 3, 6, 12] ∧
    (∀ u : (ZMod 23)ˣ, orderOf u = 22 ↔
      (u : ZMod 23) ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21} : Finset (ZMod 23))) ∧
    (∀ u : (ZMod 23)ˣ, orderOf u = 11 ↔
      (u : ZMod 23) ∈ ({2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset (ZMod 23))) ∧
    (∀ u : (ZMod 23)ˣ, orderOf u = 2 ↔ (u : ZMod 23) = 22) ∧
    (22 : ZMod 23) = -1 ∧ Nat.totient 22 = 10 := by
  have hp : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hcard : Nat.card (ZMod 23)ˣ = 22 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hdiv : ∀ u : (ZMod 23)ˣ, orderOf u = 1 ∨ orderOf u = 2 ∨ orderOf u = 11 ∨
      orderOf u = 22 := by
    intro u
    have h : orderOf u ∈ Nat.divisors 22 :=
      Nat.mem_divisors.mpr ⟨hcard ▸ orderOf_dvd_natCard u, by norm_num⟩
    have e : Nat.divisors 22 = {1, 2, 11, 22} := by decide
    simpa [e] using h
  have h2 : ∀ u : (ZMod 23)ˣ, orderOf u = 2 ↔ u ^ 2 = 1 ∧ u ≠ 1 := fun u =>
    orderOf_eq_prime_iff
  have h11 : ∀ u : (ZMod 23)ˣ, orderOf u = 11 ↔ u ^ 11 = 1 ∧ u ≠ 1 := fun u => by
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact orderOf_eq_prime_iff
  have h22 : ∀ u : (ZMod 23)ˣ, orderOf u = 22 ↔ u ^ 2 ≠ 1 ∧ u ^ 11 ≠ 1 := by
    intro u
    constructor
    · intro h
      constructor <;> intro hc <;>
        have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hc) <;> omega
    · rintro ⟨a, b⟩
      rcases hdiv u with h | h | h | h
      · rw [orderOf_eq_one_iff] at h; subst h; simp at a
      · exact absurd (by rw [← h]; exact pow_orderOf_eq_one u) a
      · exact absurd (by rw [← h]; exact pow_orderOf_eq_one u) b
      · exact h
  have o22 : ∀ u : (ZMod 23)ˣ, orderOf u = 22 ↔
      (u : ZMod 23) ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21} : Finset (ZMod 23)) := by
    intro u
    rw [h22, ← v22 _ u.ne_zero]
    simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  refine ⟨hcard, ?_, by decide, by decide, o22, ?_, ?_, by decide, by decide⟩
  · intro u hu
    have h : orderOf u = 22 := (o22 u).mpr (by rw [hu]; exact five_mem)
    refine ⟨h, Subgroup.eq_top_of_card_eq _ ?_⟩
    rw [Nat.card_zpowers, h, hcard]
  · intro u
    rw [h11, ← v11 _ u.ne_zero]
    simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  · intro u
    rw [h2, ← v2 _ u.ne_zero]
    simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]

/-- Atom `x.grp.foundations.generators-and-totient.07.solution`. -/
theorem totient_true_false :
    ((¬ ∀ n : ℕ, 1 ≤ n → Nat.totient n ∣ n) ∧ ¬ Nat.totient 3 ∣ 3 ∧
      Nat.totient 1 ∣ 1 ∧ Nat.totient 2 ∣ 2) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ∣ b → Nat.totient a ∣ Nat.totient b) ∧
    ((¬ ∀ n : ℕ, 1 ≤ n → n ≤ 2 * Nat.totient n) ∧ ¬ 6 ≤ 2 * Nat.totient 6 ∧
      ∀ n ∈ Icc 1 5, n ≤ 2 * Nat.totient n) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.totient (n ^ 2) = n * Nat.totient n) := by
  have w3 : ¬ Nat.totient 3 ∣ 3 := by decide
  have w6 : ¬ 6 ≤ 2 * Nat.totient 6 := by decide
  refine ⟨⟨fun h => w3 (h 3 (by norm_num)), w3, by decide, by decide⟩,
    fun a b _ _ h => Nat.totient_dvd_of_dvd h,
    ⟨fun h => w6 (h 6 (by norm_num)), w6, by decide⟩, ?_⟩
  intro n hn
  have h := Nat.totient_gcd_mul_totient_mul n n
  rw [Nat.gcd_self, ← sq] at h
  have hp : 0 < Nat.totient n := Nat.totient_pos.mpr hn
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [h]; ring

/-- Atom `x.grp.foundations.generators-and-totient.08.solution`. -/
theorem totient_even_and_sum :
    (∀ n : ℕ, 3 ≤ n → Even (Nat.totient n)) ∧
    (∀ n : ℕ, 2 ≤ n →
      2 * ∑ a ∈ (Icc 1 n).filter (fun a => Nat.gcd a n = 1), a = n * Nat.totient n) ∧
    (∑ a ∈ (Icc 1 1).filter (fun a => Nat.gcd a 1 = 1), a = 1 ∧ 2 * 1 ≠ 1 * Nat.totient 1 ∧
      1 ∈ (Icc 1 1).filter (fun a => Nat.gcd a 1 = 1) ∧
      1 - 1 ∉ (Icc 1 1).filter (fun a => Nat.gcd a 1 = 1)) := by
  refine ⟨fun n hn => Nat.totient_even (by omega), ?_, by decide, by decide, by decide, by decide⟩
  intro n hn
  set U := (Icc 1 n).filter (fun a => Nat.gcd a n = 1) with hU
  have hlt : ∀ a ∈ U, 1 ≤ a ∧ a < n ∧ Nat.gcd a n = 1 := by
    intro a ha
    rw [hU, mem_filter, mem_Icc] at ha
    refine ⟨ha.1.1, lt_of_le_of_ne ha.1.2 ?_, ha.2⟩
    rintro rfl
    rw [Nat.gcd_self] at ha; omega
  have hmap : ∀ a ∈ U, n - a ∈ U := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hlt a ha
    rw [hU, mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left h2.le).mpr h3⟩
  have hsum : ∑ a ∈ U, a = ∑ a ∈ U, (n - a) := by
    refine Finset.sum_nbij' (fun a => n - a) (fun a => n - a) hmap hmap ?_ ?_ ?_
    · intro a ha; have := hlt a ha; omega
    · intro a ha; have := hlt a ha; omega
    · intro a ha; have := hlt a ha; omega
  have hcard : U.card = Nat.totient n := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, mem_range, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm n a]
    constructor
    · intro ha; exact ⟨(hlt a ha).2.1, (hlt a ha).2.2⟩
    · rintro ⟨h, h'⟩
      rw [hU, mem_filter, mem_Icc]
      refine ⟨⟨?_, h.le⟩, h'⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h'; omega
      · exact ha
  calc 2 * ∑ a ∈ U, a = ∑ a ∈ U, a + ∑ a ∈ U, (n - a) := by rw [two_mul]; nth_rw 2 [hsum]
    _ = ∑ a ∈ U, n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => by have := hlt a ha; omega
    _ = n * Nat.totient n := by rw [sum_const, smul_eq_mul, hcard, mul_comm]

/-- Atom `x.grp.foundations.generators-and-totient.09.solution`. -/
theorem totient_identity_lines (n : ℕ) (hn : 1 ≤ n) :
    let P : Finset (ℕ × ℕ) := (Nat.divisors n).biUnion fun d =>
      ((Icc 1 d).filter (fun a => Nat.gcd a d = 1)).image (fun a => (d, a));
    let f : ℕ → ℕ × ℕ := fun k => (n / Nat.gcd k n, k / Nat.gcd k n);
    (∀ p : ℕ × ℕ, p ∈ P ↔ p.1 ∣ n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.2 p.1 = 1) ∧
    P.card = ∑ d ∈ Nat.divisors n, Nat.totient d ∧
    (∀ k ∈ Icc 1 n, f k ∈ P ∧ ((f k).2 : ℚ) / (f k).1 = (k : ℚ) / n) ∧
    Set.InjOn f (Icc 1 n) ∧
    (∀ p ∈ P, p.2 * (n / p.1) ∈ Icc 1 n ∧ Nat.gcd (p.2 * (n / p.1)) n = n / p.1 ∧
      f (p.2 * (n / p.1)) = p) ∧
    Set.BijOn f (Icc 1 n) P ∧
    n = P.card ∧
    n = ∑ d ∈ Nat.divisors n, Nat.totient d ∧
    ((3 : ℚ) / 12).den = 4 ∧ Nat.gcd 3 12 = 3 := by
  intro P f
  have hmemP : ∀ p : ℕ × ℕ, p ∈ P ↔ p.1 ∣ n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.2 p.1 = 1 := by
    rintro ⟨d, a⟩
    simp only [P, mem_biUnion, Nat.mem_divisors, mem_image, mem_filter, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨d', ⟨hd, _⟩, a', ⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩
      exact ⟨hd, h1, h2, h3⟩
    · rintro ⟨hd, h1, h2, h3⟩
      exact ⟨d, ⟨hd, by omega⟩, a, ⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩
  have hphi : ∀ d : ℕ, 1 ≤ d →
      ((Icc 1 d).filter (fun a => Nat.gcd a d = 1)).card = Nat.totient d := by
    intro d hd
    rw [Nat.totient_eq_card_coprime]
    rcases eq_or_lt_of_le hd with rfl | h
    · decide
    congr 1
    ext a
    simp only [mem_filter, mem_Icc, mem_range, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm d a]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
      rintro rfl
      rw [Nat.gcd_self] at h3; omega
    · rintro ⟨h2, h3⟩
      refine ⟨⟨?_, h2.le⟩, h3⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h3; omega
      · exact ha
  have hcardP : P.card = ∑ d ∈ Nat.divisors n, Nat.totient d := by
    rw [card_biUnion]
    · refine sum_congr rfl fun d hd => ?_
      rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      exact hphi d (Nat.pos_of_mem_divisors hd)
    · intro d _ e _ hde
      rw [Function.onFun, disjoint_left]
      intro p hp hq
      obtain ⟨a, _, rfl⟩ := mem_image.mp hp
      obtain ⟨b, _, h⟩ := mem_image.mp hq
      exact hde (Prod.mk.inj h).1.symm
  have hf : ∀ k ∈ Icc 1 n, f k ∈ P ∧ ((f k).2 : ℚ) / (f k).1 = (k : ℚ) / n := by
    intro k hk
    rw [mem_Icc] at hk
    have hc : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_right _ (by omega)
    have hk' := Nat.gcd_dvd_left k n
    have hn' := Nat.gcd_dvd_right k n
    refine ⟨(hmemP _).mpr ⟨Nat.div_dvd_of_dvd hn', ?_, Nat.div_le_div_right hk.2,
      Nat.coprime_div_gcd_div_gcd hc⟩, ?_⟩
    · exact (Nat.le_div_iff_mul_le hc).mpr (by simpa using Nat.le_of_dvd (by omega) hk')
    · simp only [f]
      have hcq : (Nat.gcd k n : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [Nat.cast_div hk' hcq, Nat.cast_div hn' hcq]
      field_simp
  have hinj : Set.InjOn f (Icc 1 n) := by
    intro k hk l hl h
    have h1 := (hf k (by simpa using hk)).2
    have h2 := (hf l (by simpa using hl)).2
    rw [h, h2] at h1
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact_mod_cast ((div_left_inj₀ hnq).mp h1).symm
  have hsurj : ∀ p ∈ P, p.2 * (n / p.1) ∈ Icc 1 n ∧ Nat.gcd (p.2 * (n / p.1)) n = n / p.1 ∧
      f (p.2 * (n / p.1)) = p := by
    rintro ⟨d, a⟩ hp
    obtain ⟨hd, h1, h2, h3⟩ := (hmemP _).mp hp
    simp only at hd h1 h2 h3 ⊢
    have hd0 : 0 < d := by omega
    obtain ⟨q, hq⟩ := hd
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · omega
      · exact h
    have hnd : n / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd0]
    have hg : Nat.gcd (a * q) n = q := by
      rw [hq, Nat.gcd_mul_right, h3, one_mul]
    rw [hnd]
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hq0, hq ▸ Nat.mul_le_mul_right q h2⟩, hg, ?_⟩
    simp only [f, hg]
    rw [Nat.mul_div_cancel _ hq0, hq, Nat.mul_div_cancel _ hq0]
  have hbij : Set.BijOn f (Icc 1 n) P :=
    ⟨fun k hk => (hf k (by simpa using hk)).1, hinj, fun p hp =>
      ⟨_, by simpa using (hsurj p hp).1, (hsurj p hp).2.2⟩⟩
  have hnP : n = P.card := by
    have := Finset.card_nbij f (fun k hk => (hf k hk).1) hinj hbij.surjOn
    simpa using this
  refine ⟨hmemP, hcardP, hf, hinj, hsurj, hbij, hnP, hnP.trans hcardP, ?_, by decide⟩
  have : (3 : ℚ) / 12 = ((4 : ℕ) : ℚ)⁻¹ := by norm_num
  rw [this, Rat.inv_natCast_den_of_pos (by norm_num)]

/-- Atom `x.grp.foundations.generators-and-totient.10.solution`. -/
theorem flawed_multiplicativity :
    (2 % 2 = 0 % 2 ∧ (2 : ℤ) ∣ 0 - 2 ∧ ¬ (4 : ℤ) ∣ 0 - 2 ∧
      ¬ Set.InjOn (fun x : ℕ => (x % 2, x % 2)) (range (2 * 2))) ∧
    (Nat.totient 4 = 2 ∧ Nat.totient 2 * Nat.totient 2 = 1 ∧
      ¬ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.totient (m * n) = Nat.totient m * Nat.totient n) ∧
    (∀ N : ℕ, ((range N).filter (fun x => Nat.gcd x N = 1)).card = Nat.totient N) ∧
    (∀ m n x y : ℕ, (x % m, x % n) = (y % m, y % n) →
      (m : ℤ) ∣ (x : ℤ) - y ∧ (n : ℤ) ∣ (x : ℤ) - y ∧ (Nat.lcm m n : ℤ) ∣ (x : ℤ) - y) ∧
    (∀ m n x : ℕ,
      (Nat.gcd x (m * n) = 1 ↔ Nat.gcd x m = 1 ∧ Nat.gcd x n = 1) ∧
      (Nat.gcd x m = 1 ∧ Nat.gcd x n = 1 ↔
        Nat.gcd (x % m) m = 1 ∧ Nat.gcd (x % n) n = 1)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Set.InjOn (fun x : ℕ => (x % m, x % n)) (range (m * n)) →
        Set.BijOn (fun x : ℕ => (x % m, x % n)) (range (m * n)) (range m ×ˢ range n) ∧
        Set.BijOn (fun x : ℕ => (x % m, x % n))
          ((range (m * n)).filter (fun x => Nat.gcd x (m * n) = 1))
          (((range m).filter (fun x => Nat.gcd x m = 1)) ×ˢ
            ((range n).filter (fun x => Nat.gcd x n = 1))) ∧
        Nat.totient (m * n) = Nat.totient m * Nat.totient n) ∧
    (∀ m n : ℕ, Nat.Coprime m n →
      Set.InjOn (fun x : ℕ => (x % m, x % n)) (range (m * n))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (Nat.lcm m n = m * n ↔ Nat.Coprime m n)) := by
  have count : ∀ N : ℕ, ((range N).filter (fun x => Nat.gcd x N = 1)).card = Nat.totient N := by
    intro N
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, mem_range, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm N a]
  have six : ∀ m n x : ℕ,
      (Nat.gcd x (m * n) = 1 ↔ Nat.gcd x m = 1 ∧ Nat.gcd x n = 1) ∧
      (Nat.gcd x m = 1 ∧ Nat.gcd x n = 1 ↔
        Nat.gcd (x % m) m = 1 ∧ Nat.gcd (x % n) n = 1) := by
    intro m n x
    refine ⟨Nat.coprime_mul_iff_right, ?_⟩
    have h : ∀ k : ℕ, Nat.gcd (x % k) k = Nat.gcd x k := fun k => by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    rw [h, h]
  have lc : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (Nat.lcm m n = m * n ↔ Nat.Coprime m n) := by
    intro m n hm hn
    refine ⟨fun h => ?_, fun h => h.lcm_eq_mul⟩
    have e := Nat.gcd_mul_lcm m n
    rw [h] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hm hn) (by rw [one_mul]; exact e)
  refine ⟨⟨by decide, by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩, count, ?_, six,
    ?_, ?_, lc⟩
  · intro h
    have := h (x₁ := 0) (by simp) (x₂ := 2) (by simp) rfl
    exact absurd this (by decide)
  · intro h
    have := h 2 2 (by norm_num) (by norm_num)
    exact absurd this (by decide)
  · intro m n x y h
    have hm : (m : ℤ) ∣ (x : ℤ) - y :=
      Nat.modEq_iff_dvd.mp (show y ≡ x [MOD m] from (Prod.mk.inj h).1.symm)
    have hn : (n : ℤ) ∣ (x : ℤ) - y :=
      Nat.modEq_iff_dvd.mp (show y ≡ x [MOD n] from (Prod.mk.inj h).2.symm)
    refine ⟨hm, hn, ?_⟩
    rw [Int.natCast_dvd] at hm hn ⊢
    exact Nat.lcm_dvd hm hn
  · intro m n hm hn hinj
    set ρ := fun x : ℕ => (x % m, x % n) with hρ
    have hmaps : ∀ x ∈ range (m * n), ρ x ∈ range m ×ˢ range n := by
      intro x _
      simp only [hρ, mem_product, mem_range]
      exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hn⟩
    have himg : (range (m * n)).image ρ = range m ×ˢ range n := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr hmaps)
      rw [card_image_of_injOn hinj, card_product, card_range, card_range, card_range]
    have hsur : ∀ p ∈ range m ×ˢ range n, ∃ x ∈ range (m * n), ρ x = p := by
      intro p hp
      rw [← himg, mem_image] at hp
      exact hp
    have b1 : Set.BijOn ρ (range (m * n)) (range m ×ˢ range n) := by
      refine ⟨fun x hx => ?_, hinj, fun p hp => ?_⟩
      · simpa only [mem_coe, coe_product, Set.mem_prod, mem_product] using hmaps x hx
      · rw [← coe_product, mem_coe] at hp
        obtain ⟨x, hx, h⟩ := hsur p hp
        exact ⟨x, hx, h⟩
    have b2 : Set.BijOn ρ ((range (m * n)).filter (fun x => Nat.gcd x (m * n) = 1))
        (((range m).filter (fun x => Nat.gcd x m = 1)) ×ˢ
          ((range n).filter (fun x => Nat.gcd x n = 1))) := by
      refine ⟨fun x hx => ?_, hinj.mono ?_, fun p hp => ?_⟩
      · rw [coe_filter] at hx
        have h := (six m n x).2.mp ((six m n x).1.mp hx.2)
        simp only [Set.mem_prod, coe_filter, Set.mem_ofPred_eq, mem_range, hρ]
        exact ⟨⟨Nat.mod_lt _ hm, h.1⟩, Nat.mod_lt _ hn, h.2⟩
      · intro x hx
        rw [coe_filter] at hx
        exact hx.1
      · simp only [Set.mem_prod, coe_filter, Set.mem_ofPred_eq, mem_range] at hp
        obtain ⟨⟨p1, g1⟩, p2, g2⟩ := hp
        obtain ⟨x, hx, h⟩ := hsur p (by simp [mem_product, p1, p2])
        refine ⟨x, ?_, h⟩
        rw [coe_filter]
        refine ⟨hx, (six m n x).1.mpr ((six m n x).2.mpr ?_)⟩
        rw [← h] at g1 g2
        exact ⟨g1, g2⟩
    refine ⟨b1, b2, ?_⟩
    have b3 := b2
    rw [← coe_product] at b3
    have := Finset.card_nbij ρ b3.mapsTo b3.injOn b3.surjOn
    rwa [card_product, count, count, count] at this
  · intro m n h x hx y hy he
    have h1 : x ≡ y [MOD m] := (Prod.mk.inj he).1
    have h2 : x ≡ y [MOD n] := (Prod.mk.inj he).2
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    exact h3.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)

/-- Atom `x.grp.foundations.generators-and-totient.12.solution`. -/
theorem planes_over_fp :
    (∀ p : ℕ, p.Prime →
      Nat.card {x : ZMod p × ZMod p // addOrderOf x = p} = p ^ 2 - 1 ∧
      Nat.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} = p + 1) ∧
    ((∀ H : AddSubgroup (ZMod 3 × ZMod 3), Nat.card H = 3 ↔
        H = AddSubgroup.zmultiples (1, 0) ∨ H = AddSubgroup.zmultiples (0, 1) ∨
        H = AddSubgroup.zmultiples (1, 1) ∨ H = AddSubgroup.zmultiples (1, 2)) ∧
      [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)].Pairwise
        (fun a b => AddSubgroup.zmultiples a ≠ AddSubgroup.zmultiples b) ∧
      (∀ a ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)], ∀ x : ZMod 3 × ZMod 3,
        x ∈ AddSubgroup.zmultiples a ↔ x = 0 ∨ x = a ∨ x = 2 • a) ∧
      (∀ x : ZMod 3 × ZMod 3, x ≠ 0 →
        ∃! a, a ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)] ∧
          x ∈ AddSubgroup.zmultiples a)) := by
  have main : ∀ p : ℕ, p.Prime →
      Nat.card {x : ZMod p × ZMod p // addOrderOf x = p} = p ^ 2 - 1 ∧
      ∃ f : Option (ZMod p) → {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p},
        Function.Bijective f ∧
        (∀ b, (f (some b)).1 = AddSubgroup.zmultiples (1, b)) ∧
        (f none).1 = AddSubgroup.zmultiples (0, 1) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hord : ∀ x : ZMod p × ZMod p, addOrderOf x = p ↔ x ≠ 0 := by
      intro x
      have hx : p • x = 0 := by
        ext <;> simp [nsmul_eq_mul]
      rw [addOrderOf_eq_prime_iff]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    have hcardz : ∀ x : ZMod p × ZMod p, x ≠ 0 → Nat.card (AddSubgroup.zmultiples x) = p :=
      fun x hx => by rw [Nat.card_zmultiples]; exact (hord x).mpr hx
    have heq : ∀ (H : AddSubgroup (ZMod p × ZMod p)), Nat.card H = p → ∀ x ∈ H, x ≠ 0 →
        AddSubgroup.zmultiples x = H := by
      intro H hH x hxH hx
      apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hxH)
      rw [hH, hcardz x hx]
    have hne1 : ∀ b : ZMod p, ((1 : ZMod p), b) ≠ 0 := fun b h => by
      have := congrArg Prod.fst h
      exact one_ne_zero this
    have hne0 : ((0 : ZMod p), (1 : ZMod p)) ≠ 0 := fun h => by
      have := congrArg Prod.snd h
      exact one_ne_zero this
    constructor
    · rw [Nat.card_congr (Equiv.subtypeEquivRight hord), Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, sq]
      simp
    · refine ⟨fun o => o.elim ⟨_, hcardz _ hne0⟩ (fun b => ⟨_, hcardz _ (hne1 b)⟩), ⟨?_, ?_⟩,
        fun b => rfl, rfl⟩
      · have key : ∀ b c : ZMod p, AddSubgroup.zmultiples ((1 : ZMod p), b) =
            AddSubgroup.zmultiples (1, c) → b = c := by
          intro b c h
          have hm : ((1 : ZMod p), b) ∈ AddSubgroup.zmultiples ((1 : ZMod p), c) :=
            h ▸ AddSubgroup.mem_zmultiples _
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
          have h1 := congrArg Prod.fst hk
          have h2 := congrArg Prod.snd hk
          simp only [Prod.smul_mk, zsmul_eq_mul, mul_one] at h1 h2
          rw [h1, one_mul] at h2
          exact h2.symm
        have key0 : ∀ b : ZMod p, AddSubgroup.zmultiples ((1 : ZMod p), b) ≠
            AddSubgroup.zmultiples (0, 1) := by
          intro b h
          have hm : ((1 : ZMod p), b) ∈ AddSubgroup.zmultiples ((0 : ZMod p), (1 : ZMod p)) :=
            h ▸ AddSubgroup.mem_zmultiples _
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
          have h1 := congrArg Prod.fst hk
          simp at h1
        rintro (_ | b) (_ | c) h
        · rfl
        · exact absurd (congrArg Subtype.val h).symm (key0 c)
        · exact absurd (congrArg Subtype.val h) (key0 b)
        · rw [key b c (congrArg Subtype.val h)]
      · rintro ⟨H, hH⟩
        have hbot : H ≠ ⊥ := by
          rintro rfl
          rw [AddSubgroup.card_bot] at hH
          exact hp.one_lt.ne hH
        obtain ⟨x, hxH, hx⟩ : ∃ x ∈ H, x ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hbot ((AddSubgroup.eq_bot_iff_forall H).mpr hc)
        by_cases h1 : x.1 = 0
        · refine ⟨none, Subtype.ext ?_⟩
          have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
          have hm : ((0 : ZMod p), (1 : ZMod p)) ∈ H := by
            have := H.nsmul_mem hxH (x.2⁻¹).val
            have e : (x.2⁻¹).val • x = (0, 1) := by
              ext
              · simp [h1]
              · simp [nsmul_eq_mul, h2]
            rwa [e] at this
          exact heq H hH _ hm hne0
        · refine ⟨some (x.1⁻¹ * x.2), Subtype.ext ?_⟩
          have hm : ((1 : ZMod p), x.1⁻¹ * x.2) ∈ H := by
            have := H.nsmul_mem hxH (x.1⁻¹).val
            have e : (x.1⁻¹).val • x = (1, x.1⁻¹ * x.2) := by
              ext
              · simp [nsmul_eq_mul, h1]
              · simp [nsmul_eq_mul]
            rwa [e] at this
          exact heq H hH _ hm (hne1 _)
  have mem3 : ∀ a ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)],
      ∀ x : ZMod 3 × ZMod 3, x ∈ AddSubgroup.zmultiples a ↔ x = 0 ∨ x = a ∨ x = 2 • a := by
    intro a ha x
    have h3 : addOrderOf a = 3 := by
      have hz : ∀ b ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)],
          3 • b = 0 ∧ b ≠ 0 := by decide
      exact addOrderOf_eq_prime (hz a ha).1 (hz a ha).2
    rw [(isOfFinAddOrder_of_finite a).mem_zmultiples_iff_mem_range_addOrderOf, h3]
    have e : Finset.range 3 = {0, 1, 2} := by decide
    simp only [e, mem_image, mem_insert, mem_singleton, or_and_right, exists_or,
      exists_eq_left, zero_nsmul, one_nsmul, eq_comm]
  have once : ∀ x : ZMod 3 × ZMod 3, x ≠ 0 →
      ∃! a, a ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)] ∧
        x ∈ AddSubgroup.zmultiples a := by
    intro x hx
    have d : ∀ x : ZMod 3 × ZMod 3, x ≠ 0 →
        ∃ a ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)],
          (x = 0 ∨ x = a ∨ x = 2 • a) ∧
          ∀ b ∈ [((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)],
            (x = 0 ∨ x = b ∨ x = 2 • b) → b = a := by decide
    obtain ⟨a, ha, h, u⟩ := d x hx
    exact ⟨a, ⟨ha, (mem3 a ha x).mpr h⟩, fun b hb => u b hb.1 ((mem3 b hb.1 x).mp hb.2)⟩
  refine ⟨fun p hp => ⟨(main p hp).1, ?_⟩, ?_, ?_, mem3, once⟩
  · obtain ⟨f, hf, _⟩ := (main p hp).2
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Finite.card_option, Nat.card_zmod]
  · obtain ⟨f, hf, hs, h0⟩ := (main 3 Nat.prime_three).2
    intro H
    constructor
    · intro hH
      obtain ⟨o, ho⟩ := hf.2 ⟨H, hH⟩
      have ho' : (f o).1 = H := congrArg Subtype.val ho
      rcases o with _ | b
      · exact Or.inr (Or.inl (ho'.symm.trans h0))
      · have hb : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
        rw [hs] at ho'
        rcases hb b with rfl | rfl | rfl
        · exact Or.inl ho'.symm
        · exact Or.inr (Or.inr (Or.inl ho'.symm))
        · exact Or.inr (Or.inr (Or.inr ho'.symm))
    · rintro (rfl | rfl | rfl | rfl)
      · rw [← hs 0]; exact (f (some 0)).2
      · rw [← h0]; exact (f none).2
      · rw [← hs 1]; exact (f (some 1)).2
      · rw [← hs 2]; exact (f (some 2)).2
  · obtain ⟨f, hf, hs, h0⟩ := (main 3 Nat.prime_three).2
    have ne : ∀ a b : Option (ZMod 3), a ≠ b → (f a).1 ≠ (f b).1 :=
      fun a b h e => h (hf.1 (Subtype.ext e))
    have n1 := ne (some 0) none (by decide)
    have n2 := ne (some 0) (some 1) (by decide)
    have n3 := ne (some 0) (some 2) (by decide)
    have n4 := ne none (some 1) (by decide)
    have n5 := ne none (some 2) (by decide)
    have n6 := ne (some 1) (some 2) (by decide)
    simp only [hs, h0] at n1 n2 n3 n4 n5 n6
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩

/-- Atom `x.grp.foundations.generators-and-totient.13.solution`. -/
theorem totient_values :
    (∀ n : ℕ, 1 ≤ n →
      (Nat.totient n = 1 ↔ n ∈ ({1, 2} : Finset ℕ)) ∧
      (Nat.totient n = 2 ↔ n ∈ ({3, 4, 6} : Finset ℕ)) ∧
      (Nat.totient n = 4 ↔ n ∈ ({5, 8, 10, 12} : Finset ℕ)) ∧
      (Nat.totient n = 6 ↔ n ∈ ({7, 9, 14, 18} : Finset ℕ)) ∧
      (Nat.totient n = 8 ↔ n ∈ ({15, 16, 20, 24, 30} : Finset ℕ)) ∧
      Nat.totient n ≠ 14) ∧
    (∀ n : ℕ, 1 ≤ n → Odd (Nat.totient n) → Nat.totient n = 1) := by
  have bound : ∀ (m N : ℕ), 0 < m → m ≤ 14 → N ≠ 0 →
      (∀ p < 16, ∀ k < 5, p.Prime → 1 ≤ k → p ^ (k - 1) * (p - 1) ∣ m → p ^ k ∣ N) →
      ∀ n, Nat.totient n = m → n ∈ Nat.divisors N := by
    intro m N hm hm14 hN h n hn
    refine Nat.mem_divisors.mpr ⟨?_, hN⟩
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hd : p ^ (k - 1) * (p - 1) ∣ m := by
      rw [← Nat.totient_prime_pow hp hk0, ← hn]
      exact Nat.totient_dvd_of_dvd hk
    have h1 : p - 1 ≤ m := Nat.le_of_dvd hm (dvd_trans (dvd_mul_left _ _) hd)
    have h2 : p ^ (k - 1) ≤ m := Nat.le_of_dvd hm (dvd_trans (dvd_mul_right _ _) hd)
    have h3 : k < 5 := by
      by_contra hc
      have : 2 ^ 4 ≤ p ^ (k - 1) :=
        le_trans (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_left hp.two_le _)
      omega
    exact h p (by omega) k h3 hp hk0 hd
  have value : ∀ (m N : ℕ) (S : Finset ℕ), 0 < m → m ≤ 14 → N ≠ 0 →
      (∀ p < 16, ∀ k < 5, p.Prime → 1 ≤ k → p ^ (k - 1) * (p - 1) ∣ m → p ^ k ∣ N) →
      (Nat.divisors N).filter (fun n => Nat.totient n = m) = S →
      ∀ n, Nat.totient n = m ↔ n ∈ S := by
    intro m N S hm hm14 hN h hS n
    rw [← hS, mem_filter]
    exact ⟨fun hn => ⟨bound m N hm hm14 hN h n hn, hn⟩, fun hn => hn.2⟩
  have v1 := value 1 2 {1, 2} (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  have v2 := value 2 12 {3, 4, 6} (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  have v4 := value 4 120 {5, 8, 10, 12} (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  have v6 := value 6 252 {7, 9, 14, 18} (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  have v8 := value 8 240 {15, 16, 20, 24, 30} (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  have v14 := value 14 12 ∅ (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  refine ⟨fun n _ => ⟨v1 n, v2 n, v4 n, v6 n, v8 n, fun h => by simpa using (v14 n).mp h⟩, ?_⟩
  intro n hn hodd
  rcases le_or_gt n 2 with h | h
  · exact (v1 n).mpr (by
      have : n = 1 ∨ n = 2 := by omega
      simpa using this)
  · exact absurd (Nat.totient_even h) (Nat.not_even_iff_odd.mpr hodd)

/-- Atom `x.grp.foundations.generators-and-totient.14.solution`. -/
theorem gcd_sum :
    (∀ n : ℕ, 1 ≤ n →
      (∀ d ∈ Nat.divisors n,
        ((Icc 1 n).filter (fun k => Nat.gcd k n = d)).card = Nat.totient (n / d)) ∧
      ∑ k ∈ Icc 1 n, Nat.gcd k n = ∑ d ∈ Nat.divisors n, d * Nat.totient (n / d) ∧
      ∑ d ∈ Nat.divisors n, Nat.totient d = n) ∧
    ∑ k ∈ Icc 1 12, Nat.gcd k 12 = 40 ∧
    ∑ d ∈ Nat.divisors 12, d * Nat.totient (12 / d) = 40 := by
  refine ⟨fun n hn => ?_, by decide, by decide⟩
  have hA : ∀ d ∈ Nat.divisors n,
      ((Icc 1 n).filter (fun k => Nat.gcd k n = d)).card = Nat.totient (n / d) := by
    intro d hd
    rw [Nat.totient_div_of_dvd (Nat.mem_divisors.mp hd).1]
    refine Finset.card_nbij' (fun k => if k = n then 0 else k) (fun k => if k = 0 then n else k)
      ?_ ?_ ?_ ?_
    · intro k hk
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, mem_range] at hk ⊢
      split_ifs with h
      · subst h
        exact ⟨by omega, by rw [Nat.gcd_zero_right, ← hk.2, Nat.gcd_self]⟩
      · exact ⟨by omega, by rw [Nat.gcd_comm]; exact hk.2⟩
    · intro k hk
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, mem_range] at hk ⊢
      split_ifs with h
      · subst h
        refine ⟨⟨hn, le_rfl⟩, ?_⟩
        rw [Nat.gcd_self, ← hk.2, Nat.gcd_zero_right]
      · exact ⟨by omega, by rw [Nat.gcd_comm]; exact hk.2⟩
    · intro k hk
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hk
      by_cases h : k = n
      · simp [h]
      · have : k ≠ 0 := by omega
        simp [h, this]
    · intro k hk
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hk
      by_cases h : k = 0
      · simp [h]
      · have : k ≠ n := by omega
        simp [h, this]
  refine ⟨hA, ?_, Nat.sum_totient n⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Icc 1 n) (t := Nat.divisors n)
    (g := fun k => Nat.gcd k n)
    (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩)]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_congr rfl (g := fun _ => d) (fun k hk => (mem_filter.mp hk).2), sum_const, hA d hd,
    smul_eq_mul, mul_comm]

/-- Atom `x.grp.foundations.generators-and-totient.15.solution`. -/
theorem totient_products :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Nat.totient m * Nat.totient n * Nat.gcd m n =
        Nat.totient (m * n) * Nat.totient (Nat.gcd m n) ∧
      (Nat.totient (m * n) = Nat.totient m * Nat.totient n ↔ Nat.gcd m n = 1)) ∧
    (∀ n : ℕ, Odd n → Nat.totient (2 * n) = Nat.totient n) ∧
    (∀ n : ℕ, 2 ≤ n → Even n → Nat.totient (2 * n) = 2 * Nat.totient n) ∧
    (Nat.totient (3 * 1) = 2 * Nat.totient 1 ∧ Nat.totient (3 * 2) = 2 * Nat.totient 2 ∧
      Nat.totient (3 * 3) = 6 ∧ 2 * Nat.totient 3 = 4 ∧
      ¬ ∀ n : ℕ, 1 ≤ n → Nat.totient (3 * n) = 2 * Nat.totient n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (Nat.totient (3 * n) = 2 * Nat.totient n ↔ ¬ 3 ∣ n) ∧
      (3 ∣ n → Nat.totient (3 * n) = 3 * Nat.totient n)) := by
  refine ⟨?_, ?_, ?_, ⟨by decide, by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro m n hm hn
    have h := Nat.totient_gcd_mul_totient_mul m n
    have hid : Nat.totient m * Nat.totient n * Nat.gcd m n =
        Nat.totient (m * n) * Nat.totient (Nat.gcd m n) := by
      rw [← h, mul_comm]
    refine ⟨hid, fun he => ?_, fun hc => Nat.totient_mul hc⟩
    have hpos : 0 < Nat.totient (m * n) := Nat.totient_pos.mpr (Nat.mul_pos hm hn)
    rw [← he] at hid
    have hc : Nat.gcd m n = Nat.totient (Nat.gcd m n) := Nat.eq_of_mul_eq_mul_left hpos hid
    have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
    by_contra hne
    have := Nat.totient_lt (Nat.gcd m n) (by omega)
    omega
  · intro n hn
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hn), Nat.totient_two, one_mul]
  · intro n _ hn
    exact Nat.totient_two_mul_of_even hn
  · intro h
    exact absurd (h 3 (by norm_num)) (by decide)
  · intro n hn
    have h3 : 3 ∣ n → Nat.totient (3 * n) = 3 * Nat.totient n := fun h =>
      Nat.totient_mul_of_dvd h
    refine ⟨⟨fun he h => ?_, fun h => ?_⟩, h3⟩
    · have := Nat.totient_pos.mpr hn
      rw [h3 h] at he
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h]

end Arche.Lessons.Sol.L1.B20
