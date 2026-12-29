import Mathlib

/-!
Certificates for claims of the inquiry on unique factorisation: the monoids of positive integers
with remainder `1` on division by `m`, real polynomials without negative coefficients, and the
splittings of a row.
-/

namespace Arche.Lessons.Claims.UF1

open Nat Polynomial

/-- The positive integers congruent to `1` modulo `m`, as a monoid under multiplication. -/
def W (m : ℕ) : Submonoid ℕ where
  carrier := {n | 0 < n ∧ (n : ZMod m) = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨Nat.mul_pos ha hb, by simp [ha', hb']⟩

theorem memW {m n : ℕ} : n ∈ W m ↔ 0 < n ∧ (n : ZMod m) = 1 := Iff.rfl

instance (m : ℕ) : Subsingleton (W m)ˣ := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ u : (W m)ˣ, u = 1 := by
    intro u
    have h1 : ((u : W m) : ℕ) * ((↑u⁻¹ : W m) : ℕ) = 1 := by
      rw [← Submonoid.coe_mul, u.mul_inv, Submonoid.coe_one]
    exact Units.ext (Subtype.ext (Nat.eq_one_of_mul_eq_one_right h1))
  rw [h a, h b]

theorem cast_eq_one_iff_mod (m n : ℕ) : (n : ZMod m) = 1 ↔ n % m = 1 % m := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

/-- Irreducibility in `W m` through divisors in `ℕ`. -/
theorem irreducible_W {m : ℕ} (x : W m) :
    Irreducible x ↔ (x : ℕ) ≠ 1 ∧ ∀ d : ℕ, d ∣ x → (d : ZMod m) = 1 → d = 1 ∨ d = x := by
  have hx := x.2
  rw [memW] at hx
  rw [irreducible_iff]
  simp only [isUnit_iff_eq_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (Subtype.ext h), fun d hd hd1 => ?_⟩
    obtain ⟨e, he⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
    have he1 : (e : ZMod m) = 1 := by
      have := hx.2
      rw [he, Nat.cast_mul, hd1, one_mul] at this
      exact this
    rcases h2 (a := ⟨d, hd0, hd1⟩) (b := ⟨e, he0, he1⟩) (Subtype.ext he) with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · have h' : e = 1 := congrArg Subtype.val h
      right; rw [he, h', mul_one]
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]; rfl), fun a b hab => ?_⟩
    have hab' : (x : ℕ) = a * b := by rw [hab]; rfl
    rcases h2 a ⟨b, hab'⟩ a.2.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · right
      apply Subtype.ext
      rw [h] at hab'
      exact Nat.eq_of_mul_eq_mul_left hx.1 (by simpa using hab'.symm)

theorem coprime_of_mem {m n p : ℕ} (h : (n : ZMod m) = 1) (hp : p ∣ n) :
    IsUnit (p : ZMod m) := by
  obtain ⟨k, rfl⟩ := hp
  rw [Nat.cast_mul] at h
  exact IsUnit.of_mul_eq_one _ h

/-- When there are only two classes of units, the irreducible elements are the primes of class
`1` and the products of two primes of the other class. -/
theorem irreducible_two_classes {m : ℕ}
    (two : ∀ u v : ZMod m, IsUnit u → IsUnit v → u ≠ 1 → v ≠ 1 → u * v = 1)
    (x : W m) (hx : Irreducible x) :
    ((x : ℕ).Prime ∧ ((x : ℕ) : ZMod m) = 1) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ZMod m) ≠ 1 ∧ (q : ZMod m) ≠ 1 ∧ (x : ℕ) = p * q := by
  have hx2 := x.2
  rw [memW] at hx2
  rw [irreducible_W] at hx
  obtain ⟨hne, hirr⟩ := hx
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ (x : ℕ) ∧ (p : ZMod m) = 1
  · obtain ⟨p, hp, hpx, hp1⟩ := h
    rcases hirr p hpx hp1 with h | h
    · exact absurd h hp.ne_one
    · left; rw [← h]; exact ⟨hp, hp1⟩
  · right
    push Not at h
    obtain ⟨p, hp, y, hy⟩ := Nat.exists_prime_and_dvd hne |>.imp fun p h => h
    have hp1 := h p hp ⟨y, hy⟩
    have hy1 : y ≠ 1 := by
      rintro rfl
      rw [mul_one] at hy
      exact hp1 (hy ▸ hx2.2)
    obtain ⟨q, hq, z, hz⟩ := Nat.exists_prime_and_dvd hy1
    have hqx : q ∣ (x : ℕ) := ⟨p * z, by rw [hy, hz]; ring⟩
    have hq1 := h q hq hqx
    have hpq : ((p * q : ℕ) : ZMod m) = 1 := by
      rw [Nat.cast_mul]
      exact two _ _ (coprime_of_mem hx2.2 ⟨y, hy⟩) (coprime_of_mem hx2.2 hqx) hp1 hq1
    rcases hirr (p * q) ⟨z, by rw [hy, hz]; ring⟩ hpq with h' | h'
    · exact absurd (Nat.eq_one_of_mul_eq_one_right h') hp.ne_one
    · exact ⟨p, q, hp, hq, hp1, hq1, h'.symm⟩

/-- `indivisible-step-four` -/
theorem indivisible_step_four (n : ℕ) (hn : 1 < n) (hW : n % 4 = 1) :
    (¬ ∃ a b : ℕ, a % 4 = 1 ∧ b % 4 = 1 ∧ 1 < a ∧ 1 < b ∧ n = a * b) ↔
      n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ n = p * q := by
  constructor
  · intro h
    have hn4 : (n : ZMod 4) = 1 := (cast_eq_one_iff_mod 4 n).2 hW
    have hirr : Irreducible (⟨n, by omega, hn4⟩ : W 4) := by
      rw [irreducible_W]
      refine ⟨by simp; omega, fun d hd hd1 => ?_⟩
      obtain ⟨e, he⟩ := hd
      simp only at he ⊢
      have hd4 : d % 4 = 1 := (cast_eq_one_iff_mod 4 d).1 hd1
      have he4 : e % 4 = 1 := by
        rw [he, Nat.mul_mod, hd4] at hW; omega
      by_contra hc
      push Not at hc
      have h1 : 1 < d := by omega
      have h2 : 1 < e := by
        have : e ≠ 0 := by rintro rfl; omega
        have : e ≠ 1 := by rintro rfl; exact hc.2 (by rw [he, mul_one])
        omega
      exact h ⟨d, e, hd4, he4, h1, h2, he⟩
    have two : ∀ u v : ZMod 4, IsUnit u → IsUnit v → u ≠ 1 → v ≠ 1 → u * v = 1 := by
      unfold IsUnit; decide
    rcases irreducible_two_classes two _ hirr with h' | ⟨p, q, hp, hq, hp1, hq1, hpq⟩
    · exact Or.inl h'.1
    · right
      simp only at hpq
      have key : ∀ r : ℕ, r ∣ n → (r : ZMod 4) ≠ 1 → r % 4 = 3 := by
        rintro r ⟨k, hk⟩ hr
        have hr1 : r % 4 ≠ 1 := fun h => hr ((cast_eq_one_iff_mod 4 r).2 h)
        have : (r % 4) * (k % 4) % 4 = 1 := by rw [← Nat.mul_mod, ← hk]; exact hW
        have h0 : r % 4 ≠ 0 := by intro h; rw [h] at this; simp at this
        have h2 : r % 4 ≠ 2 := by intro h; rw [h] at this; omega
        omega
      exact ⟨p, q, hp, hq, key p ⟨q, hpq⟩ hp1, key q ⟨p, by rw [hpq, mul_comm]⟩ hq1, hpq⟩
  · rintro h ⟨a, b, ha4, hb4, ha, hb, hab⟩
    rcases h with h | ⟨p, q, hp, hq, hp3, hq3, hpq⟩
    · rcases h.eq_one_or_self_of_dvd a ⟨b, hab⟩ with h1 | h1
      · omega
      · rw [← h1] at hab
        have : b = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by omega)
        omega
    · have had : a ∣ p * q := ⟨b, by rw [← hpq, hab]⟩
      obtain ⟨c, d, hc, hd, rfl⟩ := Nat.dvd_mul.1 had
      rcases hp.eq_one_or_self_of_dvd c hc with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd d hd with rfl | rfl
      · omega
      · omega
      · omega
      · have : b = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < c * d) (by rw [mul_one, ← hab, hpq])
        omega

/-- `prime-in-step-four` -/
theorem prime_in_step_four :
    (∀ p a b c : ℕ, p.Prime → p % 4 = 1 → 0 < a → a % 4 = 1 → 0 < b → b % 4 = 1 → 0 < c →
      c % 4 = 1 → a * b = p * c →
      (p ∣ a ∧ (a / p) % 4 = 1) ∨ (p ∣ b ∧ (b / p) % 4 = 1)) ∧
    ((∃ k : ℕ, k % 4 = 1 ∧ 21 * 21 = 9 * k) ∧ ¬ 9 ∣ 21) := by
  refine ⟨?_, ⟨49, by norm_num, by norm_num⟩, by norm_num⟩
  intro p a b c hp hp4 _ ha4 _ hb4 _ _ h
  have key : ∀ x : ℕ, x % 4 = 1 → p ∣ x → (x / p) % 4 = 1 := by
    rintro x hx ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left _ hp.pos]
    rw [Nat.mul_mod, hp4] at hx
    omega
  rcases (Nat.Prime.dvd_mul hp).1 ⟨c, h⟩ with h' | h'
  · exact Or.inl ⟨h', key a ha4 h'⟩
  · exact Or.inr ⟨h', key b hb4 h'⟩

/-- `three-square-classes` -/
theorem three_square_classes (m : ℕ) (p q l : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (r s t : ZMod m) (hpr : (p : ZMod m) = r) (hqs : (q : ZMod m) = s) (hlt : (l : ZMod m) = t)
    (hr : r ^ 2 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hrs : r * s = t)
    (hr1 : r ≠ 1) (hs1 : s ≠ 1) (ht1 : t ≠ 1) :
    ∃ x a b c : W m, (x : ℕ) = p * q * l ∧ (a : ℕ) = p ^ 2 ∧ (b : ℕ) = q ^ 2 ∧ (c : ℕ) = l ^ 2 ∧
      Irreducible x ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ x ^ 2 = a * b * c := by
  have hsq : ∀ (p : ℕ), p.Prime → (p : ZMod m) ≠ 1 → ((p : ZMod m)) ^ 2 = 1 →
      ∃ a : W m, (a : ℕ) = p ^ 2 ∧ Irreducible a := by
    intro p hp h1 h2
    refine ⟨⟨p ^ 2, pow_pos hp.pos 2, by rw [Nat.cast_pow]; exact h2⟩, rfl, ?_⟩
    rw [irreducible_W]
    refine ⟨(Nat.one_lt_pow two_ne_zero hp.one_lt).ne', fun d hd hd1 => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
    interval_cases j
    · simp
    · rw [pow_one] at hd1; exact absurd hd1 h1
    · exact Or.inr rfl
  have hrt : r * t = s := by rw [← hrs, ← mul_assoc, ← sq, hr, one_mul]
  have hst : s * t = r := by rw [← hrs, mul_left_comm, ← sq, hs, mul_one]
  have hrst : r * s * t = 1 := by rw [hrs, ← sq, ht]
  obtain ⟨a, ha, hai⟩ := hsq p hp (hpr ▸ hr1) (hpr ▸ hr)
  obtain ⟨b, hb, hbi⟩ := hsq q hq (hqs ▸ hs1) (hqs ▸ hs)
  obtain ⟨c, hc, hci⟩ := hsq l hl (hlt ▸ ht1) (hlt ▸ ht)
  have hx : p * q * l ∈ W m := ⟨Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hl.pos,
    by rw [Nat.cast_mul, Nat.cast_mul, hpr, hqs, hlt, hrst]⟩
  refine ⟨⟨_, hx⟩, a, b, c, rfl, ha, hb, hc, ?_, hai, hbi, hci, ?_⟩
  · rw [irreducible_W]
    refine ⟨fun h => ?_, fun d hd hd1 => ?_⟩
    · have h' : p * q * l = 1 := h
      exact hl.ne_one (Nat.eq_one_of_mul_eq_one_left h')
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.1 hy
    rcases hp.eq_one_or_self_of_dvd u hu with h1 | h1 <;>
      rcases hq.eq_one_or_self_of_dvd v hv with h2 | h2 <;>
      rcases hl.eq_one_or_self_of_dvd z hz with h3 | h3 <;>
      subst u v z <;>
      simp only [Nat.cast_mul, Nat.cast_one, one_mul, mul_one, hpr, hqs, hlt] at hd1
    · left; simp
    · exact absurd hd1 ht1
    · exact absurd hd1 hs1
    · rw [hst] at hd1; exact absurd hd1 hr1
    · exact absurd hd1 hr1
    · rw [hrt] at hd1; exact absurd hd1 hs1
    · rw [hrs] at hd1; exact absurd hd1 ht1
    · right; rfl
  · apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, ha, hb, hc]
    ring

/-- Factorisation into irreducible elements of `W m` is unique up to order. -/
def Unique' (m : ℕ) : Prop :=
  ∀ s t : Multiset (W m), (∀ x ∈ s, Irreducible x) → (∀ x ∈ t, Irreducible x) →
    s.prod = t.prod → s = t

/-- Any two factorisations of one element have the same number of factors. -/
def HalfFactorial (m : ℕ) : Prop :=
  ∀ s t : Multiset (W m), (∀ x ∈ s, Irreducible x) → (∀ x ∈ t, Irreducible x) →
    s.prod = t.prod → s.card = t.card

theorem unique_one_two {m : ℕ} (h : m = 1 ∨ m = 2) : Unique' m := by
  have prime : ∀ x : W m, Irreducible x → (x : ℕ).Prime := by
    intro x hx
    rw [irreducible_W] at hx
    have hx2 := x.2
    rw [memW] at hx2
    rw [Nat.prime_def]
    refine ⟨by omega, fun d hd => hx.2 d hd ?_⟩
    rcases h with rfl | rfl
    · exact Subsingleton.elim _ _
    · have hu := coprime_of_mem hx2.2 hd
      have : ∀ u : ZMod 2, IsUnit u → u = 1 := by unfold IsUnit; decide
      exact this _ hu
  intro s t hs ht hst
  have key : ∀ s : Multiset (W m), (∀ x ∈ s, Irreducible x) →
      UniqueFactorizationMonoid.normalizedFactors ((s.prod : W m) : ℕ) = s.map Subtype.val := by
    intro s hs
    rw [Submonoid.coe_multiset_prod,
      UniqueFactorizationMonoid.normalizedFactors_multiset_prod]
    · induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
          ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)),
          UniqueFactorizationMonoid.normalizedFactors_irreducible
            (prime a (hs a (Multiset.mem_cons_self _ _))).prime.irreducible,
          normalize_eq, Multiset.singleton_add]
    · intro h0
      obtain ⟨x, _, hx⟩ := Multiset.mem_map.1 h0
      have := x.2
      rw [memW] at this
      omega
  have := key s hs
  rw [hst, key t ht] at this
  exact (Multiset.map_injective Subtype.val_injective this).symm

theorem half_two {m : ℕ}
    (two : ∀ u v : ZMod m, IsUnit u → IsUnit v → u ≠ 1 → v ≠ 1 → u * v = 1) :
    HalfFactorial m := by
  classical
  let w : ℕ → ℕ := fun p => if (p : ZMod m) = 1 then 2 else 1
  let f : ℕ → ℕ := fun n => (n.primeFactorsList.map w).sum
  have fmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b := by
    intro a b ha hb
    simp only [f]
    rw [((Nat.perm_primeFactorsList_mul ha hb).map w).sum_eq, List.map_append, List.sum_append]
  have fp : ∀ p : ℕ, p.Prime → f p = w p := by
    intro p hp; simp [f, Nat.primeFactorsList_prime hp]
  have firr : ∀ x : W m, Irreducible x → f x = 2 := by
    intro x hx
    rcases irreducible_two_classes two x hx with ⟨hp, h1⟩ | ⟨p, q, hp, hq, hp1, hq1, h⟩
    · rw [fp _ hp]; simp [w, h1]
    · rw [h, fmul _ _ hp.ne_zero hq.ne_zero, fp _ hp, fp _ hq]; simp [w, hp1, hq1]
  have key : ∀ s : Multiset (W m), (∀ x ∈ s, Irreducible x) →
      f ((s.prod : W m) : ℕ) = 2 * s.card := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; simp [f]
    | cons a s ih =>
      intro hs
      rw [Multiset.prod_cons, Submonoid.coe_mul,
        fmul _ _ (Nat.ne_of_gt a.2.1) (Nat.ne_of_gt (s.prod).2.1),
        firr a (hs a (Multiset.mem_cons_self _ _)),
        ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)), Multiset.card_cons]
      ring
  intro s t hs ht hst
  have := key s hs
  rw [hst, key t ht] at this
  omega

theorem exists_prime_cast (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) :
    ∃ p : ℕ, p.Prime ∧ (p : ZMod m) = u := by
  obtain ⟨p, _, hp, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit 0
  exact ⟨p, hp, h⟩

/-- A class whose square is not `1` gives lengths that differ. -/
theorem not_half_of_order (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) (hu : u ^ 2 ≠ 1) :
    ¬ HalfFactorial m := by
  intro H
  set k := orderOf u with hk
  have hk0 : 0 < k := orderOf_pos u
  have hk3 : 2 < k := by
    by_contra h
    have : k = 1 ∨ k = 2 := by omega
    rcases this with h | h
    · rw [hk, orderOf_eq_one_iff] at h; exact hu (by rw [h, one_pow])
    · exact hu (by rw [← h]; exact pow_orderOf_eq_one u)
  obtain ⟨p, hp, hpu⟩ := exists_prime_cast m u
  obtain ⟨q, hq, hqu⟩ := exists_prime_cast m u⁻¹
  have pw : ∀ (v : (ZMod m)ˣ), orderOf v = k → ∀ p : ℕ, p.Prime → (p : ZMod m) = v →
      ∃ a : W m, (a : ℕ) = p ^ k ∧ Irreducible a := by
    intro v hv p hp hpv
    have one : ∀ j, ((p ^ j : ℕ) : ZMod m) = 1 ↔ k ∣ j := by
      intro j
      rw [Nat.cast_pow, hpv, ← Units.val_pow_eq_pow_val, Units.val_eq_one, ← hv,
        orderOf_dvd_iff_pow_eq_one]
    refine ⟨⟨p ^ k, pow_pos hp.pos k, (one k).2 dvd_rfl⟩, rfl, ?_⟩
    rw [irreducible_W]
    refine ⟨(Nat.one_lt_pow hk0.ne' hp.one_lt).ne', fun d hd hd1 => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
    have hkj := (one j).1 hd1
    rcases Nat.eq_zero_or_pos j with h | h
    · left; rw [h, pow_zero]
    · right
      have := Nat.le_of_dvd h hkj
      show p ^ j = p ^ k
      rw [le_antisymm hj this]
  obtain ⟨a, ha, hai⟩ := pw u rfl p hp hpu
  obtain ⟨b, hb, hbi⟩ := pw u⁻¹ (orderOf_inv u) q hq hqu
  have hpq : p * q ∈ W m := ⟨Nat.mul_pos hp.pos hq.pos, by
    rw [Nat.cast_mul, hpu, hqu, Units.mul_inv]⟩
  have hu1 : (u : ZMod m) ≠ 1 := by
    rw [Ne, Units.val_eq_one]; rintro rfl; exact hu (one_pow _)
  have hpqi : Irreducible (⟨p * q, hpq⟩ : W m) := by
    rw [irreducible_W]
    refine ⟨fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right (show p * q = 1 from h)),
      fun d hd hd1 => ?_⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
    rcases hp.eq_one_or_self_of_dvd y hy with h1 | h1 <;>
      rcases hq.eq_one_or_self_of_dvd z hz with h2 | h2 <;> subst y z
    · left; simp
    · rw [one_mul, hqu, Units.val_eq_one, inv_eq_one] at hd1
      exact absurd (by rw [hd1, one_pow]) hu
    · rw [mul_one, hpu] at hd1; exact absurd hd1 hu1
    · right; rfl
  have := H (Multiset.replicate k ⟨p * q, hpq⟩) {a, b}
    (fun x hx => Multiset.eq_of_mem_replicate hx ▸ hpqi)
    (fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hai
      · rw [Multiset.mem_singleton.1 hx]; exact hbi)
    (by
      rw [Multiset.prod_replicate, Multiset.insert_eq_cons, Multiset.prod_cons,
        Multiset.prod_singleton]
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, ha, hb, mul_pow])
  simp at this
  omega

theorem not_half {m : ℕ} [NeZero m] (h : 2 < m.totient) : ¬ HalfFactorial m := by
  by_cases hsq : ∃ u : (ZMod m)ˣ, u ^ 2 ≠ 1
  · obtain ⟨u, hu⟩ := hsq
    exact not_half_of_order m u hu
  push Not at hsq
  rw [← ZMod.card_units_eq_totient, Fintype.two_lt_card_iff] at h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  obtain ⟨r, s, hr, hs, hrs⟩ : ∃ r s : (ZMod m)ˣ, r ≠ 1 ∧ s ≠ 1 ∧ r ≠ s := by
    by_cases ha : a = 1
    · exact ⟨b, c, fun h => hab (ha.trans h.symm), fun h => hac (ha.trans h.symm), hbc⟩
    by_cases hb : b = 1
    · exact ⟨a, c, ha, fun h => hbc (hb.trans h.symm), hac⟩
    exact ⟨a, b, ha, hb, hab⟩
  have ht1 : r * s ≠ 1 := by
    intro h
    apply hrs
    have : r * r = 1 := by rw [← sq]; exact hsq r
    exact mul_left_cancel (this.trans h.symm)
  obtain ⟨p, hp, hpu⟩ := exists_prime_cast m r
  obtain ⟨q, hq, hqu⟩ := exists_prime_cast m s
  obtain ⟨l, hl, hlu⟩ := exists_prime_cast m (r * s)
  have cv : ∀ v : (ZMod m)ˣ, (v : ZMod m) ^ 2 = 1 := fun v => by
    rw [← Units.val_pow_eq_pow_val, hsq v, Units.val_one]
  have ne : ∀ v : (ZMod m)ˣ, v ≠ 1 → (v : ZMod m) ≠ 1 := fun v hv h => hv (Units.val_eq_one.1 h)
  obtain ⟨x, a', b', c', _, _, _, _, hx, ha, hb, hc, heq⟩ :=
    three_square_classes m p q l hp hq hl r s (r * s : (ZMod m)ˣ) hpu hqu hlu
      (cv r) (cv s) (cv _) (Units.val_mul r s).symm (ne r hr) (ne s hs) (ne _ ht1)
  intro H
  have := H {x, x} {a', b', c'}
    (fun y hy => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption)
    (fun y hy => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption)
    (by
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
      rw [← sq, heq, mul_assoc])
  simp at this

theorem two_classes_of_totient {m : ℕ} [NeZero m] (h : m.totient ≤ 2) :
    ∀ u v : ZMod m, IsUnit u → IsUnit v → u ≠ 1 → v ≠ 1 → u * v = 1 := by
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩ hu hv
  rw [Ne, Units.val_eq_one] at hu hv
  rw [← Units.val_mul, Units.val_eq_one]
  rw [← ZMod.card_units_eq_totient] at h
  have three : ∀ a b c : (ZMod m)ˣ, a ≠ b → a ≠ c → b ≠ c → False := fun a b c h1 h2 h3 =>
    absurd (Fintype.two_lt_card_iff.2 ⟨a, b, c, h1, h2, h3⟩) (by omega)
  have huv : u = v := by
    by_contra hc
    exact three 1 u v (Ne.symm hu) (Ne.symm hv) hc
  subst huv
  by_contra hc
  exact three 1 u u⁻¹ (Ne.symm hu) (fun h => hu (inv_eq_one.1 h.symm))
    (fun h => hc (by nth_rewrite 2 [h]; exact mul_inv_cancel u))

theorem totient_le_two_iff {m : ℕ} (hm : 1 ≤ m) :
    m.totient ≤ 2 ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  constructor
  · intro h
    have h12 : m ∣ 12 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have h1 : (p ^ k).totient ≤ 2 :=
        le_trans (Nat.le_of_dvd (Nat.totient_pos.2 hm) (Nat.totient_dvd_of_dvd hpk)) h
      rw [Nat.totient_prime_pow hp hk] at h1
      have h2 := hp.two_le
      have h3 : p - 1 ≤ 2 := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)) h1
      have h4 : p ^ (k - 1) ≤ 2 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h1
      have h5 : k - 1 < 2 := by
        by_contra hc
        have : 2 ^ 2 ≤ p ^ (k - 1) :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_left h2 _)
        omega
      have hp3 : p ≤ 3 := by omega
      interval_cases p
      · have : k ≤ 2 := by omega
        interval_cases k <;> norm_num
      · have : k = 1 := by
          by_contra hc
          have : k = 2 := by omega
          subst this
          norm_num at h4
        subst this; norm_num
    have hle := Nat.le_of_dvd (by norm_num) h12
    interval_cases m <;> first | omega | (exact absurd h (by decide))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- `step-unique` -/
theorem step_unique (m : ℕ) (hm : 1 ≤ m) :
    (Unique' m ↔ m.totient = 1) ∧ (m.totient = 1 ↔ m = 1 ∨ m = 2) := by
  refine ⟨?_, Nat.totient_eq_one_iff⟩
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro H
    have HF : HalfFactorial m := fun s t hs ht h => congrArg _ (H s t hs ht h)
    by_cases hsq : ∃ u : (ZMod m)ˣ, u ^ 2 ≠ 1
    · obtain ⟨u, hu⟩ := hsq
      exact absurd HF (not_half_of_order m u hu)
    push Not at hsq
    by_contra hc
    have h1 : 1 < Fintype.card (ZMod m)ˣ := by
      rw [ZMod.card_units_eq_totient]
      have := Nat.totient_pos.2 hm
      omega
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card h1 1
    obtain ⟨p, _, hp, hpu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit 0
    obtain ⟨q, hqp, hq, hqu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit p
    have hu1 : (u : ZMod m) ≠ 1 := fun h => hu (Units.val_eq_one.1 h)
    have hu2 : (u : ZMod m) * u = 1 := by
      rw [← sq, ← Units.val_pow_eq_pow_val, hsq u, Units.val_one]
    have irr : ∀ a b : ℕ, a.Prime → b.Prime → (a : ZMod m) = u → (b : ZMod m) = u →
        ∃ x : W m, (x : ℕ) = a * b ∧ Irreducible x := by
      intro a b ha hb hau hbu
      have hab : a * b ∈ W m := ⟨Nat.mul_pos ha.pos hb.pos, by rw [Nat.cast_mul, hau, hbu, hu2]⟩
      refine ⟨⟨_, hab⟩, rfl, ?_⟩
      rw [irreducible_W]
      refine ⟨fun h => ha.ne_one (Nat.eq_one_of_mul_eq_one_right (show a * b = 1 from h)),
        fun d hd hd1 => ?_⟩
      obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
      rcases ha.eq_one_or_self_of_dvd y hy with h1 | h1 <;>
        rcases hb.eq_one_or_self_of_dvd z hz with h2 | h2 <;> subst y z
      · left; simp
      · rw [one_mul, hbu] at hd1; exact absurd hd1 hu1
      · rw [mul_one, hau] at hd1; exact absurd hd1 hu1
      · right; rfl
    obtain ⟨x, hx, hxi⟩ := irr p p hp hp hpu hpu
    obtain ⟨y, hy, hyi⟩ := irr q q hq hq hqu hqu
    obtain ⟨z, hz, hzi⟩ := irr p q hp hq hpu hqu
    have := H {x, y} {z, z}
      (fun w hw => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
      (fun w hw => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
      (by
        simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
        apply Subtype.ext
        simp only [Submonoid.coe_mul, hx, hy, hz]
        ring)
    have hxz : x ∈ ({z, z} : Multiset (W m)) := this ▸ Multiset.mem_cons_self _ _
    have hxz' : x = z := by
      simpa [Multiset.insert_eq_cons] using hxz
    have : p * p = p * q := by rw [← hx, ← hz, hxz']
    have := Nat.eq_of_mul_eq_mul_left hp.pos this
    omega
  · intro h
    exact unique_one_two (Nat.totient_eq_one_iff.1 h)


/-! ### Irreducible elements and lengths -/

/-- A prime of class `1` is irreducible in `W m`. -/
theorem irr_prime {m p : ℕ} (hp : p.Prime) (h : (p : ZMod m) = 1) :
    ∃ x : W m, (x : ℕ) = p ∧ Irreducible x := by
  refine ⟨⟨p, hp.pos, h⟩, rfl, ?_⟩
  rw [irreducible_W]
  exact ⟨hp.ne_one, fun d hd _ => hp.eq_one_or_self_of_dvd d hd⟩

/-- A product of two primes that are not of class `1`, but whose product is, is irreducible. -/
theorem irr_two {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp1 : (p : ZMod m) ≠ 1)
    (hq1 : (q : ZMod m) ≠ 1) (h : ((p * q : ℕ) : ZMod m) = 1) :
    ∃ x : W m, (x : ℕ) = p * q ∧ Irreducible x := by
  refine ⟨⟨p * q, Nat.mul_pos hp.pos hq.pos, h⟩, rfl, ?_⟩
  rw [irreducible_W]
  refine ⟨fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right (show p * q = 1 from h)),
    fun d hd hd1 => ?_⟩
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
  rcases hp.eq_one_or_self_of_dvd y hy with h1 | h1 <;>
    rcases hq.eq_one_or_self_of_dvd z hz with h2 | h2 <;> subst y z
  · left; simp
  · rw [one_mul] at hd1; exact absurd hd1 hq1
  · rw [mul_one] at hd1; exact absurd hd1 hp1
  · right; rfl

/-- With two classes of units, a factorisation has `a + b/2` factors. -/
theorem lengths_two {m : ℕ}
    (two : ∀ u v : ZMod m, IsUnit u → IsUnit v → u ≠ 1 → v ≠ 1 → u * v = 1)
    (x : W m) (s : Multiset (W m)) (hs : ∀ y ∈ s, Irreducible y) (hx : s.prod = x) :
    2 * s.card = 2 * (x : ℕ).primeFactorsList.countP (fun p : ℕ => decide ((p : ZMod m) = 1)) +
      (x : ℕ).primeFactorsList.countP (fun p : ℕ => !decide ((p : ZMod m) = 1)) := by
  classical
  let w : ℕ → ℕ := fun p => if (p : ZMod m) = 1 then 2 else 1
  let f : ℕ → ℕ := fun n => (n.primeFactorsList.map w).sum
  have fmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b := by
    intro a b ha hb
    simp only [f]
    rw [((Nat.perm_primeFactorsList_mul ha hb).map w).sum_eq, List.map_append, List.sum_append]
  have fp : ∀ p : ℕ, p.Prime → f p = w p := by
    intro p hp; simp [f, Nat.primeFactorsList_prime hp]
  have firr : ∀ y : W m, Irreducible y → f y = 2 := by
    intro y hy
    rcases irreducible_two_classes two y hy with ⟨hp, h1⟩ | ⟨p, q, hp, hq, hp1, hq1, h⟩
    · rw [fp _ hp]; simp [w, h1]
    · rw [h, fmul _ _ hp.ne_zero hq.ne_zero, fp _ hp, fp _ hq]; simp [w, hp1, hq1]
  have key : ∀ s : Multiset (W m), (∀ y ∈ s, Irreducible y) →
      f ((s.prod : W m) : ℕ) = 2 * s.card := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; simp [f]
    | cons a s ih =>
      intro hs
      rw [Multiset.prod_cons, Submonoid.coe_mul,
        fmul _ _ (Nat.ne_of_gt a.2.1) (Nat.ne_of_gt (s.prod).2.1),
        firr a (hs a (Multiset.mem_cons_self _ _)),
        ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy)), Multiset.card_cons]
      ring
  have count : ∀ L : List ℕ, (L.map w).sum =
      2 * L.countP (fun p : ℕ => decide ((p : ZMod m) = 1)) +
        L.countP (fun p : ℕ => !decide ((p : ZMod m) = 1)) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
      by_cases h : (a : ZMod m) = 1
      · simp [w, h]; omega
      · simp [w, h]; omega
  rw [← key s hs, hx]
  exact count _

/-- `step-lengths` -/
theorem step_lengths (m : ℕ) (hm : 1 ≤ m) :
    (HalfFactorial m ↔ m.totient ≤ 2) ∧
    (m.totient ≤ 2 ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) ∧
    (m.totient = 2 → ∃ r : ZMod m, IsUnit r ∧ r ≠ 1 ∧ r * r = 1 ∧
      (∀ u : ZMod m, IsUnit u → u = 1 ∨ u = r) ∧
      (∀ x : W m, Irreducible x ↔ ((x : ℕ).Prime ∧ ((x : ℕ) : ZMod m) = 1) ∨
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ZMod m) = r ∧ (q : ZMod m) = r ∧ (x : ℕ) = p * q) ∧
      (∀ x : W m, ∀ s : Multiset (W m), (∀ y ∈ s, Irreducible y) → s.prod = x →
        2 * s.card =
          2 * (x : ℕ).primeFactorsList.countP (fun p : ℕ => decide ((p : ZMod m) = 1)) +
            (x : ℕ).primeFactorsList.countP (fun p : ℕ => !decide ((p : ZMod m) = 1)))) ∧
    (∀ u : (ZMod m)ˣ, u ^ 2 ≠ 1 →
      3 ≤ orderOf u ∧
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ZMod m) = u ∧ (q : ZMod m) = (u⁻¹ : (ZMod m)ˣ)) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → (p : ZMod m) = u → (q : ZMod m) = (u⁻¹ : (ZMod m)ˣ) →
        ∃ a b c : W m, (a : ℕ) = p ^ orderOf u ∧ (b : ℕ) = q ^ orderOf u ∧ (c : ℕ) = p * q ∧
          Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ c ^ orderOf u = a * b) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨⟨fun H => ?_, fun h => half_two (two_classes_of_totient h)⟩, totient_le_two_iff hm,
    fun h2 => ?_, fun u hu => ?_⟩
  · by_contra h
    exact not_half (by omega) H
  · have two := two_classes_of_totient (m := m) h2.le
    have : 1 < Fintype.card (ZMod m)ˣ := by rw [ZMod.card_units_eq_totient]; omega
    obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card this 1
    have hv1 : (v : ZMod m) ≠ 1 := fun h => hv (Units.val_eq_one.1 h)
    have hvv : (v : ZMod m) * v = 1 := two _ _ v.isUnit v.isUnit hv1 hv1
    have cls : ∀ u : ZMod m, IsUnit u → u = 1 ∨ u = v := by
      intro u hu
      by_cases h : u = 1
      · exact Or.inl h
      · right
        have h1 := two u v hu v.isUnit h hv1
        calc u = u * ((v : ZMod m) * v) := by rw [hvv, mul_one]
          _ = v := by rw [← mul_assoc, h1, one_mul]
    refine ⟨v, v.isUnit, hv1, hvv, cls, fun x => ⟨fun hx => ?_, ?_⟩,
      fun x s hs h => lengths_two two x s hs h⟩
    · rcases irreducible_two_classes two x hx with h | ⟨p, q, hp, hq, hp1, hq1, h⟩
      · exact Or.inl h
      · right
        have un : ∀ r : ℕ, r ∣ (x : ℕ) → (r : ZMod m) ≠ 1 → (r : ZMod m) = v := by
          intro r hr h1
          exact (cls _ (coprime_of_mem x.2.2 hr)).resolve_left h1
        exact ⟨p, q, hp, hq, un p ⟨q, h⟩ hp1, un q ⟨p, by rw [h, mul_comm]⟩ hq1, h⟩
    · rintro (⟨hp, h1⟩ | ⟨p, q, hp, hq, hpr, hqr, h⟩)
      · obtain ⟨y, hy, hyi⟩ := irr_prime hp h1
        rwa [Subtype.ext hy] at hyi
      · obtain ⟨y, hy, hyi⟩ := irr_two hp hq (hpr ▸ hv1) (hqr ▸ hv1)
          (by rw [Nat.cast_mul, hpr, hqr, hvv])
        rwa [Subtype.ext (hy.trans h.symm)] at hyi
  · set k := orderOf u with hk
    have hk0 : 0 < k := orderOf_pos u
    have hk3 : 2 < k := by
      by_contra h
      have : k = 1 ∨ k = 2 := by omega
      rcases this with h | h
      · rw [hk, orderOf_eq_one_iff] at h; exact hu (by rw [h, one_pow])
      · exact hu (by rw [← h]; exact pow_orderOf_eq_one u)
    refine ⟨hk3, ?_, fun p q hp hq hpu hqu => ?_⟩
    · obtain ⟨p, hp, hpu⟩ := exists_prime_cast m u
      obtain ⟨q, hq, hqu⟩ := exists_prime_cast m u⁻¹
      exact ⟨p, q, hp, hq, hpu, hqu⟩
    have pw : ∀ (v : (ZMod m)ˣ), orderOf v = k → ∀ p : ℕ, p.Prime → (p : ZMod m) = v →
        ∃ a : W m, (a : ℕ) = p ^ k ∧ Irreducible a := by
      intro v hv p hp hpv
      have one : ∀ j, ((p ^ j : ℕ) : ZMod m) = 1 ↔ k ∣ j := by
        intro j
        rw [Nat.cast_pow, hpv, ← Units.val_pow_eq_pow_val, Units.val_eq_one, ← hv,
          orderOf_dvd_iff_pow_eq_one]
      refine ⟨⟨p ^ k, pow_pos hp.pos k, (one k).2 dvd_rfl⟩, rfl, ?_⟩
      rw [irreducible_W]
      refine ⟨(Nat.one_lt_pow hk0.ne' hp.one_lt).ne', fun d hd hd1 => ?_⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      have hkj := (one j).1 hd1
      rcases Nat.eq_zero_or_pos j with h | h
      · left; rw [h, pow_zero]
      · right
        have := Nat.le_of_dvd h hkj
        show p ^ j = p ^ k
        rw [le_antisymm hj this]
    obtain ⟨a, ha, hai⟩ := pw u rfl p hp hpu
    obtain ⟨b, hb, hbi⟩ := pw u⁻¹ (orderOf_inv u) q hq hqu
    have hu1 : (u : ZMod m) ≠ 1 := by
      rw [Ne, Units.val_eq_one]; rintro rfl; exact hu (one_pow _)
    have hu2 : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) ≠ 1 := by
      rw [Ne, Units.val_eq_one, inv_eq_one]; rintro rfl; exact hu (one_pow _)
    obtain ⟨c, hc, hci⟩ := irr_two (m := m) hp hq (hpu ▸ hu1) (hqu ▸ hu2)
      (by rw [Nat.cast_mul, hpu, hqu, Units.mul_inv])
    refine ⟨a, b, c, ha, hb, hc, hai, hbi, hci, ?_⟩
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, ha, hb, hc, mul_pow]

/-! ### Couples -/

/-- The factorisations of `n` into irreducible elements of `W 4`, up to order. -/
def Fac (n : ℕ) : Set (Multiset (W 4)) :=
  {s | (∀ x ∈ s, Irreducible x) ∧ ((s.prod : W 4) : ℕ) = n}

theorem two4 : ∀ u v : ZMod 4, IsUnit u → IsUnit v → u ≠ 1 → v ≠ 1 → u * v = 1 := by
  unfold IsUnit; decide

theorem couples_aux (k : ℕ) : ∀ P : Finset ℕ, P.card = 2 * k → (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
    (Fac (∏ p ∈ P, p)).Finite ∧ (Fac (∏ p ∈ P, p)).ncard = (2 * k - 1)‼ := by
  induction k with
  | zero =>
    intro P hP _
    have : P = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    have : Fac (∏ p ∈ (∅ : Finset ℕ), p) = {0} := by
      ext s
      simp only [Finset.prod_empty, Fac, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs, h⟩
        refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
        have h1 : (x : ℕ) ∣ 1 := by
          rw [← h, Submonoid.coe_multiset_prod]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hx)
        exact ((irreducible_W x).1 (hs x hx)).1 (Nat.dvd_one.1 h1)
      · rintro rfl; simp
    rw [this]
    exact ⟨Set.finite_singleton _, by simp [Nat.doubleFactorial]⟩
  | succ k ih =>
    intro P hP hPr
    obtain ⟨a, haP⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
    have ha := hPr a haP
    have mem : ∀ b ∈ P.erase a, a * b ∈ W 4 := by
      intro b hb
      have hb' := hPr b (Finset.mem_of_mem_erase hb)
      refine ⟨Nat.mul_pos ha.1.pos hb'.1.pos, (cast_eq_one_iff_mod 4 _).2 ?_⟩
      rw [Nat.mul_mod, ha.2, hb'.2]
    have irr : ∀ b (hb : b ∈ P.erase a), Irreducible (⟨a * b, mem b hb⟩ : W 4) := by
      intro b hb
      have hb' := hPr b (Finset.mem_of_mem_erase hb)
      have no : ∀ r : ℕ, r % 4 = 3 → (r : ZMod 4) ≠ 1 := by
        intro r hr h
        rw [cast_eq_one_iff_mod] at h
        omega
      rw [irreducible_W]
      refine ⟨fun h => ha.1.ne_one (Nat.eq_one_of_mul_eq_one_right (show a * b = 1 from h)),
        fun d hd hd1 => ?_⟩
      obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
      rcases ha.1.eq_one_or_self_of_dvd y hy with h1 | h1 <;>
        rcases hb'.1.eq_one_or_self_of_dvd z hz with h2 | h2 <;> subst y z
      · left; simp
      · rw [one_mul] at hd1; exact absurd hd1 (no _ hb'.2)
      · rw [mul_one] at hd1; exact absurd hd1 (no _ ha.2)
      · right; rfl
    let x : {b // b ∈ P.erase a} → W 4 := fun b => ⟨a * b.1, mem _ b.2⟩
    let Q : {b // b ∈ P.erase a} → Finset ℕ := fun b => (P.erase a).erase b.1
    have split : ∀ b : {b // b ∈ P.erase a}, ∏ p ∈ P, p = (a * b.1) * ∏ p ∈ Q b, p := by
      intro b
      rw [mul_assoc, Finset.mul_prod_erase _ (fun p => p) b.2,
        Finset.mul_prod_erase _ (fun p => p) haP]
    have Qfac : ∀ b : {b // b ∈ P.erase a},
        (Fac (∏ p ∈ Q b, p)).Finite ∧ (Fac (∏ p ∈ Q b, p)).ncard = (2 * k - 1)‼ := by
      intro b
      refine ih _ ?_ fun p hp => hPr p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      simp only [Q]
      rw [Finset.card_erase_of_mem b.2, Finset.card_erase_of_mem haP]
      omega
    have U : Fac (∏ p ∈ P, p) =
        ⋃ b, (fun s => x b ::ₘ s) '' Fac (∏ p ∈ Q b, p) := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨hs, h⟩
        have h1 : a ∣ (s.map Subtype.val).prod := by
          rw [← Submonoid.coe_multiset_prod, h]; exact Finset.dvd_prod_of_mem _ haP
        obtain ⟨y, hy, hay⟩ := ha.1.prime.exists_mem_multiset_dvd h1
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        have hzP : (z : ℕ) ∣ ∏ p ∈ P, p := by
          rw [← h, Submonoid.coe_multiset_prod]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hz)
        have inP : ∀ r : ℕ, r.Prime → r ∣ (z : ℕ) → r ∈ P := by
          intro r hr hrz
          obtain ⟨p, hp, hrp⟩ := hr.prime.exists_mem_finset_dvd (dvd_trans hrz hzP)
          rwa [(Nat.prime_dvd_prime_iff_eq hr (hPr p hp).1).1 hrp]
        obtain ⟨b, hb, hzb⟩ : ∃ b ∈ P.erase a, (z : ℕ) = a * b := by
          rcases irreducible_two_classes two4 z (hs z hz) with ⟨hp, h1⟩ | ⟨p, q, hp, hq, _, _, hpq⟩
          · exfalso
            have := (Nat.prime_dvd_prime_iff_eq ha.1 hp).1 hay
            rw [← this, cast_eq_one_iff_mod] at h1
            have := ha.2
            omega
          · have hpP := inP p hp ⟨q, hpq⟩
            have hqP := inP q hq ⟨p, by rw [hpq, mul_comm]⟩
            have hne : p ≠ q := by
              rintro rfl
              have h2 : p * p ∣ ∏ r ∈ P, r := hpq ▸ hzP
              rw [← Finset.mul_prod_erase _ (fun r => r) hpP] at h2
              have h3 := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
              obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd h3
              have := (Nat.prime_dvd_prime_iff_eq hp (hPr r (Finset.mem_of_mem_erase hr)).1).1 hpr
              exact (Finset.mem_erase.1 hr).1 this.symm
            rw [hpq] at hay
            rcases (Nat.Prime.dvd_mul ha.1).1 hay with h4 | h4
            · have := (Nat.prime_dvd_prime_iff_eq ha.1 hp).1 h4
              subst this
              exact ⟨q, Finset.mem_erase.2 ⟨hne.symm, hqP⟩, hpq⟩
            · have := (Nat.prime_dvd_prime_iff_eq ha.1 hq).1 h4
              subst this
              exact ⟨p, Finset.mem_erase.2 ⟨hne, hpP⟩, by rw [hpq, mul_comm]⟩
        have hzx : z = x ⟨b, hb⟩ := Subtype.ext hzb
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
        refine ⟨⟨b, hb⟩, t, ⟨fun y hy => hs y (Multiset.mem_cons_of_mem hy), ?_⟩, by rw [hzx]⟩
        rw [Multiset.prod_cons, Submonoid.coe_mul, split ⟨b, hb⟩, hzb] at h
        have hb' := hPr b (Finset.mem_of_mem_erase hb)
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha.1.pos hb'.1.pos) h
      · rintro ⟨b, t, ⟨ht, hp⟩, rfl⟩
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact irr _ b.2
          · exact ht y hy
        · rw [Multiset.prod_cons, Submonoid.coe_mul, hp, split b]
    have disj : Pairwise (Function.onFun Disjoint
        fun b => (fun s => x b ::ₘ s) '' Fac (∏ p ∈ Q b, p)) := by
      intro b c hbc
      rw [Function.onFun, Set.disjoint_left]
      rintro s ⟨t, _, rfl⟩ ⟨t', ⟨_, hp⟩, h⟩
      have hmem : x c ∈ x b ::ₘ t := by
        rw [← show x c ::ₘ t' = x b ::ₘ t from h]
        exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.1 hmem with h1 | h1
      · have : a * c.1 = a * b.1 := congrArg Subtype.val h1
        exact hbc (Subtype.ext (Nat.eq_of_mul_eq_mul_left ha.1.pos this).symm)
      · -- then `a` would divide the rest of the product twice
        have h2 : x b ::ₘ t = x c ::ₘ t' := h.symm
        have htprod : (((x b ::ₘ t).prod : W 4) : ℕ) = ∏ p ∈ P, p := by
          rw [h2, Multiset.prod_cons, Submonoid.coe_mul, hp, split c]
        obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h1
        have h3 : a * a ∣ ∏ p ∈ P, p := by
          rw [← htprod, Multiset.prod_cons, Multiset.prod_cons, Submonoid.coe_mul,
            Submonoid.coe_mul]
          exact ⟨b.1 * c.1 * ((u.prod : W 4) : ℕ), by simp only [x]; ring⟩
        rw [← Finset.mul_prod_erase _ (fun r => r) haP] at h3
        have h4 := Nat.dvd_of_mul_dvd_mul_left ha.1.pos h3
        obtain ⟨r, hr, har⟩ := ha.1.prime.exists_mem_finset_dvd h4
        have := (Nat.prime_dvd_prime_iff_eq ha.1 (hPr r (Finset.mem_of_mem_erase hr)).1).1 har
        exact (Finset.mem_erase.1 hr).1 this.symm
    have fin : ∀ b, ((fun s => x b ::ₘ s) '' Fac (∏ p ∈ Q b, p)).Finite :=
      fun b => (Qfac b).1.image _
    refine ⟨U ▸ Set.finite_iUnion fin, ?_⟩
    rw [U, Set.ncard_iUnion_of_finite fin disj, finsum_eq_sum_of_fintype]
    have each : ∀ b, ((fun s => x b ::ₘ s) '' Fac (∏ p ∈ Q b, p)).ncard = (2 * k - 1)‼ := by
      intro b
      rw [Set.ncard_image_of_injective _ (fun s t h => (Multiset.cons_inj_right _).1 h)]
      exact (Qfac b).2
    rw [Finset.sum_congr rfl fun b _ => each b, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_erase_of_mem haP, hP, smul_eq_mul]
    have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [e1, Nat.doubleFactorial_add_one]

/-- `couples-count` -/
theorem couples_count (k : ℕ) (_hk : 1 ≤ k) (P : Finset ℕ) (hP : P.card = 2 * k)
    (hPr : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    {s : Multiset (W 4) | (∀ x ∈ s, Irreducible x) ∧
      ((s.prod : W 4) : ℕ) = ∏ p ∈ P, p}.ncard = (2 * k - 1)‼ ∧
    (3 : ℕ)‼ = 3 ∧ (9 : ℕ)‼ = 945 ∧
    (3 * 7 * 11 * 19 = 21 * 209 ∧ 21 * 209 = 33 * 133 ∧ 33 * 133 = 57 * 77) ∧
    (fun s : Multiset (W 4) => s.map Subtype.val) ''
      {s : Multiset (W 4) | (∀ x ∈ s, Irreducible x) ∧ ((s.prod : W 4) : ℕ) = 3 * 7 * 11 * 19}
        = {{21, 209}, {33, 133}, {57, 77}} :=
  by
  have main : (Fac (∏ p ∈ P, p)).ncard = (2 * k - 1)‼ := (couples_aux k P hP hPr).2
  refine ⟨main, by decide, by decide, by norm_num, ?_⟩
  have c : (Fac (3 * 7 * 11 * 19)).Finite ∧ (Fac (3 * 7 * 11 * 19)).ncard = 3 := by
    have h := couples_aux 2 {3, 7, 11, 19} (by decide)
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
    have e : (∏ p ∈ ({3, 7, 11, 19} : Finset ℕ), p) = 3 * 7 * 11 * 19 := by decide
    rw [e] at h
    exact h
  have no : ∀ r : ℕ, r % 4 = 3 → (r : ZMod 4) ≠ 1 := by
    intro r hr h
    rw [cast_eq_one_iff_mod] at h
    omega
  have mk : ∀ p q : ℕ, p.Prime → q.Prime → p % 4 = 3 → q % 4 = 3 →
      ∃ x : W 4, (x : ℕ) = p * q ∧ Irreducible x := by
    intro p q hp hq h3 h3'
    refine irr_two hp hq (no p h3) (no q h3') ((cast_eq_one_iff_mod 4 _).2 ?_)
    rw [Nat.mul_mod, h3, h3']
  have mem : ∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → p % 4 = 3 → q % 4 = 3 →
      r % 4 = 3 → s % 4 = 3 → (p * q) * (r * s) = 3 * 7 * 11 * 19 →
      ({p * q, r * s} : Multiset ℕ) ∈
        (fun s : Multiset (W 4) => s.map Subtype.val) '' Fac (3 * 7 * 11 * 19) := by
    intro p q r s hp hq hr hs a b c d e
    obtain ⟨x, hx, hxi⟩ := mk p q hp hq a b
    obtain ⟨y, hy, hyi⟩ := mk r s hr hs c d
    refine ⟨{x, y}, ⟨fun z hz => ?_, ?_⟩, by simp [hx, hy]⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
        Submonoid.coe_mul, hx, hy, e]
  have m1 := mem 3 7 11 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m2 := mem 3 11 7 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m3 := mem 3 19 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at m1 m2 m3
  have card : ((fun s : Multiset (W 4) => s.map Subtype.val) '' Fac (3 * 7 * 11 * 19)).ncard
      = 3 := by
    rw [Set.ncard_image_of_injective _ (Multiset.map_injective Subtype.val_injective), c.2]
  have three : ({{21, 209}, {33, 133}, {57, 77}} : Set (Multiset ℕ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
    · decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      decide
  refine (Set.eq_of_subset_of_ncard_le ?_ (by rw [card, three]) (c.1.image _)).symm
  rintro s (rfl | rfl | rfl)
  · exact m1
  · exact m2
  · exact m3

/-! ### The missing minus -/

theorem root_of_linear (f : ℝ[X]) (hf : f.natDegree = 1) :
    ∃ a b x : ℝ, f = C a + C b * X ∧ b ≠ 0 ∧ a + b * x = 0 ∧ f.eval x = 0 := by
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)
  have hb : f.coeff 1 ≠ 0 := by
    have : f ≠ 0 := by rintro rfl; simp at hf
    rw [← hf]; exact leadingCoeff_ne_zero.2 this
  have h0 : f.coeff 0 + f.coeff 1 * (-f.coeff 0 / f.coeff 1) = 0 := by field_simp; ring
  refine ⟨f.coeff 0, f.coeff 1, -f.coeff 0 / f.coeff 1, by rw [add_comm]; exact h, hb, h0, ?_⟩
  have e : f.eval (-f.coeff 0 / f.coeff 1) =
      (C (f.coeff 1) * X + C (f.coeff 0)).eval (-f.coeff 0 / f.coeff 1) := by rw [← h]
  rw [e]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linarith

theorem degsum {F f g : ℝ[X]} (hF : F ≠ 0) (h : F = f * g) :
    F.natDegree = f.natDegree + g.natDegree := by
  subst h
  exact natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)

def NoNeg (f : ℝ[X]) : Prop := ∀ i, 0 ≤ f.coeff i

def Indec (F : ℝ[X]) : Prop :=
  ∀ f g : ℝ[X], NoNeg f → NoNeg g → F = f * g → f.natDegree = 0 ∨ g.natDegree = 0

theorem indec1 : Indec (1 + X) := by
  intro f g _ _ h
  have hd : (1 + X : ℝ[X]).natDegree = 1 := by compute_degree!
  have h0 : (1 + X : ℝ[X]) ≠ 0 := by intro h; rw [h] at hd; simp at hd
  have := degsum h0 h
  omega

theorem indec2 : Indec (1 + X + X ^ 2) := by
  intro f g _ _ h
  have hd : (1 + X + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  have h0 : (1 + X + X ^ 2 : ℝ[X]) ≠ 0 := by intro h; rw [h] at hd; simp at hd
  have := degsum h0 h
  by_contra hc
  push Not at hc
  have hf : f.natDegree = 1 := by omega
  obtain ⟨_, _, x, _, _, _, hx⟩ := root_of_linear f hf
  have := congrArg (eval x) h
  simp only [eval_add, eval_one, eval_X, eval_pow, eval_mul, hx, zero_mul] at this
  nlinarith [sq_nonneg (x + 1 / 2)]

theorem indec4 : Indec (1 + X ^ 2 + X ^ 4) := by
  intro f g hf hg h
  have hd : (1 + X ^ 2 + X ^ 4 : ℝ[X]).natDegree = 4 := by compute_degree!
  have h0 : (1 + X ^ 2 + X ^ 4 : ℝ[X]) ≠ 0 := by intro h; rw [h] at hd; simp at hd
  have hs := degsum h0 h
  by_contra hc
  push Not at hc
  have noLin : ∀ u v : ℝ[X], (1 + X ^ 2 + X ^ 4 : ℝ[X]) = u * v → u.natDegree = 1 → False := by
    intro u v h hu
    obtain ⟨_, _, x, _, _, _, hx⟩ := root_of_linear u hu
    have := congrArg (eval x) h
    simp only [eval_add, eval_one, eval_X, eval_pow, eval_mul, hx, zero_mul] at this
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hf1 : f.natDegree ≠ 1 := fun h1 => noLin f g h h1
  have hg1 : g.natDegree ≠ 1 := fun h1 => noLin g f (by rw [h, mul_comm]) h1
  have hf2 : f.natDegree = 2 := by omega
  have hg2 : g.natDegree = 2 := by omega
  have expand : ∀ u : ℝ[X], u.natDegree = 2 →
      u = C (u.coeff 0) + C (u.coeff 1) * X + C (u.coeff 2) * X ^ 2 := by
    intro u hu
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow, hu]
    simp [Finset.sum_range_succ]
  set a := f.coeff 0 with ha
  set b := f.coeff 1 with hb
  set c := f.coeff 2 with hc'
  set d := g.coeff 0 with hdd
  set e := g.coeff 1 with he
  set k := g.coeff 2 with hk
  have prod : (1 + X ^ 2 + X ^ 4 : ℝ[X]) =
      C (a * d) + C (a * e + b * d) * X + C (a * k + b * e + c * d) * X ^ 2 +
        C (b * k + c * e) * X ^ 3 + C (c * k) * X ^ 4 := by
    rw [h]
    conv_lhs => rw [expand f hf2, expand g hg2]
    simp only [← ha, ← hb, ← hc', ← hdd, ← he, ← hk, C_add, C_mul]
    ring
  have co := fun n => congrArg (fun p : ℝ[X] => p.coeff n) prod
  have c0 := co 0
  have c1 := co 1
  have c2 := co 2
  have c4 := co 4
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one, coeff_X] at c0 c1 c2 c4
  norm_num at c0 c1 c2 c4
  have a0 : 0 ≤ a := hf 0
  have b0 : 0 ≤ b := hf 1
  have c00 : 0 ≤ c := hf 2
  have d0 : 0 ≤ d := hg 0
  have e0 : 0 ≤ e := hg 1
  have k0 : 0 ≤ k := hg 2
  have ae : a * e = 0 := by nlinarith [mul_nonneg a0 e0, mul_nonneg b0 d0]
  have ane : a ≠ 0 := by intro h; rw [h] at c0; simp at c0
  have e00 : e = 0 := by
    rcases mul_eq_zero.1 ae with h | h
    · exact absurd h ane
    · exact h
  rw [e00, mul_zero, add_zero] at c2
  have : (a * k) * (c * d) = 1 := by
    have : (a * k) * (c * d) = (a * d) * (c * k) := by ring
    rw [this, ← c0, ← c4, mul_one]
  nlinarith [sq_nonneg (a * k - c * d)]

theorem indec3 : Indec (1 + X ^ 3) := by
  intro f g hf hg h
  have hd : (1 + X ^ 3 : ℝ[X]).natDegree = 3 := by compute_degree!
  have h0 : (1 + X ^ 3 : ℝ[X]) ≠ 0 := by intro h; rw [h] at hd; simp at hd
  have hs := degsum h0 h
  by_contra hc
  push Not at hc
  have noLin : ∀ u v : ℝ[X], NoNeg u → NoNeg v → (1 + X ^ 3 : ℝ[X]) = u * v →
      u.natDegree = 1 → v.natDegree = 2 → False := by
    intro u v hu hv h h1 h2
    obtain ⟨a, b, x, hu', hbne, hx0, hx⟩ := root_of_linear u h1
    have a0 : 0 ≤ a := by have := hu 0; rw [hu'] at this; simpa using this
    have b0 : 0 ≤ b := by have := hu 1; rw [hu'] at this; simpa [coeff_C] using this
    have bpos : 0 < b := lt_of_le_of_ne b0 (Ne.symm hbne)
    have ev := congrArg (eval x) h
    simp only [eval_add, eval_one, eval_X, eval_pow, eval_mul, hx, zero_mul] at ev
    have x1 : x = -1 := by
      have : (x + 1) * ((x - 1 / 2) ^ 2 + 3 / 4) = 0 := by linear_combination ev
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith [sq_nonneg (x - 1 / 2)]
    have ab : a = b := by rw [x1] at hx0; linarith
    have hv' : v = C (v.coeff 0) + C (v.coeff 1) * X + C (v.coeff 2) * X ^ 2 := by
      conv_lhs => rw [v.as_sum_range_C_mul_X_pow, h2]
      simp [Finset.sum_range_succ]
    set d := v.coeff 0 with hdd
    set e := v.coeff 1 with he
    set k := v.coeff 2 with hk
    have prod : (1 + X ^ 3 : ℝ[X]) =
        C (a * d) + C (a * e + a * d) * X + C (a * k + a * e) * X ^ 2 + C (a * k) * X ^ 3 := by
      rw [h, hu', ← ab]
      conv_lhs => rw [hv']
      simp only [C_add, C_mul]
      ring
    have c0 := congrArg (fun p : ℝ[X] => p.coeff 0) prod
    have c1 := congrArg (fun p : ℝ[X] => p.coeff 1) prod
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one, coeff_X] at c0 c1
    norm_num at c0 c1
    have e0 : 0 ≤ e := hv 1
    have d0 : 0 ≤ d := hv 0
    nlinarith [mul_nonneg a0 e0]
  rcases (by omega : (f.natDegree = 1 ∧ g.natDegree = 2) ∨ (g.natDegree = 1 ∧ f.natDegree = 2))
    with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact noLin f g hf hg h h1 h2
  · exact noLin g f hg hf (by rw [h, mul_comm]) h1 h2

/-- `missing-minus` -/
theorem missing_minus :
    (∀ F ∈ ([1 + X, 1 + X ^ 3, 1 + X + X ^ 2, 1 + X ^ 2 + X ^ 4] : List ℝ[X]),
      ∀ f g : ℝ[X], (∀ i, 0 ≤ f.coeff i) → (∀ i, 0 ≤ g.coeff i) → F = f * g →
        f.natDegree = 0 ∨ g.natDegree = 0) ∧
    ((1 + X) * (1 + X ^ 2 + X ^ 4) = (1 + X + X ^ 2) * (1 + X ^ 3 : ℝ[X])) ∧
    ((1 + X) * (1 + X ^ 2 + X ^ 4) = (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : ℝ[X])) ∧
    (1 + X ^ 3 = (1 + X) * (1 - X + X ^ 2 : ℝ[X])) ∧
    (1 + X ^ 2 + X ^ 4 = (1 + X + X ^ 2) * (1 - X + X ^ 2 : ℝ[X])) ∧
    (Irreducible (1 + X : ℝ[X]) ∧ Irreducible (1 + X + X ^ 2 : ℝ[X]) ∧
      Irreducible (1 - X + X ^ 2 : ℝ[X])) ∧
    (∀ x : ℝ, 1 + x + x ^ 2 ≠ 0 ∧ 1 - x + x ^ 2 ≠ 0) ∧
    (∀ f : ℝ[X], f ∣ 1 + X ^ 3 → Associated f 1 ∨ Associated f (1 + X) ∨
      Associated f (1 - X + X ^ 2) ∨ Associated f ((1 + X) * (1 - X + X ^ 2))) ∧
    (∀ f : ℝ[X], f ∣ 1 + X ^ 2 + X ^ 4 → Associated f 1 ∨ Associated f (1 + X + X ^ 2) ∨
      Associated f (1 - X + X ^ 2) ∨ Associated f ((1 + X + X ^ 2) * (1 - X + X ^ 2))) ∧
    (1 - X + X ^ 2 : ℝ[X]).coeff 1 < 0 := by
  have z1 : ∀ x : ℝ, 1 + x + x ^ 2 ≠ 0 := fun x => by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    exact this.ne'
  have z2 : ∀ x : ℝ, 1 - x + x ^ 2 ≠ 0 := fun x => by
    have : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
    exact this.ne'
  have i1 : Irreducible (1 + X : ℝ[X]) := by
    have : (1 + X : ℝ[X]) = X - C (-1) := by rw [map_neg, map_one]; ring
    rw [this]; exact irreducible_X_sub_C _
  have quad : ∀ q : ℝ[X], q.Monic → q.natDegree = 2 → (∀ x, q.eval x ≠ 0) → Irreducible q := by
    intro q hm hd h
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    exact Multiset.eq_zero_of_forall_notMem fun x hx => h x (mem_roots'.1 hx).2
  have d2 : (1 + X + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  have d3 : (1 - X + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  have i2 : Irreducible (1 + X + X ^ 2 : ℝ[X]) :=
    quad _ (by monicity!) d2 (fun x => by simpa using z1 x)
  have i3 : Irreducible (1 - X + X ^ 2 : ℝ[X]) :=
    quad _ (by monicity!) d3 (fun x => by simpa using z2 x)
  have dv : ∀ p q : ℝ[X], Irreducible p → Irreducible q → ∀ f : ℝ[X], f ∣ p * q →
      Associated f 1 ∨ Associated f p ∨ Associated f q ∨ Associated f (p * q) := by
    intro p q hp hq f hf
    obtain ⟨d1, d2, h1, h2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hf
    have one : ∀ d p : ℝ[X], Irreducible p → d ∣ p → Associated d 1 ∨ Associated d p := by
      intro d p hp h
      rcases hp.dvd_iff.1 h with h | h
      · exact Or.inl (associated_one_iff_isUnit.2 h)
      · exact Or.inr h.symm
    rcases one d1 p hp h1 with a | a <;> rcases one d2 q hq h2 with b | b
    · left; simpa using a.mul_mul b
    · right; right; left; simpa using a.mul_mul b
    · right; left; simpa using a.mul_mul b
    · right; right; right; exact a.mul_mul b
  have e3 : (1 + X ^ 3 : ℝ[X]) = (1 + X) * (1 - X + X ^ 2) := by ring
  have e4 : (1 + X ^ 2 + X ^ 4 : ℝ[X]) = (1 + X + X ^ 2) * (1 - X + X ^ 2) := by ring
  refine ⟨fun F hF => ?_, by ring, by ring, e3, e4, ⟨i1, i2, i3⟩, fun x => ⟨z1 x, z2 x⟩,
    fun f hf => dv _ _ i1 i3 f (e3 ▸ hf), fun f hf => dv _ _ i2 i3 f (e4 ▸ hf), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl
    exacts [indec1, indec3, indec2, indec4]
  · simp [coeff_one, coeff_X_pow]

/-! ### Splitting a row -/

/-- `(a, b) ↦ a + b` is a bijection from `A × B` onto `{0, …, n - 1}`. -/
def Row (n : ℕ) (A B : Set ℕ) : Prop :=
  Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio n)

theorem row_mk {n : ℕ} {A B : Set ℕ} (lt : ∀ a ∈ A, ∀ b ∈ B, a + b < n)
    (inj : ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a + b = a' + b' → a = a' ∧ b = b')
    (surj : ∀ t < n, ∃ a ∈ A, ∃ b ∈ B, a + b = t) : Row n A B := by
  refine ⟨fun x hx => lt _ hx.1 _ hx.2, fun x hx y hy h => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := inj _ hx.1 _ hx.2 _ hy.1 _ hy.2 h
    exact Prod.ext h1 h2
  · obtain ⟨a, ha, b, hb, h⟩ := surj t ht
    exact ⟨(a, b), ⟨ha, hb⟩, h⟩

theorem Row.lt {n A B} (h : Row n A B) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) : a + b < n :=
  h.mapsTo (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)

theorem Row.uniq {n A B} (h : Row n A B) {a b a' b' : ℕ} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (e : a + b = a' + b') : a = a' ∧ b = b' := by
  have := h.injOn (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩) (show (a', b') ∈ A ×ˢ B from ⟨ha', hb'⟩) e
  exact Prod.mk.inj this

theorem Row.surj {n A B} (h : Row n A B) {t : ℕ} (ht : t < n) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = t := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ := h.surjOn (show t ∈ Set.Iio n from ht)
  exact ⟨a, ha, b, hb, e⟩

theorem Row.zero {n A B} (h : Row n A B) (hn : 0 < n) : 0 ∈ A ∧ 0 ∈ B := by
  obtain ⟨a, ha, b, hb, e⟩ := h.surj hn
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  exact ⟨ha, hb⟩

theorem Row.symm {n A B} (h : Row n A B) : Row n B A :=
  row_mk (fun b hb a ha => by rw [add_comm]; exact h.lt ha hb)
    (fun b hb a ha b' hb' a' ha' e => (h.uniq ha hb ha' hb' (by omega)).symm)
    (fun t ht => by
      obtain ⟨a, ha, b, hb, e⟩ := h.surj ht
      exact ⟨b, hb, a, ha, by omega⟩)

def blocks (d : ℕ) (D : Set ℕ) : Set ℕ := {x | ∃ y ∈ D, ∃ j < d, x = d * y + j}

def scale (d : ℕ) (C : Set ℕ) : Set ℕ := {x | ∃ y ∈ C, x = d * y}

theorem block_eq {d y y' j j' : ℕ} (hj : j < d) (hj' : j' < d) (e : d * y + j = d * y' + j') :
    y = y' ∧ j = j' := by
  have hd : 0 < d := by omega
  have h1 := congrArg (· / d) e
  have h2 := congrArg (· % d) e
  simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', add_zero] at h1
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  exact ⟨h1, h2⟩

theorem row_step {d n : ℕ} {C D : Set ℕ} (hd : 0 < d) (h : Row n C D) :
    Row (d * n) (blocks d D) (scale d C) := by
  refine row_mk ?_ ?_ ?_
  · rintro _ ⟨x, hx, j, hj, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h.lt hy hx
    have : d * (y + x + 1) ≤ d * n := Nat.mul_le_mul_left d this
    rw [mul_add, mul_add, mul_one] at this
    omega
  · rintro _ ⟨x, hx, j, hj, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨x', hx', j', hj', rfl⟩ _ ⟨y', hy', rfl⟩ e
    have e' : d * (x + y) + j = d * (x' + y') + j' := by rw [mul_add, mul_add]; omega
    obtain ⟨h1, rfl⟩ := block_eq hj hj' e'
    obtain ⟨rfl, rfl⟩ := h.uniq hy hx hy' hx' (by omega)
    exact ⟨rfl, rfl⟩
  · intro t ht
    have : t / d < n := Nat.div_lt_of_lt_mul ht
    obtain ⟨y, hy, x, hx, e⟩ := h.surj this
    refine ⟨d * x + t % d, ⟨x, hx, t % d, Nat.mod_lt _ hd, rfl⟩, d * y, ⟨y, hy, rfl⟩, ?_⟩
    have h1 := Nat.div_add_mod t d
    rw [← e, mul_add] at h1
    omega

/-- The pair of sets that belongs to a sequence of factors. -/
def F : List ℕ → Set ℕ × Set ℕ
  | [] => ({0}, {0})
  | d :: l => (blocks d (F l).2, scale d (F l).1)

def Good (l : List ℕ) : Prop := ∀ d ∈ l, 2 ≤ d

theorem F_row : ∀ l, Good l → Row l.prod (F l).1 (F l).2
  | [], _ => by
    refine row_mk ?_ ?_ ?_
    · intro a ha b hb
      simp only [F, Set.mem_singleton_iff] at ha hb
      subst ha hb; simp
    · intro a ha b hb a' ha' b' hb' _
      simp only [F, Set.mem_singleton_iff] at ha hb ha' hb'
      subst ha hb ha' hb'; exact ⟨rfl, rfl⟩
    · intro t ht
      simp only [List.prod_nil] at ht
      exact ⟨0, rfl, 0, rfl, by omega⟩
  | d :: l, h => by
    have hd := h d List.mem_cons_self
    rw [List.prod_cons]
    exact row_step (by omega) (F_row l fun e he => h e (List.mem_cons_of_mem _ he))

theorem F_prod_pos {l : List ℕ} (h : Good l) : 0 < l.prod :=
  Nat.pos_of_ne_zero fun h0 => by
    have := h 0 (List.prod_eq_zero_iff.1 h0)
    omega

theorem F_zero (l : List ℕ) (h : Good l) : 0 ∈ (F l).1 ∧ 0 ∈ (F l).2 :=
  (F_row l h).zero (F_prod_pos h)

theorem F_one {d : ℕ} {l : List ℕ} (h : Good (d :: l)) : 1 ∈ (F (d :: l)).1 := by
  have hd := h d List.mem_cons_self
  have := (F_zero l fun e he => h e (List.mem_cons_of_mem _ he)).2
  exact ⟨0, this, 1, by omega, by simp⟩

/-- `B` of a sequence `d :: l` is `{0}` for `l = []`, and otherwise its least non-zero number
is `d`. -/
theorem F_min {d e : ℕ} {l m : List ℕ} (hl : Good (d :: l)) (hm : Good (e :: m))
    (hne : l ≠ []) (h : (F (d :: l)).2 = (F (e :: m)).2) : m ≠ [] ∧ e ≤ d := by
  have gl : Good l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
  have gm : Good m := fun x hx => hm x (List.mem_cons_of_mem _ hx)
  have hd := hl d List.mem_cons_self
  have h1 : 1 ∈ (F l).1 := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a l => exact F_one gl
  have : d ∈ scale e (F m).1 := by
    have : d ∈ (F (d :: l)).2 := ⟨1, h1, by simp⟩
    rw [h] at this
    exact this
  obtain ⟨y, hy, hdy⟩ := this
  have y0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hdy; omega
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact y0 (by simpa [F] using hy)
  · rw [hdy]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero y0)

theorem F_inj : ∀ l m, Good l → Good m → l.prod = m.prod → F l = F m → l = m
  | [], [], _, _, _, _ => rfl
  | [], e :: m, _, hm, hp, _ => by
    have he := hm e List.mem_cons_self
    have := F_prod_pos (fun x hx => hm x (List.mem_cons_of_mem _ hx) : Good m)
    rw [List.prod_nil, List.prod_cons] at hp
    have := Nat.eq_one_of_mul_eq_one_right hp.symm
    omega
  | d :: l, [], hl, _, hp, _ => by
    have he := hl d List.mem_cons_self
    rw [List.prod_nil, List.prod_cons] at hp
    have := Nat.eq_one_of_mul_eq_one_right hp
    omega
  | d :: l, e :: m, hl, hm, hp, h => by
    have gl : Good l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have gm : Good m := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    have hd := hl d List.mem_cons_self
    have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    have de : d = e ∧ (l = [] ↔ m = []) := by
      by_cases hl0 : l = []
      · by_cases hm0 : m = []
        · subst hl0 hm0
          simp at hp
          exact ⟨hp, Iff.rfl⟩
        · exact absurd hl0 (F_min hm hl hm0 h2.symm).1
      · obtain ⟨hm0, h3⟩ := F_min hl hm hl0 h2
        have h4 := (F_min hm hl hm0 h2.symm).2
        exact ⟨le_antisymm h4 h3, by simp [hl0, hm0]⟩
    obtain ⟨rfl, _⟩ := de
    have hpl : l.prod = m.prod := by
      rw [List.prod_cons, List.prod_cons] at hp
      exact Nat.eq_of_mul_eq_mul_left (by omega) hp
    have sc : ∀ C : Set ℕ, {y | d * y ∈ scale d C} = C := by
      intro C
      ext y
      constructor
      · rintro ⟨z, hz, e⟩
        rwa [Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) e]
      · exact fun hy => ⟨y, hy, rfl⟩
    have bl : ∀ D : Set ℕ, {y | d * y ∈ blocks d D} = D := by
      intro D
      ext y
      constructor
      · rintro ⟨z, hz, j, hj, e⟩
        have := (block_eq (d := d) (y := y) (y' := z) (j := 0) (j' := j) (by omega) hj
          (by simpa using e)).1
        rwa [this]
      · exact fun hy => ⟨y, hy, 0, by omega, by simp⟩
    have c : (F l).1 = (F m).1 := by
      rw [← sc (F l).1, ← sc (F m).1]
      exact congrArg (fun S : Set ℕ => {y | d * y ∈ S}) h2
    have dd : (F l).2 = (F m).2 := by
      rw [← bl (F l).2, ← bl (F m).2]
      exact congrArg (fun S : Set ℕ => {y | d * y ∈ S}) h1
    rw [F_inj l m gl gm hpl (Prod.ext c dd)]

/-- The first factor of a splitting with `1 ∈ A`. -/
theorem row_peel {n : ℕ} {A B : Set ℕ} (hn : 2 ≤ n) (h : Row n A B) (h1 : 1 ∈ A) :
    ∃ d n' : ℕ, ∃ C D : Set ℕ, 2 ≤ d ∧ n = d * n' ∧ Row n' C D ∧ (2 ≤ n' → 1 ∈ C) ∧
      A = blocks d D ∧ B = scale d C := by
  classical
  obtain ⟨hA0, hB0⟩ := h.zero (by omega)
  by_cases hB : ∃ b ∈ B, b ≠ 0
  swap
  · push Not at hB
    have hBs : B = {0} := Set.eq_singleton_iff_unique_mem.2 ⟨hB0, hB⟩
    have hAn : A = Set.Iio n := by
      ext x
      constructor
      · intro hx
        simpa using h.lt hx hB0
      · intro hx
        obtain ⟨a, ha, b, hb, e⟩ := h.surj hx
        rw [hB b hb, add_zero] at e
        exact e ▸ ha
    refine ⟨n, 1, {0}, {0}, hn, (mul_one n).symm, ?_, fun h => by omega, ?_, ?_⟩
    · exact F_row [] (by intro d hd; simp at hd)
    · rw [hAn]
      ext x
      simp [blocks]
    · rw [hBs]
      ext x
      simp [scale]
  obtain ⟨d, ⟨hdB, hd0⟩, hmin⟩ : ∃ d, (d ∈ B ∧ d ≠ 0) ∧ ∀ b < d, b ∈ B → b = 0 := by
    refine ⟨Nat.find hB, Nat.find_spec hB, fun b hb hbB => ?_⟩
    by_contra hc
    exact Nat.find_min hB hb ⟨hbB, hc⟩
  have hd1 : d ≠ 1 := by
    rintro rfl
    have := h.uniq h1 hB0 hA0 hdB rfl
    omega
  have hd2 : 2 ≤ d := by omega
  have hdn : d < n := by simpa using h.lt hA0 hdB
  have low : ∀ t < d, t ∈ A := by
    intro t ht
    obtain ⟨a, ha, b, hb, e⟩ := h.surj (show t < n by omega)
    have : b = 0 := hmin b (by omega) hb
    have : a = t := by omega
    exact this ▸ ha
  -- the invariant for block `k`
  have inv : ∀ k, k * d < n → k * d + d ≤ n ∧ (∀ j < d, (k * d + j ∈ A ↔ k * d ∈ A)) ∧
      (∀ j, 0 < j → j < d → k * d + j ∉ B) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [zero_mul, zero_add]
        refine ⟨hdn.le, fun j hj => iff_of_true (low j hj) hA0, fun j hj0 hj hjB => ?_⟩
        have := hmin j hj hjB
        omega
      set m := k * d with hm
      have hdm : d ≤ m := Nat.le_mul_of_pos_left d hk0
      have blk : ∀ i, i < k → i * d < n := fun i hi =>
        lt_of_le_of_lt (Nat.mul_le_mul_right d hi.le) hk
      -- decomposition of a number below `m`
      have dec : ∀ x < m, ∃ i j, i < k ∧ j < d ∧ x = i * d + j := by
        intro x hx
        refine ⟨x / d, x % d, (Nat.div_lt_iff_lt_mul (by omega)).2 (hm ▸ hx),
          Nat.mod_lt _ (by omega), ?_⟩
        rw [mul_comm]
        exact (Nat.div_add_mod x d).symm
      have mulB : ∀ b ∈ B, b < m → ∃ i < k, b = i * d := by
        intro b hb hbm
        obtain ⟨i, j, hi, hj, rfl⟩ := dec b hbm
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact ⟨i, hi, by simp⟩
        · exact absurd hb ((ih i hi (blk i hi)).2.2 j hj0 hj)
      have start : ∀ x ∈ A, x < m → ∃ i j, i < k ∧ j < d ∧ x = i * d + j ∧ i * d ∈ A := by
        intro x hx hxm
        obtain ⟨i, j, hi, hj, rfl⟩ := dec x hxm
        exact ⟨i, j, hi, hj, rfl, ((ih i hi (blk i hi)).2.1 j hj).1 hx⟩
      have full : ∀ i < k, i * d ∈ A → ∀ j < d, i * d + j ∈ A := fun i hi hiA j hj =>
        ((ih i hi (blk i hi)).2.1 j hj).2 hiA
      obtain ⟨a, ha, b, hb, hab⟩ := h.surj (show m < n from hk)
      by_cases case1 : a < m ∧ b < m
      · obtain ⟨ham, hbm⟩ := case1
        obtain ⟨i, hi, hbi⟩ := mulB b hb hbm
        have hb0 : b ≠ 0 := by omega
        have haid : a = (k - i) * d := by rw [Nat.sub_mul]; omega
        have hki : k - i < k := by
          have : i ≠ 0 := by rintro rfl; rw [zero_mul] at hbi; exact hb0 hbi
          omega
        have haj : ∀ j < d, a + j ∈ A := by
          intro j hj
          have : (k - i) * d ∈ A := haid ▸ ha
          have := full _ hki this j hj
          rwa [← haid] at this
        have notA : ∀ j < d, m + j ∉ A := by
          intro j hj hc
          have := h.uniq hc hB0 (haj j hj) hb (by omega)
          omega
        have notB : ∀ j < d, m + j ∉ B := by
          intro j hj hc
          have := h.uniq hA0 hc (haj j hj) hb (by omega)
          omega
        refine ⟨?_, fun j hj => ?_, fun j _ hj => notB j hj⟩
        · have := h.lt (haj (d - 1) (by omega)) hb
          omega
        · refine iff_of_false (notA j hj) ?_
          have := notA 0 (by omega)
          simpa using this
      by_cases case2 : a = 0
      · have hbm : b = m := by omega
        have hmB : m ∈ B := hbm ▸ hb
        have jm : ∀ j < d, j + m < n := fun j hj => h.lt (low j hj) hmB
        have notA : ∀ j < d, m + j ∉ A := by
          intro j hj hc
          have := h.uniq hc hB0 (low j hj) hmB (by omega)
          omega
        have notB : ∀ j, 0 < j → j < d → m + j ∉ B := by
          intro j hj0 hj hc
          have := h.uniq hA0 hc (low j hj) hmB (by omega)
          omega
        refine ⟨?_, fun j hj => ?_, notB⟩
        · have := jm (d - 1) (by omega)
          omega
        · refine iff_of_false (notA j hj) ?_
          have := notA 0 (by omega)
          simpa using this
      have ham : a = m := by
        by_contra hc
        exact case1 ⟨by omega, by omega⟩
      have hmA : m ∈ A := ham ▸ ha
      have hlt : m + d < n := h.lt hmA hdB
      have notB : ∀ j, 0 < j → j < d → m + j ∉ B := by
        intro j hj0 hj hc
        have := h.uniq hmA hdB (low (d - j) (by omega)) hc (by omega)
        omega
      -- no number of the block is a sum of two earlier numbers
      have noEarlier : ∀ j < d, ∀ a ∈ A, ∀ b ∈ B, a < m → b < m → a + b = m + j → False := by
        intro j hj a ha b hb ham hbm e
        obtain ⟨i, hi, hbi⟩ := mulB b hb hbm
        obtain ⟨i', j', hi', hj', e', hiA⟩ := start a ha ham
        have : (i' + i) * d + j' = k * d + j := by rw [add_mul]; omega
        have hjj : j' = j ∧ i' + i = k := by
          rw [mul_comm (i' + i), mul_comm k] at this
          obtain ⟨p, q⟩ := block_eq hj' hj this
          exact ⟨q, p⟩
        have hsum : i' * d + b = m := by rw [hbi, ← add_mul, hjj.2]
        have := h.uniq hiA hb hmA hB0 (by omega)
        omega
      have inA : ∀ j < d, m + j ∈ A := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simpa using hmA
        obtain ⟨x, hx, y, hy, e⟩ := h.surj (show m + j < n by omega)
        have hym : y < m := by
          by_contra hc
          rcases eq_or_lt_of_le (not_lt.1 hc) with hym | hym
          · have := h.uniq hmA hB0 hA0 (show m ∈ B from hym ▸ hy) (by omega)
            omega
          · have hyj : y = m + (y - m) := by omega
            exact notB (y - m) (by omega) (by omega) (hyj ▸ hy)
        have hxm : m ≤ x := by
          by_contra hc
          exact noEarlier j hj x hx y hy (by omega) hym e
        obtain ⟨i, hi, hyi⟩ := mulB y hy hym
        have : i = 0 := by
          by_contra hc
          have : d ≤ y := hyi ▸ Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hc)
          omega
        rw [this, zero_mul] at hyi
        have : x = m + j := by omega
        exact this ▸ hx
      exact ⟨by omega, fun j hj => iff_of_true (inA j hj) hmA, notB⟩
  have dvd : n % d = 0 := by
    by_contra hc
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.mod_lt n (show 0 < d by omega)
    have h3 : n / d * d < n := by rw [mul_comm]; omega
    have := (inv _ h3).1
    rw [mul_comm] at this
    omega
  have hn' : n = d * (n / d) := by
    have := Nat.div_add_mod n d
    omega
  set n' := n / d with hn'd
  have ltn : ∀ q, q < n' → q * d < n := fun q hq => by
    rw [hn', mul_comm d]
    exact Nat.mul_lt_mul_of_pos_right hq (by omega)
  have blockOf : ∀ x < n, x / d * d < n := fun x hx =>
    lt_of_le_of_lt (Nat.div_mul_le_self x d) hx
  have Bm : ∀ b ∈ B, b = d * (b / d) := by
    intro b hb
    have hbn : b < n := by simpa using h.lt hA0 hb
    have h1 := Nat.div_add_mod b d
    have h2 := Nat.mod_lt b (show 0 < d by omega)
    rcases Nat.eq_zero_or_pos (b % d) with h3 | h3
    · omega
    · have := (inv _ (blockOf b hbn)).2.2 _ h3 h2
      rw [mul_comm, h1] at this
      exact absurd hb this
  have Am : ∀ x < n, (x ∈ A ↔ d * (x / d) ∈ A) := by
    intro x hx
    have := (inv _ (blockOf x hx)).2.1 (x % d) (Nat.mod_lt _ (by omega))
    rwa [mul_comm, Nat.div_add_mod] at this
  have dn : ∀ q, q < n' → d * q < n := fun q hq => by rw [mul_comm]; exact ltn q hq
  have cancel : ∀ x, d * x < n → x < n' := fun x hx => by
    rw [hn'] at hx; exact Nat.lt_of_mul_lt_mul_left hx
  refine ⟨d, n', {y | d * y ∈ B}, {x | d * x ∈ A}, hd2, hn', ?_, ?_, ?_, ?_⟩
  · refine row_mk ?_ ?_ ?_
    · intro y hy x hx
      refine cancel _ ?_
      rw [mul_add, add_comm]
      exact h.lt hx hy
    · intro y hy x hx y' hy' x' hx' e
      have := h.uniq hx hy hx' hy' (by rw [← mul_add, ← mul_add, add_comm x, e, add_comm])
      exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) this.2,
        Nat.eq_of_mul_eq_mul_left (by omega) this.1⟩
    · intro q hq
      obtain ⟨a, ha, b, hb, e⟩ := h.surj (dn q hq)
      have hb' := Bm b hb
      have hle : b / d ≤ q := by
        refine Nat.le_of_mul_le_mul_left (c := d) ?_ (by omega)
        omega
      have ha' : d * (q - b / d) = a := by rw [Nat.mul_sub]; omega
      exact ⟨b / d, show d * (b / d) ∈ B from hb' ▸ hb, q - b / d,
        show d * (q - b / d) ∈ A from ha'.symm ▸ ha, by omega⟩
  · intro _
    show d * 1 ∈ B
    rwa [mul_one]
  · ext x
    constructor
    · intro hx
      have hxn : x < n := by simpa using h.lt hx hB0
      exact ⟨x / d, (Am x hxn).1 hx, x % d, Nat.mod_lt _ (by omega), (Nat.div_add_mod x d).symm⟩
    · rintro ⟨y, hy, j, hj, rfl⟩
      have hyn : d * y < n := by simpa using h.lt hy hB0
      have hyn' := cancel y hyn
      have := (inv y (ltn y hyn')).2.1 j hj
      rw [mul_comm] at this
      exact this.2 hy
  · ext x
    constructor
    · intro hx
      have := Bm x hx
      exact ⟨x / d, show d * (x / d) ∈ B from this ▸ hx, this⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy

theorem F_surj : ∀ n : ℕ, 2 ≤ n → ∀ A B : Set ℕ, Row n A B → 1 ∈ A →
    ∃ l : List ℕ, l ≠ [] ∧ Good l ∧ l.prod = n ∧ F l = (A, B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn A B h h1
    obtain ⟨d, n', C, D, hd, hnd, hCD, hC1, rfl, rfl⟩ := row_peel hn h h1
    have hn'0 : n' ≠ 0 := by rintro rfl; rw [mul_zero] at hnd; omega
    have main : ∃ l : List ℕ, Good l ∧ l.prod = n' ∧ F l = (C, D) := by
      rcases (by omega : n' = 1 ∨ 2 ≤ n') with rfl | h2
      · refine ⟨[], fun d hd => by simp at hd, rfl, ?_⟩
        have one : ∀ {X Y : Set ℕ}, Row 1 X Y → X = {0} := by
          intro X Y r
          obtain ⟨x0, y0⟩ := r.zero one_pos
          refine Set.eq_singleton_iff_unique_mem.2 ⟨x0, fun x hx => ?_⟩
          have := r.lt hx y0
          omega
        rw [one hCD, one hCD.symm]
        rfl
      · have : n' < n := by
          rw [hnd]; exact lt_mul_of_one_lt_left (by omega) (by omega)
        obtain ⟨l, _, gl, pl, fl⟩ := ih n' this h2 C D hCD (hC1 h2)
        exact ⟨l, gl, pl, fl⟩
    obtain ⟨l, gl, pl, fl⟩ := main
    refine ⟨d :: l, List.cons_ne_nil _ _, ?_, by rw [List.prod_cons, pl, ← hnd], by simp [F, fl]⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hd
    · exact gl e he

theorem row_equiv (n : ℕ) (hn : 2 ≤ n) :
    Nonempty ({l : List ℕ // l ≠ [] ∧ (∀ d ∈ l, 2 ≤ d) ∧ l.prod = n} ≃
      {p : Sym2 (Set ℕ) // ∃ A B : Set ℕ, p = s(A, B) ∧
        Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio n)}) := by
  let f : {l : List ℕ // l ≠ [] ∧ (∀ d ∈ l, 2 ≤ d) ∧ l.prod = n} →
      {p : Sym2 (Set ℕ) // ∃ A B : Set ℕ, p = s(A, B) ∧ Row n A B} := fun l =>
    ⟨s((F l.1).1, (F l.1).2), _, _, rfl, by have r := F_row l.1 l.2.2.1; rwa [l.2.2.2] at r⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro ⟨l, hl0, hl, hlp⟩ ⟨m, hm0, hm, hmp⟩ h
    have h' : s((F l).1, (F l).2) = s((F m).1, (F m).2) := congrArg Subtype.val h
    have one : ∀ l : List ℕ, l ≠ [] → Good l → 1 ∈ (F l).1 := by
      intro l h0 g
      cases l with
      | nil => exact absurd rfl h0
      | cons d l => exact F_one g
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (F_inj l m hl hm (hlp.trans hmp.symm) (Prod.ext h1 h2))
    · exfalso
      have r := F_row l hl
      rw [hlp] at r
      have a := one l hl0 hl
      have b : 1 ∈ (F l).2 := by rw [h2]; exact one m hm0 hm
      obtain ⟨x0, y0⟩ := r.zero (by omega)
      have := r.uniq a y0 x0 b rfl
      omega
  · rintro ⟨p, A, B, rfl, h'⟩
    have h : Row n A B := h'
    have h1 : 1 ∈ A ∨ 1 ∈ B := by
      obtain ⟨a, ha, b, hb, e⟩ := h.surj (show 1 < n by omega)
      rcases (by omega : a = 1 ∨ b = 1) with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr hb
    rcases h1 with h1 | h1
    · obtain ⟨l, l0, gl, pl, fl⟩ := F_surj n hn A B h h1
      exact ⟨⟨l, l0, gl, pl⟩, Subtype.ext (by simp only [f, fl])⟩
    · obtain ⟨l, l0, gl, pl, fl⟩ := F_surj n hn B A h.symm h1
      exact ⟨⟨l, l0, gl, pl⟩, Subtype.ext (by simp only [f, fl]; exact Sym2.eq_swap)⟩

/-- The sequences of factors at least `2` with product `n`. -/
def Seqs (n : ℕ) : Set (List ℕ) := {l | (∀ d ∈ l, 2 ≤ d) ∧ l.prod = n}

theorem seqs_one : Seqs 1 = {[]} := by
  ext l
  constructor
  · rintro ⟨h2, hp⟩
    cases l with
    | nil => rfl
    | cons d l =>
      have := h2 d List.mem_cons_self
      rw [List.prod_cons] at hp
      have := Nat.eq_one_of_mul_eq_one_right hp
      omega
  · rintro rfl
    exact ⟨by simp, rfl⟩

theorem seqs_step {n : ℕ} (hn : 2 ≤ n) (l : List ℕ) :
    l ∈ Seqs n ↔ ∃ d ∈ n.divisors, 2 ≤ d ∧ ∃ t ∈ Seqs (n / d), l = d :: t := by
  constructor
  · rintro ⟨h2, hp⟩
    cases l with
    | nil => rw [List.prod_nil] at hp; omega
    | cons d t =>
      have hd := h2 d List.mem_cons_self
      rw [List.prod_cons] at hp
      refine ⟨d, Nat.mem_divisors.2 ⟨⟨_, hp.symm⟩, by omega⟩, hd, t,
        ⟨fun e he => h2 e (List.mem_cons_of_mem _ he), ?_⟩, rfl⟩
      rw [← hp, Nat.mul_div_cancel_left _ (by omega)]
  · rintro ⟨d, hd, h2, t, ⟨g, p⟩, rfl⟩
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact h2
      · exact g e he
    · rw [List.prod_cons, p, Nat.mul_div_cancel' (Nat.mem_divisors.1 hd).1]

theorem seqs2 : Seqs 2 = {[2]} := by
  ext l
  rw [seqs_step le_rfl, show Nat.divisors 2 = {1, 2} by decide]
  simp [seqs_one]

theorem seqs3 : Seqs 3 = {[3]} := by
  ext l
  rw [seqs_step (by norm_num), show Nat.divisors 3 = {1, 3} by decide]
  simp [seqs_one]

theorem seqs4 : Seqs 4 = {[4], [2, 2]} := by
  ext l
  rw [seqs_step (by norm_num), show Nat.divisors 4 = {1, 2, 4} by decide]
  simp [seqs_one, seqs2, or_comm]

theorem seqs6 : Seqs 6 = {[6], [2, 3], [3, 2]} := by
  ext l
  rw [seqs_step (by norm_num), show Nat.divisors 6 = {1, 2, 3, 6} by decide]
  simp [seqs_one, seqs2, seqs3]
  tauto

theorem seqs12 : Seqs 12 = {[12], [2, 6], [6, 2], [3, 4], [4, 3], [2, 2, 3], [2, 3, 2],
    [3, 2, 2]} := by
  ext l
  rw [seqs_step (by norm_num), show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide]
  simp [seqs_one, seqs2, seqs3, seqs4, seqs6]
  constructor
  · rintro (((h | h | h) | (h | h) | h | h | h)) <;> simp [h]
  · rintro (h | h | h | h | h | h | h | h) <;> simp [h]

/-- The step of "try why": the first factor is the least non-zero number of `B`. -/
theorem row_why {n : ℕ} {A B : Set ℕ} (hn : 2 ≤ n) (h : Row n A B) (h1 : 1 ∈ A) {d : ℕ}
    (hdB : d ∈ B) (hd0 : d ≠ 0) (hmin : ∀ b ∈ B, b ≠ 0 → d ≤ b) :
    2 ≤ d ∧ (∀ b ∈ B, d ∣ b) ∧ (∀ a ∈ A, ∀ j < d, d * (a / d) + j ∈ A) ∧
      ∃ n' : ℕ, n = d * n' ∧ Row n' {y | d * y ∈ B} {y | d * y ∈ A} ∧
        (1 < n' → 1 ∈ {y | d * y ∈ B}) := by
  obtain ⟨d0, n', C, D, hd, hnd, hCD, hC1, rfl, rfl⟩ := row_peel hn h h1
  have hd0n : n' ≠ 1 := by
    rintro rfl
    obtain ⟨y, hy, rfl⟩ := hdB
    have hC : y = 0 := by
      have := hCD.lt hy (hCD.zero one_pos).2
      omega
    exact hd0 (by rw [hC, mul_zero])
  have hn0 : n' ≠ 0 := by rintro rfl; rw [mul_zero] at hnd; omega
  have h1C : 1 ∈ C := hC1 (by omega)
  have e : d = d0 := by
    have m : d0 ∈ scale d0 C := ⟨1, h1C, (mul_one _).symm⟩
    have a := hmin d0 m (by omega)
    obtain ⟨y, hy, rfl⟩ := hdB
    have : y ≠ 0 := by rintro rfl; simp at hd0
    exact le_antisymm a (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this))
  subst e
  have sc : {y | d * y ∈ scale d C} = C := by
    ext y
    constructor
    · rintro ⟨z, hz, e⟩
      rwa [Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) e]
    · exact fun hy => ⟨y, hy, rfl⟩
  have bl : {y | d * y ∈ blocks d D} = D := by
    ext y
    constructor
    · rintro ⟨z, hz, j, hj, e⟩
      have := (block_eq (d := d) (y := y) (y' := z) (j := 0) (j' := j) (by omega) hj
        (by simpa using e)).1
      rwa [this]
    · exact fun hy => ⟨y, hy, 0, by omega, by simp⟩
  refine ⟨hd, ?_, ?_, n', hnd, by rw [sc, bl]; exact hCD, fun _ => by rw [sc]; exact h1C⟩
  · rintro b ⟨y, _, rfl⟩
    exact Dvd.intro y rfl
  · rintro a ⟨y, hy, j, hj, rfl⟩ i hi
    refine ⟨y, hy, i, hi, ?_⟩
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

/-- `splitting-a-row` -/
theorem splitting_a_row (n : ℕ) (hn : 2 ≤ n) :
    Nonempty ({l : List ℕ // l ≠ [] ∧ (∀ d ∈ l, 2 ≤ d) ∧ l.prod = n} ≃
      {p : Sym2 (Set ℕ) // ∃ A B : Set ℕ, p = s(A, B) ∧
        Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio n)}) ∧
    (∀ A B : Set ℕ, Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio n) → 1 ∈ A →
      (B = {0} → A = Set.Iio n) ∧
      ∀ d ∈ B, d ≠ 0 → (∀ b ∈ B, b ≠ 0 → d ≤ b) →
        2 ≤ d ∧ (∀ b ∈ B, d ∣ b) ∧ (∀ a ∈ A, ∀ j < d, d * (a / d) + j ∈ A) ∧
        ∃ n' : ℕ, n = d * n' ∧
          Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) ({y | d * y ∈ B} ×ˢ {y | d * y ∈ A})
            (Set.Iio n') ∧ (1 < n' → 1 ∈ {y | d * y ∈ B})) ∧
    ({l : List ℕ | l ≠ [] ∧ (∀ d ∈ l, 2 ≤ d) ∧ l.prod = 6} = {[6], [2, 3], [3, 2]} ∧
      {p : Sym2 (Set ℕ) | ∃ A B : Set ℕ, p = s(A, B) ∧
        Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio 6)}.ncard = 3) ∧
    ({l : List ℕ | l ≠ [] ∧ (∀ d ∈ l, 2 ≤ d) ∧ l.prod = 12} =
        {[12], [2, 6], [6, 2], [3, 4], [4, 3], [2, 2, 3], [2, 3, 2], [3, 2, 2]} ∧
      {p : Sym2 (Set ℕ) | ∃ A B : Set ℕ, p = s(A, B) ∧
        Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio 12)}.ncard = 8) := by
  have ne : ∀ m : ℕ, 2 ≤ m → {l : List ℕ | l ≠ [] ∧ (∀ d ∈ l, 2 ≤ d) ∧ l.prod = m} = Seqs m := by
    intro m hm
    ext l
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    have := h.2
    rw [List.prod_nil] at this
    omega
  have card : ∀ m : ℕ, 2 ≤ m → {p : Sym2 (Set ℕ) | ∃ A B : Set ℕ, p = s(A, B) ∧
      Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2) (A ×ˢ B) (Set.Iio m)}.ncard = (Seqs m).ncard := by
    intro m hm
    obtain ⟨e⟩ := row_equiv m hm
    rw [← ne m hm]
    exact (Nat.card_congr e).symm
  refine ⟨row_equiv n hn, fun A B h h1 => ⟨fun hB => ?_, fun d hdB hd0 hmin =>
    row_why hn h h1 hdB hd0 hmin⟩,
    ⟨by rw [ne 6 (by norm_num), seqs6], ?_⟩, ⟨by rw [ne 12 (by norm_num), seqs12], ?_⟩⟩
  · have h' : Row n A B := h
    ext x
    constructor
    · intro hx
      have := h'.lt hx (show 0 ∈ B by rw [hB]; rfl)
      simpa using this
    · intro hx
      obtain ⟨a, ha, b, hb, e⟩ := h'.surj hx
      rw [hB, Set.mem_singleton_iff] at hb
      rw [hb, add_zero] at e
      exact e ▸ ha
  · rw [card 6 (by norm_num), seqs6, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_pair (by simp)]
  · rw [card 12 (by norm_num), seqs12]
    iterate 6 rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]
    rw [Set.ncard_pair (by simp)]

end Arche.Lessons.Claims.UF1
