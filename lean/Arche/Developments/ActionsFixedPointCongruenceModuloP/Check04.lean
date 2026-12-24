import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check04
open MulAction

-- Translation in each block. The generator advances one place cyclically.
def FreeExample (n : ℕ) {Y : Type} (size : ℕ) (f : ZMod n → Y → Y) : Prop :=
  Nat.card (ZMod n) = n ∧ Nat.card Y = size ∧
  (∀ x, f 0 x = x) ∧ (∀ i j x, f (i+j) x = f i (f j x)) ∧ ∀ x, f 1 x ≠ x

def shift {n p : ℕ} (h : p ∣ n) (i : ZMod n) (x : ZMod p) :=
  ZMod.castHom h (ZMod p) i + x

theorem blocks {n p : ℕ} [NeZero n] [NeZero p] (hne : (1 : ZMod p) ≠ 0)
    (h : p ∣ n) (k : ℕ) :
    FreeExample n (k*p) (fun i (x : Fin k × ZMod p) => (x.1, shift h i x.2)) := by
  refine ⟨by simp [Nat.card_eq_fintype_card, ZMod.card],
    by simp [Nat.card_eq_fintype_card, ZMod.card], ?_, ?_, ?_⟩
  · simp [shift]
  · simp [shift, -ZMod.castHom_apply, add_assoc]
  · simp [shift, -ZMod.castHom_apply, hne]

variable (G X : Type*) [Group G] [MulAction G X] [Finite X]

theorem residue {p n : ℕ} (hp : p.Prime) (hg : Nat.card G = p^n) :
    Nat.card X % p = Nat.card (fixedPoints G X) % p := by
  let : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.of_card hg).card_modEq_card_fixedPoints X

def mixed (i : ZMod 12) := Sum.map (shift (by decide : 3 ∣ 12) i) (shift (by decide : 4 ∣ 12) i)

/-- What a situation gives about a group acting on a finite set: the order of the group; the size of
the set, if it is given; whether one fixed point is known; and, if all fixed points are known, how
many there are. -/
structure Given where
  order : ℕ
  size : Option ℕ
  oneFixed : Bool
  allFixed : Option ℕ

/-- The five situations, in the order of the question. -/
def situation : Fin 5 → Given := ![
  ⟨125, some 625, true, none⟩,
  ⟨7, none, true, some 3⟩,
  ⟨81, some 100, false, none⟩,
  ⟨9, some 12, false, none⟩,
  ⟨12, some 7, false, none⟩]

/-- The common premise: `p` is a prime and the order of the group is a power of it. -/
def PrimePower (p : ℕ) (d : Given) : Prop := p.Prime ∧ ∃ n, d.order = p^n

/-- Reading (a): the size of the set is known and is not a multiple of `p`. -/
def ReadingA (p : ℕ) (d : Given) : Prop := PrimePower p d ∧ ∃ s, d.size = some s ∧ ¬ p ∣ s

/-- Reading (b): the size of the set is known to be a multiple of `p`, and one fixed point is
known. -/
def ReadingB (p : ℕ) (d : Given) : Prop :=
  PrimePower p d ∧ (∃ s, d.size = some s ∧ p ∣ s) ∧ d.oneFixed = true

/-- Reading (c): the fixed points are known. -/
def ReadingC (p : ℕ) (d : Given) : Prop := PrimePower p d ∧ ∃ k, d.allFixed = some k

/-- The four options: a reading applies if its premises are met for some prime, and the last option
says that no reading applies. -/
def Applies : Fin 4 → Given → Prop := ![
  fun d => ∃ p, ReadingA p d,
  fun d => ∃ p, ReadingB p d,
  fun d => ∃ p, ReadingC p d,
  fun d => ∀ p, ¬ ReadingA p d ∧ ¬ ReadingB p d ∧ ¬ ReadingC p d]

/-- The answer of the check. -/
def key : Fin 5 → Fin 4 := ![1, 2, 0, 3, 3]

/-- The action of `G` on `X` is as the data say. -/
def Fits (d : Given) : Prop :=
  Nat.card G = d.order ∧ (∀ s, d.size = some s → Nat.card X = s) ∧
  (d.oneFixed = true → (fixedPoints G X).Nonempty) ∧
  ∀ k, d.allFixed = some k → Nat.card (fixedPoints G X) = k

/-- The premises of a reading give its conclusion. -/
theorem sound (d : Given) (p : ℕ) (fits : Fits G X d) :
    (ReadingA p d → (fixedPoints G X).Nonempty) ∧
    (ReadingB p d → p ≤ Nat.card (fixedPoints G X)) ∧
    (ReadingC p d → ∀ k, d.allFixed = some k → Nat.card X ≡ k [MOD p]) := by
  obtain ⟨order, size, one, all⟩ := fits
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨hp, n, hn⟩, s, hs, no⟩
    have r := residue G X hp (order.trans hn)
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty] at empty
    rw [size s hs, empty] at r
    exact no (Nat.dvd_of_mod_eq_zero (by simpa using r))
  · rintro ⟨⟨hp, n, hn⟩, ⟨s, hs, yes⟩, known⟩
    have r := residue G X hp (order.trans hn)
    rw [size s hs, Nat.mod_eq_zero_of_dvd yes] at r
    have : Nonempty (fixedPoints G X) := (one known).to_subtype
    exact Nat.le_of_dvd Nat.card_pos (Nat.dvd_of_mod_eq_zero r.symm)
  · rintro ⟨⟨hp, n, hn⟩, -⟩ k hk
    rw [← all k hk]
    exact residue G X hp (order.trans hn)

/-- A power of a prime `q`, other than `1`, is a power of no other prime. -/
theorem samePrime {q k p : ℕ} {d : Given} (hq : q.Prime) (hk : k ≠ 0) (e : d.order = q^k)
    (h : PrimePower p d) : p = q := by
  obtain ⟨hp, n, hn⟩ := h
  have : q ∣ p^n := by rw [← hn, e]; exact dvd_pow_self q hk
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm

theorem twelve (p n : ℕ) (hp : p.Prime) : 12 ≠ p^n := by
  intro h
  have a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^n by rw [← h]; decide)
  have b := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^n by rw [← h]; decide)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp a
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp b
  omega

/-- When the order is a power of `q`, the options can be read off for `q` alone. -/
theorem options {q k : ℕ} {d : Given} (hq : q.Prime) (hk : k ≠ 0) (e : d.order = q^k) :
    (Applies 0 d ↔ ∃ s, d.size = some s ∧ ¬ q ∣ s) ∧
    (Applies 1 d ↔ (∃ s, d.size = some s ∧ q ∣ s) ∧ d.oneFixed = true) ∧
    (Applies 2 d ↔ ∃ n, d.allFixed = some n) := by
  have pq : PrimePower q d := ⟨hq, k, e⟩
  refine ⟨⟨?_, fun h => ⟨q, pq, h⟩⟩, ⟨?_, fun h => ⟨q, pq, h⟩⟩, ⟨?_, fun h => ⟨q, pq, h⟩⟩⟩ <;>
  · rintro ⟨p, hp, h⟩
    obtain rfl := samePrime hq hk e hp
    exact h

theorem noneOf (d : Given) :
    Applies 3 d ↔ ¬ Applies 0 d ∧ ¬ Applies 1 d ∧ ¬ Applies 2 d := by
  change (∀ p, ¬ ReadingA p d ∧ ¬ ReadingB p d ∧ ¬ ReadingC p d) ↔
    (¬ ∃ p, ReadingA p d) ∧ (¬ ∃ p, ReadingB p d) ∧ ¬ ∃ p, ReadingC p d
  simp only [not_exists, forall_and]

theorem matching (i : Fin 5) (j : Fin 4) : Applies j (situation i) ↔ j = key i := by
  have o0 := options (d := situation 0) (q := 5) (k := 3) (by decide) (by decide) rfl
  have o1 := options (d := situation 1) (q := 7) (k := 1) (by decide) (by decide) rfl
  have o2 := options (d := situation 2) (q := 3) (k := 4) (by decide) (by decide) rfl
  have o3 := options (d := situation 3) (q := 3) (k := 2) (by decide) (by decide) rfl
  have o4 : ¬ Applies 0 (situation 4) ∧ ¬ Applies 1 (situation 4) ∧ ¬ Applies 2 (situation 4) := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨p, ⟨hp, n, hn⟩, -⟩ <;> exact twelve p n hp hn
  have n := noneOf (situation i)
  fin_cases i
  all_goals fin_cases j
  all_goals simp_all [situation, key]

/-- What each situation gives is written as data, and a reading applies when its premises are met by
the data, for a prime of which the group order is a power. In each of the five situations the keyed
option applies and no other. For every action that is as some data say, the premises of a reading
give its conclusion: (a) there is a fixed point, (b) there are at least `p`, (c) the size of the set
is congruent modulo `p` to the number of fixed points.
Then the consequences in the situations: at least `5` fixed points in the first; a size congruent to
`3` modulo `7` in the second; a fixed point in the third; and for the fourth and fifth, actions of
the given sizes in which no point is fixed, where `12` is no prime power and `7` is a multiple of
neither `2` nor `3`. -/
theorem certificate :
    (∀ i j, Applies j (situation i) ↔ j = key i) ∧
    (∀ d p, Fits G X d →
      (ReadingA p d → (fixedPoints G X).Nonempty) ∧
      (ReadingB p d → p ≤ Nat.card (fixedPoints G X)) ∧
      (ReadingC p d → ∀ k, d.allFixed = some k → Nat.card X ≡ k [MOD p])) ∧
    (Nat.card G = 125 → Nat.card X = 625 → 0 < Nat.card (fixedPoints G X) →
      5 ≤ Nat.card (fixedPoints G X)) ∧
    (Nat.card G = 7 → Nat.card (fixedPoints G X) = 3 → Nat.card X ≡ 3 [MOD 7]) ∧
    (Nat.card G = 81 → Nat.card X = 100 → 0 < Nat.card (fixedPoints G X)) ∧
    FreeExample 9 12 (fun i (x : Fin 4 × ZMod 3) => (x.1, shift (by decide : 3 ∣ 9) i x.2)) ∧
    FreeExample 12 7 mixed ∧ ¬ 2 ∣ (7:ℕ) ∧ ¬ 3 ∣ (7:ℕ) ∧
    (∀ p n : ℕ, p.Prime → 12 ≠ p^n) ∧
    -- The arithmetic premises that separate reading (a) from the others.
    (125 = 5^3 ∧ 5 ∣ (625:ℕ)) ∧ (81 = 3^4 ∧ ¬ 3 ∣ (100:ℕ)) ∧ (9 = 3^2 ∧ 3 ∣ (12:ℕ)) := by
  refine ⟨matching, sound G X, ?_, ?_, ?_, blocks (by decide) (by decide : 3 ∣ 9) 4, ?_,
    by decide, by decide, twelve, by decide, by decide, by decide⟩
  · intro h hx hf
    have := residue G X (p := 5) (n := 3) (by decide) h
    omega
  · intro h hf
    rw [← hf]
    exact residue G X (p := 7) (n := 1) (by decide) h
  · intro h hx
    have := residue G X (n := 4) Nat.prime_three h
    omega
  · refine ⟨by simp [Nat.card_eq_fintype_card, ZMod.card],
      by simp [Nat.card_eq_fintype_card, ZMod.card], ?_, ?_, ?_⟩
    · rintro (x|x) <;> simp [mixed, shift]
    · rintro i j (x|x) <;> simp [mixed, shift, add_assoc]
    · rintro (x|x) <;> simp [mixed, shift]; decide

end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check04
