import Arche.Lessons.Next.N8Order.AllRankings
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# The prime numbers backwards

The positive whole numbers, ordered by divisibility, have no infinite descending sequence, but they
have a ranking that is no well-order: first `1`, then the prime numbers from large to small, then
all other numbers by size.
-/

namespace Arche.Lessons.Next.N8Order.PrimesBackwards

open AllRankings

/-- The positive whole numbers, to be ordered by divisibility. -/
def Div : Type := {n : ℕ // 0 < n}

/-- `x ≤ y` says that `x` divides `y`. -/
instance : PartialOrder Div where
  le x y := x.1 ∣ y.1
  le_refl x := dvd_refl x.1
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Subtype.ext (Nat.dvd_antisymm h h')

/-- A proper divisor is smaller. -/
theorem lt_of_lt {x y : Div} (h : x < y) : x.1 < y.1 :=
  lt_of_le_of_ne (Nat.le_of_dvd y.2 h.le) fun he => h.ne (Subtype.ext he)

/-- So nothing descends for ever. -/
theorem noDescent : NoDescent Div := by
  rintro ⟨x, hx⟩
  have key : ∀ n, (x n).1 + n ≤ (x 0).1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := lt_of_lt (hx n); omega
  have h1 := key ((x 0).1 + 1)
  omega

open Classical in
/-- The three groups: `0` for the number `1`, `1` for the prime numbers, `2` for all others. -/
noncomputable def group (x : Div) : ℕ := if x.1 = 1 then 0 else if x.1.Prime then 1 else 2

/-- `x` comes before `y` or is equal to it: `x` is in an earlier group, or both are in the same
group, and the prime numbers go from large to small, the others by size. -/
def Before (x y : Div) : Prop :=
  group x < group y ∨ group x = group y ∧ (x.1.Prime ∧ y.1 ≤ x.1 ∨ ¬ x.1.Prime ∧ x.1 ≤ y.1)

theorem group_eq_one {x : Div} : group x = 1 ↔ x.1.Prime := by
  unfold group
  split_ifs with h1 h2
  · simp [h1, Nat.not_prime_one]
  · simp [h2]
  · simp [h2]

theorem prime_iff {x y : Div} (h : group x = group y) : x.1.Prime ↔ y.1.Prime := by
  rw [← group_eq_one, ← group_eq_one, h]

/-- This is a total order, and it contains divisibility. -/
theorem before_ranking : Ranking Before where
  antisymm := by
    rintro x y (h | ⟨hg, h⟩) (h' | ⟨hg', h'⟩)
    · omega
    · omega
    · omega
    · have := prime_iff hg
      apply Subtype.ext
      rcases h with ⟨hp, h⟩ | ⟨hp, h⟩ <;> rcases h' with ⟨hq, h'⟩ | ⟨hq, h'⟩
      · exact le_antisymm h' h
      · exact absurd (this.mp hp) hq
      · exact absurd (this.mpr hq) hp
      · exact le_antisymm h h'
  trans := by
    rintro x y z (h | ⟨hg, h⟩) (h' | ⟨hg', h'⟩)
    · exact Or.inl (h.trans h')
    · exact Or.inl (hg' ▸ h)
    · exact Or.inl (hg ▸ h')
    · have := prime_iff hg
      refine Or.inr ⟨hg.trans hg', ?_⟩
      rcases h with ⟨hp, h⟩ | ⟨hp, h⟩ <;> rcases h' with ⟨hq, h'⟩ | ⟨hq, h'⟩
      · exact Or.inl ⟨hp, h'.trans h⟩
      · exact absurd (this.mp hp) hq
      · exact absurd (this.mpr hq) hp
      · exact Or.inr ⟨hp, h.trans h'⟩
  total := by
    intro x y
    rcases lt_trichotomy (group x) (group y) with h | h | h
    · exact Or.inl (Or.inl h)
    · have := prime_iff h
      by_cases hp : x.1.Prime
      · exact (le_total y.1 x.1).imp (fun hl => Or.inr ⟨h, Or.inl ⟨hp, hl⟩⟩)
          fun hl => Or.inr ⟨h.symm, Or.inl ⟨this.mp hp, hl⟩⟩
      · exact (le_total x.1 y.1).imp (fun hl => Or.inr ⟨h, Or.inr ⟨hp, hl⟩⟩)
          fun hl => Or.inr ⟨h.symm, Or.inr ⟨mt this.mpr hp, hl⟩⟩
    · exact Or.inr (Or.inl h)
  contains := by
    intro x y hxy
    have hd : x.1 ∣ y.1 := hxy
    have hle : x.1 ≤ y.1 := Nat.le_of_dvd y.2 hd
    by_cases h1 : y.1 = 1
    · -- the only divisor of `1` is `1`
      obtain rfl : x = y := Subtype.ext (by have := x.2; omega)
      exact Or.inr ⟨rfl, Or.inr ⟨by rw [h1]; exact Nat.not_prime_one, le_rfl⟩⟩
    by_cases hp : y.1.Prime
    · -- a proper divisor of a prime number is `1`
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact Or.inl (by simp [group, h, h1, hp])
      · obtain rfl : x = y := Subtype.ext h
        exact Or.inr ⟨rfl, Or.inl ⟨hp, le_rfl⟩⟩
    · -- a divisor of a number in the last group is not larger, in an earlier or the same group
      have hy : group y = 2 := by simp [group, h1, hp]
      by_cases hx : group x = 2
      · refine Or.inr ⟨hx.trans hy.symm, Or.inr ⟨fun h => ?_, hle⟩⟩
        have := group_eq_one.mpr h
        omega
      · refine Or.inl ?_
        have : group x ≤ 2 := by unfold group; split_ifs <;> omega
        omega

/-- The set of the prime numbers has no first element in this order. -/
theorem primes_no_first : ¬ ∃ m ∈ {x : Div | x.1.Prime}, ∀ y ∈ {x : Div | x.1.Prime}, Before m y := by
  rintro ⟨m, hm, hfirst⟩
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (m.1 + 1)
  rcases hfirst ⟨q, hp.pos⟩ hp with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · have h1 := group_eq_one.mpr hm
    have h2 := group_eq_one (x := ⟨q, hp.pos⟩).mpr hp
    omega
  · have h : q ≤ m.1 := h
    omega
  · exact h hm

/-- **set.order.false-no-descent.witness**: for the positive whole numbers, ordered by
divisibility, nothing descends for ever; `Before` is a ranking; the set of the prime numbers is
non-empty and has no first element in it; so `Before` is no well-order, and the claim is false. The
prime numbers are an infinite antichain. -/
theorem primes_backwards :
    NoDescent Div ∧ Ranking Before ∧
    ({x : Div | x.1.Prime}.Nonempty ∧
      ¬ ∃ m ∈ {x : Div | x.1.Prime}, ∀ y ∈ {x : Div | x.1.Prime}, Before m y) ∧
    ¬ WellOrder Before ∧
    (¬ ∀ (X : Type) [PartialOrder X], NoDescent X →
      ∀ r : X → X → Prop, Ranking r → WellOrder r) ∧
    ({x : Div | x.1.Prime}.Infinite ∧
      ∀ x ∈ {x : Div | x.1.Prime}, ∀ y ∈ {x : Div | x.1.Prime}, x ≤ y → x = y) := by
  have hne : {x : Div | x.1.Prime}.Nonempty := ⟨⟨2, two_pos⟩, Nat.prime_two⟩
  have hw : ¬ WellOrder Before := fun h => primes_no_first (h _ hne)
  refine ⟨noDescent, before_ranking, ⟨hne, primes_no_first⟩, hw,
    fun h => hw (h Div noDescent _ before_ranking), ?_, fun x hx y hy h =>
      Subtype.ext ((Nat.prime_dvd_prime_iff_eq hx hy).mp h)⟩
  intro hfin
  refine Nat.infinite_setOfPred_prime ((hfin.image Subtype.val).subset fun p hp => ?_)
  exact ⟨⟨p, Nat.Prime.pos hp⟩, hp, rfl⟩

end Arche.Lessons.Next.N8Order.PrimesBackwards
