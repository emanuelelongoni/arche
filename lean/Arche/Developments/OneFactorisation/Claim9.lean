import Arche.Developments.OneFactorisation.Claim2

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim9

open Arche.Lessons.First.W8Division.Factorisation
  (IsSystem Indecomposable exists_indecomposables unique)
open Arche.Developments.OneFactorisation.Claim2 (OneWay)

/-!
Certificate for the claim `m9` of `dev.nt.division.exponents.one-factorisation`, stated in the
section "What each of them uses".

`Indecomposable M c` says that `c` is a member other than 1 and not a product of two members other
than 1: it "cannot be split". A way to write a number as a product is a list, and "up to order" is
`List.Perm`. Differences are taken in the integers.
-/

/-- The odd positive integers (0 is not odd). -/
def M : Set ℕ := {n | Odd n}

theorem mem_M {n : ℕ} : n ∈ M ↔ Odd n := Iff.rfl

theorem M_system : IsSystem M where
  pos _ hm := (mem_M.mp hm).pos
  one := odd_one
  mul _ ha _ hb := (mem_M.mp ha).mul (mem_M.mp hb)

/-- The members that cannot be split are the odd primes: every divisor of an odd number is odd. -/
theorem indecomposable_iff {c : ℕ} : Indecomposable M c ↔ c.Prime ∧ c ≠ 2 := by
  constructor
  · rintro ⟨hc, h1, hsplit⟩
    refine ⟨?_, by rintro rfl; exact absurd (mem_M.mp hc) (by decide)⟩
    by_contra hp
    obtain ⟨a, ⟨b, rfl⟩, ha1, hac⟩ := Nat.exists_dvd_of_not_prime
      (Nat.lt_of_le_of_ne (mem_M.mp hc).pos (Ne.symm h1)) hp
    obtain ⟨ha, hb⟩ := Nat.odd_mul.mp (mem_M.mp hc)
    exact hsplit ⟨a, ha, b, hb, ha1, by rintro rfl; simp at hac, rfl⟩
  · rintro ⟨hp, h2⟩
    refine ⟨hp.odd_of_ne_two h2, hp.ne_one, ?_⟩
    rintro ⟨a, -, b, -, ha, hb, rfl⟩
    exact Nat.not_prime_mul ha hb hp

/-- Factorisation in `M` is the ordinary one, so it is unique. -/
theorem oneWay : OneWay M := fun _ _ l l' hl hl' e e' =>
  unique l l' (fun a ha => (indecomposable_iff.mp (hl a ha)).1)
    (fun a ha => (indecomposable_iff.mp (hl' a ha)).1) (e.trans e'.symm)

/-- The claim `m9`. -/
theorem certificate :
    -- `M` consists of the odd positive integers
    (∀ n : ℕ, n ∈ M ↔ 0 < n ∧ Odd n) ∧
    -- `M` contains 1 and all products of its members
    (1 ∈ M ∧ ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) ∧
    -- every member is a product of members that cannot be split ...
    (∀ n ∈ M, ∃ l : List ℕ, (∀ a ∈ l, Indecomposable M a) ∧ l.prod = n) ∧
    -- ... in only one way up to order
    (∀ n ∈ M, ∀ l l' : List ℕ, (∀ a ∈ l, Indecomposable M a) → (∀ a ∈ l', Indecomposable M a) →
      l.prod = n → l'.prod = n → l.Perm l') ∧
    -- this is the ordinary factorisation: the members that cannot be split are the odd primes
    (∀ c : ℕ, Indecomposable M c ↔ c.Prime ∧ c ≠ 2) ∧
    -- the difference of two members is even and not a member
    (∀ a ∈ M, ∀ b ∈ M, Even ((a : ℤ) - b) ∧ ¬ ∃ c ∈ M, (c : ℤ) = (a : ℤ) - b) := by
  refine ⟨fun n => ⟨fun h => ⟨M_system.pos n h, h⟩, fun h => h.2⟩, ⟨M_system.one, M_system.mul⟩,
    exists_indecomposables M_system, oneWay, fun _ => indecomposable_iff, fun a ha b hb => ?_⟩
  have h : Even ((a : ℤ) - b) :=
    ((Int.odd_natCast a).mpr ha).sub_odd ((Int.odd_natCast b).mpr hb)
  refine ⟨h, ?_⟩
  rintro ⟨c, hc, hcab⟩
  exact Int.not_even_iff_odd.mpr ((Int.odd_natCast c).mpr hc) (hcab ▸ h)

end Arche.Developments.OneFactorisation.Claim9
