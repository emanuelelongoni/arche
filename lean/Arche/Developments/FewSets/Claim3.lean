import Arche.Developments.FewSets.Claim1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.NatPrime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.FewSets.Claim3

/-!
Certificate for the claim `m3` of `dev.top.nearness.base-criterion.a-few-sets`, stated in the section
"What the primes have to do with it", in its margin notes and in its pauses. That there are infinitely
many primes is proved as in the text, not taken from Mathlib.
-/

open Arche.Lessons.First.W4Topology.Progressions

/-- A non-empty open set contains a progression, so it is infinite. -/
theorem infinite_of_open {U : Set ℤ} (hU : IsOpen[progTop] U) (h : U.Nonempty) : U.Infinite :=
  (progressions.2 progTop progTop_isBase).1 U hU h

/-- A progression is closed: its complement is made of the progressions of the other remainders. -/
theorem closed_P (a : ℤ) {d : ℤ} (hd : 1 ≤ d) : IsClosed[progTop] (P a d) :=
  ((progressions.2 progTop progTop_isBase).2.1 a d hd).2.2

/-- The union of all `P(0, p)`, `p` prime. -/
def multiples : Set ℤ := ⋃ p ∈ {p : ℕ | p.Prime}, P 0 p

/-- Exactly `1` and `-1` have no prime divisor. -/
theorem compl_multiples : multiplesᶜ = {1, -1} := by
  ext x
  simp only [multiples, mem_compl_iff, mem_iUnion, mem_P, sub_zero, exists_prop, mem_ofPred_eq,
    mem_insert_iff, mem_singleton_iff, Int.natCast_dvd]
  constructor
  · intro h
    by_contra k
    exact h (Nat.exists_prime_and_dvd (by omega))
  · rintro h ⟨p, hp, k⟩
    have : x.natAbs = 1 := by omega
    rw [this] at k
    exact hp.one_lt.ne' (Nat.dvd_one.1 k)

theorem not_open : ¬ IsOpen[progTop] ({1, -1} : Set ℤ) := fun h =>
  infinite_of_open h ⟨1, by simp⟩ (toFinite _)

theorem not_closed : ¬ IsClosed[progTop] multiples := fun h =>
  not_open (compl_multiples ▸ h.isOpen_compl)

/-- With finitely many primes the union would be closed. -/
theorem closed_of_finite (h : {p : ℕ | p.Prime}.Finite) : IsClosed[progTop] multiples :=
  let _ := progTop
  h.isClosed_biUnion fun _ hp => closed_P 0 (by exact_mod_cast hp.one_le)

/-- Unfolded: `P(1, D)` avoids the multiples of the primes in `F`. -/
theorem avoid (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    P 1 ((∏ p ∈ F, p : ℕ) : ℤ) ⊆ {x | ∀ p ∈ F, ¬ (p : ℤ) ∣ x} := by
  rintro _ ⟨k, rfl⟩ p hp h
  have hD : (p : ℤ) ∣ k * ((∏ p ∈ F, p : ℕ) : ℤ) :=
    Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hp)) k
  have h1 : (p : ℤ) ∣ (1 : ℕ) := by exact_mod_cast (dvd_add_left hD).1 h
  exact (hF p hp).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h1))

/-- The claim `m3`. -/
theorem certificate :
    (∀ U, IsOpen[progTop] U → U.Nonempty → U.Infinite) ∧
    (∀ a d : ℤ, 1 ≤ d → IsOpen[progTop] (P a d) ∧ IsClosed[progTop] (P a d) ∧
      -- the complement is the union of the progressions of the other remainders
      (P a d)ᶜ = ⋃ j ∈ Ico (1 : ℤ) d, P (a + j) d) ∧
    (P 0 3)ᶜ = P 1 3 ∪ P 2 3 ∧
    -- the integers in no `P(0, p)`
    {x : ℤ | ∀ p : ℕ, p.Prime → x ∉ P 0 p} = {1, -1} ∧
    ¬ IsOpen[progTop] ({1, -1} : Set ℤ) ∧
    ¬ IsClosed[progTop] (⋃ p ∈ {p : ℕ | p.Prime}, P 0 p) ∧
    ({p : ℕ | p.Prime}.Finite → IsClosed[progTop] (⋃ p ∈ {p : ℕ | p.Prime}, P 0 p)) ∧
    {p : ℕ | p.Prime}.Infinite ∧
    -- the proof unfolded
    (∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) →
      P 1 ((∏ p ∈ F, p : ℕ) : ℤ) ⊆ {x | ∀ p ∈ F, ¬ (p : ℤ) ∣ x}) ∧
    ∀ x ∈ ({31, 61, -29} : Set ℤ), x ∈ P 1 (2 * 3 * 5) ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x := by
  refine ⟨fun U => infinite_of_open, fun a d hd => ⟨open_P a hd, closed_P a hd, compl_P a hd⟩, ?_,
    ?_, not_open, not_closed, closed_of_finite, fun h => not_closed (closed_of_finite h), avoid, ?_⟩
  · ext x
    simp only [mem_compl_iff, mem_union, mem_P]
    omega
  · rw [← compl_multiples]
    ext x
    simp [multiples]
  · rintro x (rfl | rfl | rfl) <;> rw [mem_P] <;> omega

end Arche.Developments.FewSets.Claim3
