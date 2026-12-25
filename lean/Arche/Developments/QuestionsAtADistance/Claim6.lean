import Mathlib.Data.Set.Image
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.QuestionsAtADistance.Claim6

/-!
Certificate for the claim `m6` of `dev.set.maps.there-and-back.questions-at-a-distance`, stated in
the problem "What a remainder knows".
-/

/-- The remainder of an integer on division by 12. -/
def rem (n : ℤ) : ℤ := n % 12

/-- `rem n` is the remainder: it is one of `0, ..., 11`, and `n = 12 q + rem n`. -/
theorem rem_spec (n : ℤ) : rem n ∈ Set.Icc (0 : ℤ) 11 ∧ ∃ q, n = 12 * q + rem n := by
  unfold rem
  exact ⟨⟨by omega, by omega⟩, n / 12, by omega⟩

/-- If `d` divides 12, then `d` divides `n` exactly if it divides the remainder. -/
theorem dvd_iff_dvd_rem {d n : ℤ} (hd : d ∣ 12) : d ∣ n ↔ d ∣ rem n := by
  obtain ⟨_, q, hq⟩ := rem_spec n
  have h : d ∣ 12 * q + rem n ↔ d ∣ rem n := dvd_add_right (hd.mul_right q)
  rwa [← hq] at h

/-- The numbers 0 and 12 have the same remainder, so they get the same answer. -/
theorem dvd_of_rule {d : ℤ} {c : ℤ → Prop} (h : ∀ n, d ∣ n ↔ c (rem n)) : d ∣ 12 :=
  (h 12).2 ((h 0).1 (dvd_zero d))

/-- The claim `m6`. -/
theorem certificate :
    -- `rem n` is the remainder of `n` on division by 12
    (∀ n, rem n ∈ Set.Icc (0 : ℤ) 11 ∧ ∃ q, n = 12 * q + rem n) ∧
    ∀ d : ℕ, 1 ≤ d →
      -- the multiples of `d` are the preimage of a set of remainders exactly if `d` divides 12
      ((∃ S : Set ℤ, S ⊆ Set.Icc 0 11 ∧ {n : ℤ | (d : ℤ) ∣ n} = rem ⁻¹' S) ↔ d ∣ 12) ∧
      -- the same as a rule that decides from the remainder whether `d` divides `n`
      ((∃ c : ℤ → Prop, ∀ n : ℤ, (d : ℤ) ∣ n ↔ c (rem n)) ↔ d ∣ 12) ∧
      -- the divisors of 12
      (d ∣ 12 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12) := by
  refine ⟨rem_spec, fun d hd => ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩, fun h => ?_, ?_⟩⟩
  · rintro ⟨S, _, hS⟩
    exact Int.natCast_dvd_natCast.1 (dvd_of_rule (c := (· ∈ S)) fun n => Set.ext_iff.1 hS n)
  · have h12 : (d : ℤ) ∣ 12 := Int.natCast_dvd_natCast.2 h
    refine ⟨{r | r ∈ Set.Icc (0 : ℤ) 11 ∧ (d : ℤ) ∣ r}, fun _ hr => hr.1, Set.ext fun n => ?_⟩
    exact (dvd_iff_dvd_rem h12).trans ⟨fun hr => ⟨(rem_spec n).1, hr⟩, fun hr => hr.2⟩
  · rintro ⟨c, hc⟩
    exact Int.natCast_dvd_natCast.1 (dvd_of_rule hc)
  · exact ⟨fun r => (d : ℤ) ∣ r, fun n => dvd_iff_dvd_rem (Int.natCast_dvd_natCast.2 h)⟩
  · have h1 : d ≤ 12 := Nat.le_of_dvd (by norm_num) h
    interval_cases d <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end Arche.Developments.QuestionsAtADistance.Claim6
