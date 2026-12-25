import Arche.Lessons.First.W1Maps.InheritedQuotients

set_option autoImplicit false

namespace Arche.Developments.WhatAMapForgets.Claim5

/-!
Certificate for the claim `m5` of `dev.set.maps.quotient.what-a-map-forgets`: a map that respects
the given pairs respects all that follows from them, and the lamp. `IsLeast R S` says that `S` is an
equivalence relation, contains `R`, and is contained in every equivalence relation that contains `R`.
-/

open Arche.Lessons.First.W1Maps.InheritedQuotients

universe u v

/-- The equivalence relation `f x = f y` contains `R`, and so it contains the smallest one. -/
theorem respects {X : Type u} {Y : Type v} {R S : X → X → Prop} (hS : IsLeast R S) {f : X → Y}
    (h : ∀ x y, R x y → f x = f y) (x y : X) (xy : S x y) : f x = f y :=
  hS.2.2 (kernel f) (kernel_equivalence f) h x y xy

/-- The given pairs: `n` with `n + 4`, and `n` with `n + 6`. -/
def given (m n : ℤ) : Prop := n = m + 4 ∨ n = m + 6

/-- Six steps forwards and four back. -/
theorem two_on {C : Type u} {c : ℤ → C} (h4 : ∀ n, c (n + 4) = c n) (h6 : ∀ n, c (n + 6) = c n)
    (n : ℤ) : c (n + 2) = c n := by
  rw [← h4 (n + 2), show n + 2 + 4 = n + 6 by ring, h6]

/-- After steps of two, only the parity matters. -/
theorem same_parity {C : Type u} {c : ℤ → C} (h2 : ∀ n, c (n + 2) = c n) (n k : ℤ) :
    c (n + 2 * k) = c n := by
  induction k using Int.induction_on with
  | zero => rw [mul_zero, add_zero]
  | succ k ih => rw [← ih, ← h2 (n + 2 * k), mul_add, mul_one, add_assoc]
  | pred k ih => rw [← ih, ← h2 (n + 2 * (-k - 1))]; congr 1; ring

theorem even_equivalence : Equivalence fun m n : ℤ => Even (m - n) := by
  simp only [Int.even_iff]
  exact ⟨fun _ => by omega, fun h => by omega, fun h k => by omega⟩

/-- The smallest equivalence relation for the lamp. -/
theorem lamp_least : IsLeast given fun m n => Even (m - n) := by
  refine ⟨even_equivalence, ?_, fun T hT hR m n h => ?_⟩
  · rintro m n (rfl | rfl) <;> rw [Int.even_iff] <;> omega
  · -- the map that sends a day to its class for `T` respects the steps of `4` and `6`
    have h2 := two_on (c := proj T) (fun n => (proj_eq_iff hT).2 (hT.symm (hR _ _ (Or.inl rfl))))
      fun n => (proj_eq_iff hT).2 (hT.symm (hR _ _ (Or.inr rfl)))
    obtain ⟨k, hk⟩ := h.two_dvd
    obtain rfl : m = n + 2 * k := by omega
    exact (proj_eq_iff hT).1 (same_parity h2 n k)

/-- The claim `m5`. -/
theorem certificate :
    -- there is exactly one smallest equivalence relation containing `R`, and a map that respects
    -- the pairs of `R` respects its pairs
    (∀ (X : Type u) (Y : Type v) (R : X → X → Prop) (f : X → Y), (∀ x y, R x y → f x = f y) →
      (∃! S, IsLeast R S) ∧ ∀ S, IsLeast R S → ∀ x y, S x y → f x = f y) ∧
    -- the lamp, with colours from any set
    (∀ (C : Type u) (c : ℤ → C), (∀ n, c (n + 4) = c n) → (∀ n, c (n + 6) = c n) →
      (∀ n, c (n + 2) = c n) ∧
      (∀ n, (Even n → c n = c 0) ∧ (Odd n → c n = c 1)) ∧
      (Set.range c).Finite ∧ (Set.range c).ncard ≤ 2) ∧
    -- the parity of the day is such a lamp, with two colours
    ((∀ n : ℤ, (n + 4) % 2 = n % 2) ∧ (∀ n : ℤ, (n + 6) % 2 = n % 2) ∧
      (Set.range fun n : ℤ => n % 2).ncard = 2) ∧
    -- the smallest equivalence relation with `n ∼ n + 4` and `n ∼ n + 6`
    ∀ S : ℤ → ℤ → Prop, IsLeast (fun m n => n = m + 4 ∨ n = m + 6) S ↔
      ∀ m n, S m n ↔ Even (m - n) := by
  refine ⟨fun X Y R f h => ⟨(generated_by_zigzags R).1, fun S hS => respects hS h⟩,
    fun C c h4 h6 => ?_, ⟨fun n => by omega, fun n => by omega, ?_⟩, fun S => ⟨fun h m n => ?_,
      fun h => ?_⟩⟩
  · have h2 := two_on h4 h6
    have even : ∀ n, Even n → c n = c 0 := fun n h => by
      obtain ⟨k, rfl⟩ := h.two_dvd
      simpa using same_parity h2 0 k
    have odd : ∀ n, Odd n → c n = c 1 := by
      rintro _ ⟨k, rfl⟩
      rw [add_comm]
      exact same_parity h2 1 k
    have sub : Set.range c ⊆ {c 0, c 1} := by
      rintro _ ⟨n, rfl⟩
      exact (Int.even_or_odd n).imp (even n) (odd n)
    have fin : ({c 0, c 1} : Set C).Finite := Set.toFinite _
    refine ⟨h2, fun n => ⟨even n, odd n⟩, fin.subset sub,
      (Set.ncard_le_ncard sub fin).trans ?_⟩
    have := Set.ncard_insert_le (c 0) {c 1}
    rwa [Set.ncard_singleton] at this
  · have : (Set.range fun n : ℤ => n % 2) = {0, 1} := by
      ext r
      constructor
      · rintro ⟨n, rfl⟩
        exact Int.emod_two_eq_zero_or_one n
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [this]
    exact Set.ncard_pair (by decide)
  · exact ⟨h.2.2 _ lamp_least.1 lamp_least.2.1 m n, lamp_least.2.2 _ h.1 h.2.1 m n⟩
  · obtain rfl : S = fun m n => Even (m - n) := funext fun m => funext fun n => propext (h m n)
    exact lamp_least

end Arche.Developments.WhatAMapForgets.Claim5
