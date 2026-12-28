import Arche.Lessons.Next.N1Cancel.Corner

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.corner.six-is-one`, stated in the box
"When do the multiples of a number have a one?". The proof is that of the atom
`ring.cancel.multiples.proof`.
-/

/-- The claim `m5`. The set of the multiples of `d` is that of all classes of `dk` with an integer
`k`. The members of a class are the integers `z` in it. -/
theorem certificate (n d : ℕ) (hn : 1 ≤ n) (hd : d ∣ n) (S : Set (ZMod n))
    (hS : S = {s | ∃ k : ℤ, s = ((d * k : ℤ) : ZMod n)}) :
    -- there is a one exactly if `d` and `n/d` have no common divisor greater than `1`
    ((∃ e ∈ S, ∀ s ∈ S, e * s = s ∧ s * e = s) ↔ Nat.gcd d (n / d) = 1) ∧
    -- the one is the only class whose members have the two properties
    (∀ e ∈ S, (∀ s ∈ S, e * s = s ∧ s * e = s) → ∀ x : ZMod n,
      ((∀ z : ℤ, (z : ZMod n) = x → (d : ℤ) ∣ z ∧ z ≡ 1 [ZMOD (n / d : ℕ)]) ↔ x = e)) := by
  subst hS
  obtain ⟨h1, h2⟩ := Arche.Lessons.Next.N1Cancel.Corner.multiplesOne.1 n d hn
    (Nat.pos_of_dvd_of_pos hd hn) hd
  refine ⟨?_, fun e he h => h2 e he fun s hs => (h s hs).1⟩
  rw [← h1]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, fun s hs => (h s hs).1⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, fun s hs => ⟨h s hs, by rw [mul_comm]; exact h s hs⟩⟩⟩

end Arche.Developments.SixIsOne.Claim5
