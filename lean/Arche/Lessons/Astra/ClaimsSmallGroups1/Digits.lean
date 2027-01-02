import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Digits
noncomputable section

open scoped Fin.CommRing

def carries (a : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
    let z := (a + p.1.val) + (a + p.2.val)
    z < a ∨ a + 9 < z).card

set_option maxRecDepth 8000 in
theorem certificate : carries (-4) = 25 ∧ carries 0 = 45 ∧
    ¬ ∃ d : Fin 10 → ℤ, (∀ i, d i % 10 = i.val) ∧
      (∀ i j, ∃ k, (d i + d j) % 100 = d k % 100) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨d,h,c⟩
  have step (i : Fin 10) : ∃ k, (d i + d 1) % 100 = d k % 100 ∧
      k.val = (i.val + 1) % 10 := by
    obtain ⟨k,e⟩ := c i 1
    have := h i
    have := h 1
    have := h k
    refine ⟨k,e,?_⟩
    norm_num at *
    omega
  have jump (i : Fin 10) : (d i + d 1) % 100 = d (i+1) % 100 := by
    obtain ⟨k,e,r⟩ := step i
    have : k = i+1 := Fin.ext r
    rwa [this] at e
  have a := h 1
  norm_num at a
  have b (n : ℕ) : (d 0 + (n:ℤ)*d 1) % 100 = d (n:Fin 10) % 100 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul,one_mul,←add_assoc, ←jump]
      omega
  have e := b 10
  rw [show ((10:ℕ):Fin 10) = 0 by decide] at e
  omega

end
end Arche.Lessons.Astra.ClaimsSmallGroups1.Digits
