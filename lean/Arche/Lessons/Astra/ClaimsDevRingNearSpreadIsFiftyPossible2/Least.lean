import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Least

/-- Each coefficient may use its own power of f. -/
def Allowed (f : ℕ) (u : ℚ) : Prop :=
  ∃ (a : ℤ) (i : ℕ), u = a / (f : ℚ) ^ i

private lemma needed {f p : ℕ} {u : ℚ} (hf : 1 ≤ f) (hp : p.Prime)
    (hu : Allowed f u) (he : p * u = 1) : p ∣ f := by
  obtain ⟨a, i, rfl⟩ := hu
  rw [← mul_div_assoc, div_eq_iff (by positivity), one_mul] at he
  have hd : (p : ℤ) ∣ (f : ℤ) ^ i := ⟨a, by exact_mod_cast he.symm⟩
  exact hp.dvd_of_dvd_pow (n := i) (by exact_mod_cast hd)

private lemma ints (z : ℤ) : Allowed 1 z := ⟨z, 0, by simp⟩

theorem smallest_denominator :
    IsLeast {f : ℕ | 1 ≤ f ∧ ∀ x y : ℤ, ∃ u v : ℚ, Allowed f u ∧ Allowed f v ∧
      3 * u + v = x ∧ u + 2 * v = y} 5 ∧
    IsLeast {f : ℕ | 1 ≤ f ∧ ∀ x y : ℤ, ∃ u v : ℚ, Allowed f u ∧ Allowed f v ∧
      2 * u = x ∧ 3 * v = y} 6 ∧
    IsLeast {f : ℕ | 1 ≤ f ∧ ∀ x : ℤ, ∃ u : ℚ, Allowed f u ∧ 4 * u = x} 2 ∧
    IsLeast {f : ℕ | 1 ≤ f ∧ ∀ x y : ℤ, ∃ u v w : ℚ,
      Allowed f u ∧ Allowed f v ∧ Allowed f w ∧ 2 * u + w = x ∧ 3 * v + w = y} 1 := by
  refine ⟨⟨⟨by decide, ?_⟩, ?_⟩, ⟨⟨by decide, ?_⟩, ?_⟩, ⟨⟨by decide, ?_⟩, ?_⟩,
    ⟨⟨by decide, ?_⟩, fun _ h => h.1⟩⟩
  · intro x y
    refine ⟨_, _, ⟨2*x-y, 1, rfl⟩, ⟨3*y-x, 1, rfl⟩, ?_, ?_⟩ <;> push_cast <;> ring
  · rintro f ⟨hf, h⟩
    obtain ⟨u,v,hu,_,hx,hy⟩ := h 0 (-1)
    apply Nat.le_of_dvd hf (needed hf Nat.prime_five hu ?_)
    push_cast at hx hy ⊢
    linear_combination 2 * hx - hy
  · intro x y
    refine ⟨_, _, ⟨3*x, 1, rfl⟩, ⟨2*y, 1, rfl⟩, ?_, ?_⟩ <;> push_cast <;> ring
  · rintro f ⟨hf, h⟩
    obtain ⟨u,v,hu,hv,hx,hy⟩ := h 1 1
    have d2 := needed hf Nat.prime_two hu (by simpa using hx)
    have d3 := needed hf Nat.prime_three hv (by simpa using hy)
    exact Nat.le_of_dvd hf ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd d2 d3)
  · intro x
    refine ⟨_, ⟨x, 2, rfl⟩, ?_⟩
    push_cast
    ring
  · rintro f ⟨hf, h⟩
    obtain ⟨u, ⟨a,i,ha⟩, hx⟩ := h 1
    have hu : Allowed f (2*u) := ⟨2*a, i, by rw [ha]; push_cast; ring⟩
    apply Nat.le_of_dvd hf (needed hf Nat.prime_two hu ?_)
    push_cast at hx ⊢
    linear_combination hx
  · intro x y
    refine ⟨_, _, _, ints (y-x), ints (y-x), ints (3*x-2*y), ?_, ?_⟩ <;> push_cast <;> ring

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Least
