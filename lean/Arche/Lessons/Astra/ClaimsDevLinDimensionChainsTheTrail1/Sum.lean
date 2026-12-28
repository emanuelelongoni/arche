import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Sum

def f {A : Type*} [Add A] [Sub A] (p : A × A) : A × A := (p.1 + p.2, p.1 - p.2)

/-- The rational inverse uses halves. Over the integers the two halves must be integral. -/
theorem m1 :
    Function.Bijective (f (A := ℚ)) ∧ Function.Injective (f (A := ℤ)) ∧
    (∀ s d : ℤ, (s,d) ∈ Set.range f ↔ (Even s ∧ Even d) ∨ (Odd s ∧ Odd d)) ∧
    ((1,0) : ℤ × ℤ) ∉ Set.range f ∧ f ((1,0) : ℤ × ℤ) = (1,1) ∧
    f (f ((1,0) : ℤ × ℤ)) = (2,0) ∧ ((2,0) : ℤ × ℤ) = (2 : ℤ) • ((1,0) : ℤ × ℤ) := by
  have image (s d : ℤ) : (s,d) ∈ Set.range f ↔ (Even s ∧ Even d) ∨ (Odd s ∧ Odd d) := by
    simp only [Int.even_iff, Int.odd_iff]
    constructor
    · rintro ⟨⟨x, y⟩, h⟩
      simp only [f, Prod.mk.injEq] at h
      omega
    · intro h
      refine ⟨((s+d)/2,(s-d)/2), ?_⟩
      simp only [f, Prod.mk.injEq]
      omega
  refine ⟨⟨?_, ?_⟩, ?_, image, by rw [image]; norm_num, rfl, rfl, ?_⟩
  · rintro ⟨x, y⟩ ⟨a, b⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    constructor <;> linarith
  · rintro ⟨s, d⟩
    refine ⟨((s+d)/2,(s-d)/2), ?_⟩
    simp only [f, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨x, y⟩ ⟨a, b⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    omega
  · ext <;> norm_num

/-- On the finite clock, test injectivity. In the even case half a turn
    gives a nonzero pair in the kernel. In the odd case two cancels. -/
theorem m8 (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (f (A := ZMod n)) ↔ Odd n := by
  have : NeZero n := ⟨by omega⟩
  rw [← Finite.injective_iff_surjective]
  constructor
  · intro h
    by_contra he
    rw [Nat.odd_iff] at he
    let x : ZMod n := ((n / 2 : ℕ) : ZMod n)
    have hx : x + x = 0 := by
      unfold x
      rw [← Nat.cast_add, show n/2 + n/2 = n by omega, ZMod.natCast_self]
    have hz : x = 0 := congrArg Prod.fst (h (a₁ := (x,x)) (a₂ := (0,0)) (by simp [f, hx]))
    have hd := (ZMod.natCast_eq_zero_iff (n/2) n).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hd
  · intro ho
    have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr ho)
    rintro ⟨x, y⟩ ⟨a, b⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    constructor
    · apply hu.mul_right_cancel
      linear_combination h.1 + h.2
    · apply hu.mul_right_cancel
      linear_combination h.1 - h.2

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Sum
