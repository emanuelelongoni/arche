import Mathlib
namespace Arche.Lessons.IterationOne.BezoutSystem
def Sol (m n : ℕ) (a b x : ℤ) := x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n]

/-- x.grp.products.crt.11.solution -/
theorem system (m n : ℕ) (a b : ℤ) :
    ((∃ x, Sol m n a b x) ↔ a ≡ b [ZMOD m.gcd n]) ∧
    (∀ y, Sol m n a b y → ∀ x, Sol m n a b x ↔ x ≡ y [ZMOD m.lcm n]) ∧
    ((2 : ℤ) ∣ 4 ∧ (4 : ℤ) ∣ 4 ∧ ¬(8 : ℤ) ∣ 4 ∧ Nat.gcd 2 4 ≠ 1) := by
  have A : (∃ x, Sol m n a b x) → a ≡ b [ZMOD m.gcd n] := by
    rintro ⟨x,h,k⟩
    exact (h.symm.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n))).trans
      (k.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)))
  have BC : a ≡ b [ZMOD m.gcd n] → ∃ x, Sol m n a b x := by
    intro h
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h.symm
    have B := Nat.gcd_eq_gcd_ab m n
    let x := a - t * m.gcdA n * m
    have C : x = b + t * m.gcdB n * n := by
      rw [B] at ht
      unfold x
      linear_combination ht
    refine ⟨x, Int.modEq_iff_dvd.mpr ⟨t * m.gcdA n, by unfold x; ring⟩, ?_⟩
    rw [C, Int.modEq_iff_dvd]
    exact ⟨-(t * m.gcdB n), by ring⟩
  refine ⟨⟨A,BC⟩, ?_, by decide⟩
  intro y h x
  have D : Sol m n a b x ↔ y ≡ x [ZMOD m] ∧ y ≡ x [ZMOD n] :=
    ⟨fun k => ⟨h.1.trans k.1.symm,h.2.trans k.2.symm⟩,
     fun k => ⟨k.1.symm.trans h.1,k.2.symm.trans h.2⟩⟩
  rw [D, Int.modEq_comm (a := x) (b := y)]
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
end Arche.Lessons.IterationOne.BezoutSystem
