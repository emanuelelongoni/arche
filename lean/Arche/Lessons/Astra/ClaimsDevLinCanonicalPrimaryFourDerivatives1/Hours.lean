import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Hours

theorem certificate (A : Type*) [AddCommGroup A] (m n : ℤ)
    (cop : IsCoprime m n) (kill : ∀ a : A, (m*n) • a = 0) :
    (∀ a : A, ∃! p : A × A, p.1 + p.2 = a ∧ m • p.1 = 0 ∧ n • p.2 = 0) ∧
    ((8 : ZMod 12) + 9 = 5 ∧ (3 : ℤ) • (8 : ZMod 12) = 0 ∧
      (4 : ℤ) • (9 : ZMod 12) = 0) := by
  refine ⟨?_, by decide⟩
  obtain ⟨r,s,e⟩ := cop
  intro a
  have split (b : A) : (s*n) • b + (r*m) • b = b := by
    rw [add_comm, ← add_smul, e, one_smul]
  refine ⟨((s*n) • a, (r*m) • a), ⟨split a, ?_, ?_⟩, ?_⟩
  · change m • ((s*n) • a) = 0
    rw [← mul_smul, show m*(s*n) = s*(m*n) by ring, mul_smul, kill, smul_zero]
  · change n • ((r*m) • a) = 0
    rw [← mul_smul, show n*(r*m) = r*(m*n) by ring, mul_smul, kill, smul_zero]
  · rintro ⟨x,y⟩ ⟨rfl,hx,hy⟩
    change m • x = 0 at hx
    change n • y = 0 at hy
    have ex := split x
    have ey := split y
    rw [mul_smul r, hx, smul_zero, add_zero] at ex
    rw [mul_smul s, hy, smul_zero, zero_add] at ey
    change (x,y) = ((s*n) • (x+y), (r*m) • (x+y))
    rw [smul_add, smul_add, ex, ey, mul_smul s, hy, mul_smul r, hx,
      smul_zero, smul_zero, add_zero, zero_add]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Hours
