import Arche.Lessons.Next.N1Gaussian.ResidueCount

namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Count
open Arche.Lessons.Next.N1Gaussian Shared ResidueCount

/-- In the basis 1, √(-k), the index is the positive norm. -/
lemma count (k x y : ℤ) (n : ℕ) (hk : 0 < k)
    (hn : x^2 + k*y^2 = n) (hp : 0 < n) :
    Nat.card (R 0 k ⧸ Ideal.span {(⟨x,y⟩ : R 0 k)}) = n := by
  have h : (0:ℤ)^2 < 4*k := by norm_num; omega
  have hN : QuadraticAlgebra.norm (⟨x,y⟩ : R 0 k) = n := by
    simpa [Shared.norm_mk] using hn
  have hz : (⟨x,y⟩ : R 0 k) ≠ 0 := by
    intro he
    rw [he,QuadraticAlgebra.norm_zero] at hN
    omega
  rw [← c_eq_card]
  exact_mod_cast (c_eq_norm h hz).trans hN

theorem classes_by_norm :
    Nat.card (Gauss ⧸ Ideal.span {(⟨2,2⟩ : Gauss)}) = 8 ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨0,7⟩ : Gauss)}) = 49 ∧
    Nat.card (R 0 2 ⧸ Ideal.span {(⟨3,1⟩ : R 0 2)}) = 11 ∧
    Nat.card (R 0 5 ⧸ Ideal.span {(⟨0,1⟩ : R 0 5)}) = 5 :=
  ⟨count 1 2 2 8 (by decide) (by decide) (by decide),
   count 1 0 7 49 (by decide) (by decide) (by decide),
   count 2 3 1 11 (by decide) (by decide) (by decide),
   count 5 0 1 5 (by decide) (by decide) (by decide)⟩

theorem howOftenCounts :
    Nat.card (Gauss ⧸ Ideal.span {(⟨3,4⟩ : Gauss)}) = 25 ∧
    Nat.card (Gauss ⧸ Ideal.span {(5 : Gauss)}) = 25 ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨2,2⟩ : Gauss)}) = 8 ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨6,3⟩ : Gauss)}) = 45 :=
  ⟨examples.2.2.1,examples.2.1,classes_by_norm.1,
    count 1 6 3 45 (by decide) (by decide) (by decide)⟩

end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Count
