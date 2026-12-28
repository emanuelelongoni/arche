import Arche.Lessons.Next.N1Shape.Fibre

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Gaussian

open Arche.Lessons.Next.N1Shape.Fibre Arche.Lessons.Next.N1Gaussian

/-- The count also asserts finiteness, including for the generic point. -/
def Count (P : Ideal ℤ) (n : ℕ) : Prop :=
  Finite (fibre incl P) ∧ Nat.card (fibre incl P) = n

private theorem count {P : Ideal ℤ} {n : ℕ} (hn : n ≠ 0)
    (h : Nat.card (fibre incl P) = n) : Count P n :=
  ⟨Nat.finite_of_card_ne_zero (h.symm ▸ hn), h⟩

private theorem over_zero (Q : fibre incl ⊥) : Q.val.asIdeal = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have h : z.norm ∈ Q.val.asIdeal.comap incl := by
    change (z.norm : GaussianInt) ∈ Q.val.asIdeal
    rw [Zsqrtd.norm_eq_mul_conj]
    exact Q.val.asIdeal.mul_mem_right (star z) hz
  rw [show Q.val.asIdeal.comap incl = ⊥ from Q.property, Ideal.mem_bot] at h
  exact GaussianInt.norm_eq_zero.mp h

theorem gaussian_points :
    Count (Ideal.span {2}) 1 ∧ Count (Ideal.span {7}) 1 ∧
    Count (Ideal.span {13}) 2 ∧ Count ⊥ 1 := by
  refine ⟨count one_ne_zero ((card_fibre Nat.prime_two).trans card_two),
    count one_ne_zero ?_, count (by decide) ?_, count one_ne_zero ?_⟩
  · let : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply (card_fibre (p := 7) (by decide)).trans
    let hF := Worlds.isField (p := 7) (by decide)
    let : Nontrivial (Worlds.R 7) := hF.nontrivial
    have unique (Q : PrimeSpectrum (Worlds.R 7)) : Q.asIdeal = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      by_contra hn
      obtain ⟨y, hy⟩ := hF.mul_inv_cancel (show x ≠ 0 from hn)
      exact Q.isPrime.one_notMem (hy ▸ Q.asIdeal.mul_mem_right y hx)
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q =>
      PrimeSpectrum.ext ((unique P).trans (unique Q).symm)⟩, inferInstance⟩
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    apply (card_fibre (p := 13) (by decide)).trans
    obtain ⟨e, -⟩ := Worlds.splits (p := 13) (by decide) 5 (by decide)
    exact (Nat.card_congr (PrimeSpectrum.comapEquiv e).toEquiv).trans card_product
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun P Q => Subtype.ext (PrimeSpectrum.ext
      ((over_zero P).trans (over_zero Q).symm))⟩, ⟨⟨⟨⊥, inferInstance⟩, ?_⟩⟩⟩
    change Ideal.comap incl (⊥ : Ideal GaussianInt) = ⊥
    ext z
    simp [incl]

end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Gaussian
