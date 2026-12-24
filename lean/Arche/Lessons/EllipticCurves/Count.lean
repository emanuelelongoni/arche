import Mathlib

namespace Arche.Lessons.EllipticCurves.Count

variable {p : ℕ} [Fact p.Prime]

abbrev Points (c : ZMod p) :=
  Σ x : ZMod p, {y : ZMod p // y^2 = x^3 - c*x}

/-- nt.elliptic.count.proof. Pair the fibres by negation and append infinity. -/
theorem count (hp : p % 4 = 3) (c : ZMod p) (_hc : c ≠ 0) :
    Fintype.card (Points c) = p ∧ Fintype.card (Option (Points c)) = p+1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have minus : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff,
      ZMod.card]
    exact not_not.mpr hp
  let r (a : ZMod p) : ℤ := Fintype.card {y : ZMod p // y^2 = a}
  have roots (a : ZMod p) : r a = quadraticChar (ZMod p) a + 1 := by
    simpa [r, Fintype.card_subtype, Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hchar a
  have zero : r 0 = 1 := by simp [roots]
  let f (x : ZMod p) := x^3 - c*x
  have pair (x : ZMod p) : r (f x) + r (f (-x)) = 2 := by
    have odd : f (-x) = -f x := by unfold f; ring
    rw [odd]
    by_cases h : f x = 0
    · norm_num [h, zero]
    rw [roots, roots, ← neg_one_mul (f x), map_mul, minus]
    ring
  -- Sum each pair twice, including two copies of the singleton over zero.
  have twice := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
  rw [Finset.sum_add_distrib, show (∑ x, r (f (-x))) = ∑ x, r (f x) from
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => r (f x))] at twice
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at twice
  have total : Fintype.card (Points c) = p := by
    unfold Points
    rw [Fintype.card_sigma]
    have h : ∑ x, r (f x) = (p : ℤ) := by linarith
    unfold r f at h
    exact_mod_cast h
  exact ⟨total, by rw [Fintype.card_option, total]⟩

end Arche.Lessons.EllipticCurves.Count
