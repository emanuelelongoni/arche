import Mathlib

namespace Arche.Lessons.Reciprocity.LeastNonresidue

variable {p n : ℕ} [Fact p.Prime]

private lemma cross (hn : 1 < n) (hlt : n < p) :
    ∃ m : ℕ, 0 < m ∧ (m-1)*n < p ∧ p < m*n := by
  have ex : ∃ m : ℕ, p ≤ m*n := ⟨p, Nat.le_mul_of_pos_right _ (by omega)⟩
  let m := Nat.find ex
  have h : p ≤ m*n := Nat.find_spec ex
  have pos : 0 < m := by
    by_contra! hz
    rw [show m = 0 by omega, zero_mul] at h
    omega
  have prev : (m-1)*n < p := lt_of_not_ge (Nat.find_min ex (show m-1 < m by omega))
  refine ⟨m, pos, prev, h.lt_of_ne ?_⟩
  intro he
  have := (Nat.dvd_prime (Fact.out : p.Prime)).mp
    (show n ∣ p from he.symm ▸ dvd_mul_left n m)
  omega

/-- nt.reciprocity.least-nonresidue.proof -/
theorem least (hp : Odd p)
    (hn : IsLeast {k : ℕ | 0 < k ∧ legendreSym p k = -1} n) :
    (n : ℝ) < 1 + Real.sqrt p := by
  obtain ⟨pos, neg⟩ := hn.1
  have lo : 1 < n := by
    by_contra! h
    simp [show n = 1 by omega, legendreSym.at_one] at neg
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ringChar.eq (ZMod p) p]; rw [Nat.odd_iff] at hp; omega)
  have hi : n < p := by
    refine lt_of_le_of_lt (hn.2 ?_) x.val_lt
    refine ⟨ZMod.val_pos.mpr ?_, (legendreSym.eq_neg_one_iff' p).2 ?_⟩
    · rintro rfl
      exact hx (by simp)
    · simpa using hx
  -- Step 1
  obtain ⟨m, hm, prev, next⟩ := cross lo hi
  -- Step 2
  let r := m*n-p
  have small : r < n := by
    rw [Nat.sub_mul, one_mul] at prev
    unfold r
    omega
  have rp : 0 < r := Nat.sub_pos_of_lt next
  have nz : ((r : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt rp (small.trans hi)
  have res : legendreSym p r = 1 :=
    (legendreSym.eq_one_or_neg_one p nz).resolve_right fun h =>
      small.not_ge (hn.2 ⟨rp,h⟩)
  have prod : legendreSym p m * legendreSym p n = 1 := by
    rw [← legendreSym.mul, ← Int.natCast_mul, show m*n = r+p from
      (Nat.sub_add_cancel next.le).symm, Int.natCast_add]
    simpa [legendreSym] using res
  rw [neg, mul_neg_one] at prod
  have nm : n ≤ m := hn.2 ⟨hm, by linarith⟩
  -- Step 3
  have bound : (n-1)^2 < p := calc
    _ < (n-1)*n := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ ≤ (m-1)*n := Nat.mul_le_mul_right _ (by omega)
    _ < p := prev
  have realBound : ((n : ℝ)-1)^2 < p := by
    have h : ((↑(n-1) : ℝ))^2 < p := by exact_mod_cast bound
    rwa [Nat.cast_sub lo.le, Nat.cast_one] at h
  linarith [Real.lt_sqrt_of_sq_lt realBound]

end Arche.Lessons.Reciprocity.LeastNonresidue
