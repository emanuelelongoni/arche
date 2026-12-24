import Mathlib

namespace Arche.Lessons.SumsOfSquares.Thue

/-- nt.squares.thue.proof. Congruence is expressed in ZMod n. -/
theorem thue (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (x : ZMod n) = a * (y : ZMod n) ∧
      x^2 ≤ n ∧ y^2 ≤ n := by
  let : NeZero n := ⟨by omega⟩
  let k := n.sqrt
  let f : Fin (k+1) × Fin (k+1) → ZMod n :=
    fun z => (z.1.val : ZMod n) - a * (z.2.val : ZMod n)
  -- Step 1. Count pairs and collide their residues.
  have count : Fintype.card (ZMod n) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    simpa [ZMod.card, k] using Nat.lt_succ_sqrt n
  obtain ⟨⟨i,j⟩, ⟨r,s⟩, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f count
  -- Step 2. Bound each difference by the side of the square.
  have bound (u v : Fin (k+1)) : ((u.val : ℤ) - v.val)^2 ≤ n := by
    have hk : (k : ℤ)*k ≤ n := by exact_mod_cast Nat.sqrt_le n
    nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - (u.val - (v.val : ℤ)) by omega)
      (show 0 ≤ (k : ℤ) + (u.val - (v.val : ℤ)) by omega)]
  refine ⟨i.val - (r.val : ℤ), j.val - (s.val : ℤ), ?_, ?_, bound i r, bound j s⟩
  · by_contra! h
    exact ne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · dsimp [f] at eq
    push_cast
    linear_combination eq

private lemma strictBound {p : ℕ} (hp : p.Prime) {x : ℤ} (h : x^2 ≤ p) : x^2 < p := by
  refine lt_of_le_of_ne h fun e => ?_
  have he : p = x.natAbs * x.natAbs := by
    simpa [sq, Int.natAbs_mul] using congrArg Int.natAbs e.symm
  have hu := hp.isUnit_or_isUnit he
  simp only [Nat.isUnit_iff, or_self] at hu
  rw [hu, one_mul] at he
  exact hp.ne_one he

private lemma small {p : ℕ} (hp : p.Prime) (n : ℤ) (hn : 1 ≤ n)
    (root : IsSquare (-(n : ZMod p))) :
    ∃ x y k : ℤ, 1 ≤ k ∧ k ≤ n ∧ x^2+n*y^2 = k*p := by
  obtain ⟨a, ha⟩ := root
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x,y,hne,hxy,hx,hy⟩ := thue p hp.pos a.val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hxy
  have hd : (p : ℤ) ∣ x^2+n*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hxy, mul_pow, sq a, ← ha]
    ring
  have bx := strictBound hp hx
  have by' := strictBound hp hy
  have pos : 0 < x^2+n*y^2 := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have upper : x^2+n*y^2 < (n+1)*p := by nlinarith
  obtain ⟨k,hk⟩ := hd
  have pp := hp.pos
  refine ⟨x,y,k,?_,?_,hk.trans (mul_comm _ _)⟩
  · by_contra! h
    nlinarith [show k ≤ 0 by omega]
  · by_contra! h
    nlinarith [show n+1 ≤ k by omega]

private lemma squareFour (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  have h : x^2 % 4 = (x%4)^2 % 4 := Int.ModEq.pow 2 (show x ≡ x%4 [ZMOD 4] by simp [Int.ModEq])
  have : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases this with e|e|e|e <;> rw [e] at h <;> norm_num at h <;> omega

private lemma necessary {p : ℕ} (odd : p%2 = 1)
    (h : ∃ x y : ℤ, (p : ℤ) = x^2+y^2) : p%4 = 1 := by
  obtain ⟨x,y,e⟩ := h
  have := squareFour x
  have := squareFour y
  omega

/-- ring.gauss.fermat.proof-small-pair. -/
theorem fermat (p : ℕ) (hp : p.Prime) (odd : p%2 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x^2+y^2) ↔ p%4 = 1 := by
  refine ⟨necessary odd, fun h => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  have root : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨x,y,k,lo,hi,e⟩ := small hp 1 le_rfl (by simpa using root)
  have only : k = 1 := by omega
  exact ⟨x,y,by simpa [only] using e.symm⟩

end Arche.Lessons.SumsOfSquares.Thue
