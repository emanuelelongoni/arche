import Mathlib

namespace Arche.Lessons.SumsOfSquares.Forms

/-- nt.squares.thue.proof. Congruence is expressed in ZMod n. -/
private theorem thue (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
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

private lemma eight (x : ℤ) :
    (x%2 = 0 ∧ x^2%4 = 0) ∨ (x%2 = 1 ∧ x^2%8 = 1) := by
  have h : x^2%8 = (x%8)^2%8 := Int.ModEq.pow 2 (show x ≡ x%8 [ZMOD 8] by simp [Int.ModEq])
  generalize he : x%8 = r at *
  have l : 0 ≤ r := by omega
  have u : r < 8 := by omega
  interval_cases r <;> norm_num at h <;> omega

private lemma three (x : ℤ) : (x%3 = 0 ∧ x^2%3 = 0) ∨ (x%3 ≠ 0 ∧ x^2%3 = 1) := by
  have h : x^2%3 = (x%3)^2%3 := Int.ModEq.pow 2 (show x ≡ x%3 [ZMOD 3] by simp [Int.ModEq])
  generalize he : x%3 = r at *
  have l : 0 ≤ r := by omega
  have u : r < 3 := by omega
  interval_cases r <;> norm_num at h <;> omega

private lemma fromSymbol {p : ℕ} [Fact p.Prime] (n : ℤ)
    (h : legendreSym p (-n) = 1) : IsSquare (-(n : ZMod p)) := by
  rw [← Int.cast_neg]
  by_contra hn
  have := (legendreSym.eq_neg_one_iff p).mpr hn
  omega

/-- nt.squares.form-two.proof. -/
theorem formTwo (p : ℕ) (hp : p.Prime) (odd : p%2 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x^2+2*y^2) ↔ p%8 = 1 ∨ p%8 = 3 := by
  constructor
  · -- Step 1. Odd x contributes 1, and twice a square contributes 0 or 2.
    rintro ⟨x,y,e⟩
    have := eight x
    have := eight y
    omega
  intro h
  let : Fact p.Prime := ⟨hp⟩
  -- Step 2. Multiply the two supplementary symbols.
  have root : IsSquare (-((2 : ℤ) : ZMod p)) := by
    apply fromSymbol
    have ne : p ≠ 2 := by omega
    rw [show -(2:ℤ) = -1*2 by norm_num, legendreSym.mul, legendreSym.at_neg_one ne,
      legendreSym.at_two ne, ZMod.χ₈_nat_eq_if_mod_eight]
    rcases h with h|h
    · rw [ZMod.χ₄_nat_one_mod_four (show p%4 = 1 by omega), odd, h]
      norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (show p%4 = 3 by omega), odd, h]
      norm_num
  -- Step 3. The multiplier is 1 or 2.
  obtain ⟨x,y,k,l,u,e⟩ := small hp 2 (by decide) root
  -- Step 4. In the second case halve x and interchange coordinates.
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact ⟨x,y,by omega⟩
  have := eight x
  have ex : x = 2*(x/2) := by omega
  refine ⟨y,x/2,?_⟩
  rw [ex] at e
  linarith

private lemma minusThree {p : ℕ} [Fact p.Prime] (big : 3 < p) (h : p%3 = 1) :
    IsSquare (-((3 : ℤ) : ZMod p)) := by
  apply fromSymbol
  have hp : p.Prime := Fact.out
  have odd := hp.eq_two_or_odd
  have ne : p ≠ 2 := by omega
  have hp3 : (p : ZMod 3) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,h]
    rfl
  have sym : legendreSym 3 p = 1 := by
    apply (legendreSym.eq_one_iff' 3 (by rw [hp3]; exact one_ne_zero)).mpr
    rw [hp3]
    exact ⟨1, (one_mul _).symm⟩
  rw [show -(3:ℤ) = -1*(↑(3:ℕ) : ℤ) by norm_num, legendreSym.mul, legendreSym.at_neg_one ne]
  rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with r|r
  · rw [ZMod.χ₄_nat_one_mod_four r, ← legendreSym.quadratic_reciprocity_one_mod_four r
      (show 3 ≠ 2 by decide), sym, one_mul]
  · have eq := legendreSym.quadratic_reciprocity_three_mod_four r (show 3%4 = 3 by decide)
    rw [ZMod.χ₄_nat_three_mod_four r, neg_one_mul, ← eq, sym]

/-- nt.squares.form-three.proof. -/
theorem formThree (p : ℕ) (hp : p.Prime) (ne : p ≠ 3) :
    (∃ x y : ℤ, (p : ℤ) = x^2+3*y^2) ↔ p%3 = 1 := by
  constructor
  · -- Step 1. The zero residue would make 3 divide p.
    rintro ⟨x,y,e⟩
    have nd : ¬3 ∣ p := by rw [Nat.dvd_prime hp]; omega
    have := three x
    omega
  intro h
  let : Fact p.Prime := ⟨hp⟩
  -- Step 2. Reciprocity and the small pair.
  have big : 3 < p := by have := hp.two_le; omega
  obtain ⟨x,y,k,l,u,e⟩ := small hp 3 (by decide) (minusThree big h)
  -- Step 3. Rule out 2 modulo four and remove 3 by interchanging coordinates.
  have odd := hp.eq_two_or_odd
  have nk : k ≠ 2 := by
    intro hk
    rw [hk] at e
    have := eight x
    have := eight y
    omega
  rcases (show k = 3 ∨ k = 1 by omega) with rfl|rfl
  · have := three x
    have ex : x = 3*(x/3) := by omega
    refine ⟨y,x/3,?_⟩
    rw [ex] at e
    linarith
  · exact ⟨x,y,by omega⟩

/-- nt.squares.false-root-gives-form.witness. Both specific roots and the general bound. -/
theorem witness :
    (Nat.Prime 3 ∧ 3%2 = 1 ∧ ¬(3 : ℕ) ∣ 5) ∧
    (-5 : ZMod 3) = 1^2 ∧ (¬∃ x y : ℤ, 3 = x^2+5*y^2) ∧
    (Nat.Prime 7 ∧ 7%2 = 1 ∧ ¬(7 : ℕ) ∣ 5) ∧
    (-5 : ZMod 7) = 3^2 ∧ (¬∃ x y : ℤ, 7 = x^2+5*y^2) ∧
    (∀ (n : ℤ) (p : ℕ), 1 ≤ n → p.Prime → p%2 = 1 → IsSquare (-(n : ZMod p)) →
      ∃ x y k : ℤ, 1 ≤ k ∧ k ≤ n ∧ x^2+n*y^2 = k*p) ∧
    (1:ℤ)^2+5*1^2 = 2*3 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_,
    fun n _ hn hp _ root => small hp n hn root, by decide⟩
  · rintro ⟨x,y,e⟩
    have z : y = 0 := by nlinarith [sq_nonneg x]
    rw [z] at e
    have := eight x
    norm_num at e
    omega
  · rintro ⟨x,y,e⟩
    have b : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
    have cases : x^2 = 7 ∨ x^2 = 2 := by have := sq_nonneg y; omega
    have := eight x
    omega

end Arche.Lessons.SumsOfSquares.Forms
