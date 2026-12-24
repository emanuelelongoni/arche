import Arche.Lessons.EllipticCurves.Hasse

namespace Arche.Lessons.EllipticCurves.HasseSeven
open WeierstrassCurve Affine TwoTorsion FrobeniusConjugation Hasse

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `2√7 = 5.29…`. -/
lemma root : (5.29:ℝ) < 2*√7 ∧ 2*√7 < (5.30:ℝ) := by
  have h : √(7:ℝ)^2 = 7 := Real.sq_sqrt (by norm_num)
  have p : 0 ≤ √(7:ℝ) := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- By Hasse's bound every elliptic curve modulo 7 has from 3 to 13 points. -/
lemma range (a b : ZMod 7) (disc : 4*a^3+27*b^2 ≠ 0) : 3 ≤ count a b ∧ count a b ≤ 13 := by
  have h := hasse (F := ZMod 7) (by rw [ZMod.card]; decide) disc
  rw [ZMod.card,abs_le] at h
  push_cast at h
  have r := root.2
  have l : (2:ℝ) < count a b := by linarith [h.1]
  have u : (count a b:ℝ) < 14 := by linarith [h.2]
  have l' : 2 < count a b := by exact_mod_cast l
  have u' : count a b < 14 := by exact_mod_cast u
  omega

/-- The squares and the cubes modulo 7. -/
lemma powers : (∀ u : ZMod 7, (∃ y, y^2 = u) ↔ u ∈ ({0,1,2,4} : Finset (ZMod 7))) ∧
    (∀ x : ZMod 7, (x^3 = 0 ↔ x = 0) ∧ (x^3 = 1 ↔ x ∈ ({1,2,4} : Finset (ZMod 7))) ∧
      (x^3 = -1 ↔ x ∈ ({3,5,6} : Finset (ZMod 7)))) := by decide

/-- The table: the number of points over `x`, row by row. -/
lemma table (x : ZMod 7) :
    (Fintype.card {y : ZMod 7 // y^2 = x^3+0*x+3} =
      if x = 0 then 0 else if x^3 = 1 then 2 else 2) ∧
    (Fintype.card {y : ZMod 7 // y^2 = x^3+0*x+4} =
      if x = 0 then 2 else if x^3 = 1 then 0 else 0) := by
  revert x; decide

/-- The sum of each row, with `O`. -/
lemma counts : count (0:ZMod 7) 3 = 13 ∧ count (0:ZMod 7) 4 = 3 := by
  have sum (b : ZMod 7) : count 0 b =
      ∑ x : ZMod 7, Fintype.card {y : ZMod 7 // y^2 = x^3+0*x+b}+1 := by
    unfold count
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun x y : ZMod 7 => y^2 = x^3+0*x+b)),Nat.card_eq_fintype_card,Fintype.card_sigma]
  rw [sum,sum,Finset.sum_congr rfl fun x _ => (table x).1,
    Finset.sum_congr rfl fun x _ => (table x).2]
  decide

lemma elliptic : 4*(0:ZMod 7)^3+27*3^2 ≠ 0 ∧ 4*(0:ZMod 7)^3+27*4^2 ≠ 0 := by decide

lemma two : (2:ZMod 7) ≠ 0 := by decide

/-- A group of prime order is cyclic and every element except `O` generates it. -/
lemma generated {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime] (h : Nat.card G = p) :
    IsAddCyclic G ∧ ∀ P : G, P ≠ 0 → AddSubgroup.zmultiples P = ⊤ :=
  ⟨isAddCyclic_of_prime_card h,fun _ n => zmultiples_eq_top_of_prime_card h n⟩

lemma orders : Nat.card (E (0:ZMod 7) 3).Point = 13 ∧ Nat.card (E (0:ZMod 7) 4).Point = 3 :=
  ⟨(countPoints two elliptic.1).trans counts.1,(countPoints two elliptic.2).trans counts.2⟩

/-- The three points of `y² = x³+4`, and the double of `(0,2)`. -/
lemma threePoints : ∃ (H : (E (0:ZMod 7) 4).Nonsingular 0 2)
      (H' : (E (0:ZMod 7) 4).Nonsingular 0 (-2)),
    (∀ P : (E (0:ZMod 7) 4).Point, P = 0 ∨ P = .some 0 2 H ∨ P = .some 0 (-2) H') ∧
    2 • Point.some 0 2 H = Point.some 0 (-2) H' := by
  have H : (E (0:ZMod 7) 4).Nonsingular 0 2 := smooth two elliptic.2 (by decide)
  have H' : (E (0:ZMod 7) 4).Nonsingular 0 (-2) := smooth two elliptic.2 (by decide)
  have sol : ∀ x y : ZMod 7, y^2 = x^3+0*x+4 → x = 0 ∧ (y = 2 ∨ y = -2) := by decide
  have all (P : (E (0:ZMod 7) 4).Point) :
      P = 0 ∨ P = .some 0 2 H ∨ P = .some 0 (-2) H' := by
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      obtain ⟨rfl,rfl|rfl⟩ := sol x y (eqn.mp h.1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  refine ⟨H,H',all,?_⟩
  -- The double is neither `O` nor the point itself, since the order of the group is 3.
  have three : 3 • Point.some 0 2 H = 0 := by
    have := card_nsmul_eq_zero' (x := Point.some 0 2 H)
    rwa [orders.2] at this
  rcases all (2 • Point.some 0 2 H) with h|h|h
  · rw [succ_nsmul,h,zero_add] at three
    exact (Point.some_ne_zero H three).elim
  · rw [two_nsmul,add_eq_left] at h
    exact (Point.some_ne_zero H h).elim
  · exact h

/-- The tangent at `(0,2)` has the slope `0`, so it is `y = 2`, and it meets the curve
only there. -/
lemma tangent : (3*(0:ZMod 7)^2+0)/(2*2) = 0 ∧
    ∀ x : ZMod 7, 2^2 = x^3+0*x+4 ↔ x = 0 := by
  refine ⟨by simp,fun x => ?_⟩
  have : (2:ZMod 7)^2 = x^3+0*x+4 ↔ x^3 = 0 := by
    constructor <;> intro h <;> linear_combination -h
  rw [this,(powers.2 x).1]

/-- nt.elliptic.eg-hasse-seven. The bound, the two counts, the groups and the tangent.
The squares and cubes are in `powers`, and the entries of the table in `table`. -/
theorem hasseSeven :
    ((5.29:ℝ) < 2*√7 ∧ 2*√7 < (5.30:ℝ)) ∧
    (∀ a b : ZMod 7, 4*a^3+27*b^2 ≠ 0 → 3 ≤ count a b ∧ count a b ≤ 13) ∧
    (4*(0:ZMod 7)^3+27*3^2 ≠ 0 ∧ 4*(0:ZMod 7)^3+27*4^2 ≠ 0) ∧
    (count (0:ZMod 7) 3 = 13 ∧ count (0:ZMod 7) 4 = 3) ∧
    (Nat.card (E (0:ZMod 7) 3).Point = 13 ∧ IsAddCyclic (E (0:ZMod 7) 3).Point ∧
      ∀ P : (E (0:ZMod 7) 3).Point, P ≠ 0 → AddSubgroup.zmultiples P = ⊤) ∧
    (Nat.card (E (0:ZMod 7) 4).Point = 3 ∧ IsAddCyclic (E (0:ZMod 7) 4).Point ∧
      ∀ P : (E (0:ZMod 7) 4).Point, P ≠ 0 → AddSubgroup.zmultiples P = ⊤) ∧
    (∃ (H : (E (0:ZMod 7) 4).Nonsingular 0 2) (H' : (E (0:ZMod 7) 4).Nonsingular 0 (-2)),
      (∀ P : (E (0:ZMod 7) 4).Point, P = 0 ∨ P = .some 0 2 H ∨ P = .some 0 (-2) H') ∧
      2 • Point.some 0 2 H = Point.some 0 (-2) H') ∧
    ((3*(0:ZMod 7)^2+0)/(2*2) = 0 ∧ ∀ x : ZMod 7, 2^2 = x^3+0*x+4 ↔ x = 0) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact ⟨root,range,elliptic,counts,⟨orders.1,generated orders.1⟩,
    ⟨orders.2,generated orders.2⟩,threePoints,tangent⟩

end Arche.Lessons.EllipticCurves.HasseSeven
