import Mathlib

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Lines
open MeasureTheory Set Real
noncomputable section

/-- Lines in order from the corner tip through the centre to the face tip,
then the edge tip. Rows correspond to edges, faces, corners. -/
abbrev Row := Fin 8 → ℕ

def n : Fin 3 → ℕ := ![2, 3, 5]
def degree (i : Fin 3) : ℕ := 60 / n i

/-- The order formula of three-chains (c), using one simple zero
on the specified orbit and multiplicity zero elsewhere. -/
def arm (i j : Fin 3) (m : ℕ) : ℕ :=
  let e := if i = j then 1 else 0
  e + m * (degree i - 2 * e) / (2 * n j)

def row (i : Fin 3) : Row :=
  ![arm i 2 1, arm i 2 2, arm i 2 3, arm i 2 4, degree i / 2,
    arm i 1 2, arm i 1 1, arm i 0 1]

def neighbours (v : Row) : Row :=
  ![v 1, v 0 + v 2, v 1 + v 3, v 2 + v 4, v 3 + v 5 + v 7, v 4 + v 6, v 5, v 4]

def tip : Fin 3 → Fin 8 := ![7, 6, 0]

def powersAt (k : Fin 8) : ℕ × ℕ × ℕ :=
  (2 * row 0 k, 3 * row 1 k, 5 * row 2 k)

def twiceMin (x y z : ℕ) : Prop :=
  (x = y ∧ x ≤ z) ∨ (x = z ∧ x ≤ y) ∨ (y = z ∧ y ≤ x)

theorem cancellation {A : Type*} [CommRing A] (ord : A → ℕ)
    (add : ∀ a b, a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b))
    (neg : ∀ a, ord (-a) = ord a)
    (a b c : A) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a+b+c = 0) :
    twiceMin (ord a) (ord b) (ord c) := by
  have bound (x y z : A) (hz : z ≠ 0) (e : x + y = -z) : min (ord x) (ord y) ≤ ord z := by
    have t := add x y (by rw [e]; exact neg_ne_zero.mpr hz)
    rwa [e, neg] at t
  have h₁ := bound a b c hc (by linear_combination h)
  have h₂ := bound b c a ha (by linear_combination h)
  have h₃ := bound c a b hb (by linear_combination h)
  unfold twiceMin
  omega

/-- Contact totals supplied by balance, with no subtraction in ℕ. -/
def Balanced (s : Fin 3 → Row) : Prop :=
  ∀ i k, 2 * row i k = neighbours (row i) k + s i k

def extended : Fin 9 → ℕ := Fin.cons 1 (row 2)

def Table : Prop :=
    (∀ i, degree i = ![30,20,12] i) ∧
    (∀ i j, ∀ m : Fin 6, 1 ≤ m.val → m.val ≤ n j →
      2 * n j * arm i j m.val =
        m.val * degree i + 2 * (n j - m.val) * (if i = j then 1 else 0)) ∧
    (∀ k, row 0 k = ![3,6,9,12,15,10,5,8] k) ∧
    (∀ k, row 1 k = ![2,4,6,8,10,7,4,5] k) ∧
    (∀ k, row 2 k = ![2,3,4,5,6,4,2,3] k) ∧
    (∀ k, twiceMin (2 * row 0 k) (3 * row 1 k) (5 * row 2 k)) ∧
    powersAt 7 = (16,15,15) ∧ powersAt 6 = (10,12,10) ∧ powersAt 0 = (6,6,10) ∧
    (∀ i k, 2 * row i k = neighbours (row i) k + if k = tip i then 1 else 0) ∧
    (∀ s, Balanced s → ∀ i k, s i k = if k = tip i then 1 else 0)

set_option maxRecDepth 4000 in
theorem table : Table := by
  unfold Table
  have hs : ∀ i k, 2 * row i k = neighbours (row i) k + if k = tip i then 1 else 0 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hs, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · unfold twiceMin
    decide
  · exact fun s h i k => Nat.add_left_cancel ((h i k).symm.trans (hs i k))

/-- Apply the degree-preserving bijection of McKay-net (b). -/
theorem characters {χ : Type*} [Fintype χ] (dim : χ → ℕ)
    (e : Fin 9 ≃ χ) (h : ∀ k, dim (e k) = extended k) :
    Fintype.card χ = 9 ∧ (∀ k, dim (e k) = ![1,2,3,4,5,6,4,2,3] k) ∧
    ∑ x, dim x ^ 2 = 120 := by
  refine ⟨by rw [← Fintype.card_congr e, Fintype.card_fin], ?_, ?_⟩
  · intro k
    rw [h]
    fin_cases k <;> rfl
  · rw [← Equiv.sum_comp e]
    simp only [h]
    norm_num [Fin.sum_univ_succ, extended, row, arm, degree, n]

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Lines
