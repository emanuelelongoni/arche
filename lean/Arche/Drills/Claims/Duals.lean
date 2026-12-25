import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the notes of the assignments in `library/inquiries/dual.yaml` assert. -/

namespace Arche.Drills.Claims.Duals

/-! ### A rectangle of lamps -/

section Lamps

variable {m n : ℕ}

/-- Two places in a row are the same or next to each other. -/
def Near (a b : ℕ) : Prop := a = b ∨ a + 1 = b ∨ b + 1 = a

instance (a b : ℕ) : Decidable (Near a b) := by unfold Near; infer_instance

/-- The button `p` switches the lamp `q`: it is the same lamp, or the neighbour on the left or right in the
same row, or the neighbour above or below in the same column. The first number is the row. -/
def Switches (p q : Fin m × Fin n) : Prop :=
  (p.1 = q.1 ∧ Near p.2 q.2) ∨
    (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1))

instance (p q : Fin m × Fin n) : Decidable (Switches p q) := by unfold Switches; infer_instance

/-- The table of the game over the field with two elements: a row for each lamp, a column for each button. -/
def lamps (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) (ZMod 2) :=
  Matrix.of fun q p => if Switches p q then 1 else 0

/-- The patterns that can be reached from "all off". A plan `x` says which buttons are pressed. -/
def reachable (m n : ℕ) : Set (Fin m × Fin n → ZMod 2) :=
  Set.range fun x => (lamps m n).mulVec x

/-- What the buttons of one row do to the lamps of that row. -/
def inRow (r : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun j => ∑ l : Fin n, if Near l j then r l else 0

/-- The chase down the rows, for a plan that switches nothing: `chase r 1 = r` is the first row, and each
row is forced by the two rows before it. -/
def chase (r : Fin n → ZMod 2) : ℕ → Fin n → ZMod 2
  | 0 => 0
  | 1 => r
  | k + 2 => inRow (chase r (k + 1)) + chase r k

/-- The rows of a plan, counted from `1`, with rows of zeros outside the rectangle. -/
def row (x : Fin m × Fin n → ZMod 2) : ℕ → Fin n → ZMod 2
  | 0 => 0
  | k + 1 => fun j => if h : k < m then x (⟨k, h⟩, j) else 0

/-- The effect of a plan on a lamp, by rows. -/
theorem lamps_apply (x : Fin m × Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    (lamps m n).mulVec x (i, j) = inRow (row x (i + 1)) j + row x i j + row x (i + 2) j := by
  have split : ∀ (k : Fin m) (l : Fin n), (if Switches (k, l) (i, j) then x (k, l) else 0) =
      (if k = i then (if Near l j then x (k, l) else 0) else 0) +
      (if l = j then (if (k : ℕ) + 1 = i then x (k, l) else 0) else 0) +
      (if l = j then (if (i : ℕ) + 1 = k then x (k, l) else 0) else 0) := by
    intro k l
    by_cases h1 : k = i
    · subst h1
      simp [Switches]
    · by_cases h2 : l = j
      · by_cases h3 : (k : ℕ) + 1 = i
        · have : ¬ (i : ℕ) + 1 = k := by omega
          simp [Switches, h1, h2, h3, this]
        · simp [Switches, h1, h2, h3]
      · simp [Switches, h1, h2]
  have up : ∑ k : Fin m, (if (k : ℕ) + 1 = i then x (k, j) else 0) = row x i j := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => simp [row]
    | succ i =>
      have hi' : i < m := by omega
      rw [Finset.sum_eq_single (⟨i, hi'⟩ : Fin m)]
      · simp [row, hi']
      · intro b _ hb
        have : (b : ℕ) ≠ i := fun e => hb (Fin.ext e)
        simp [this]
      · simp
  have down : ∑ k : Fin m, (if (i : ℕ) + 1 = k then x (k, j) else 0) = row x (i + 2) j := by
    by_cases hi : (i : ℕ) + 1 < m
    · rw [Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin m)]
      · simp [row, hi]
      · intro b _ hb
        have : (i : ℕ) + 1 ≠ b := fun e => hb (Fin.ext e.symm)
        simp [this]
      · simp
    · have : ∀ k : Fin m, (i : ℕ) + 1 ≠ k := fun k => by omega
      simp [row, hi, this]
  have h : (lamps m n).mulVec x (i, j) =
      ∑ k : Fin m, ∑ l : Fin n, if Switches (k, l) (i, j) then x (k, l) else 0 := by
    simp [lamps, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [h]
  simp only [split, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [up, down, inRow, row]

/-- A plan that switches nothing follows the chase, one row beyond the rectangle. -/
theorem row_eq_chase (x : Fin m × Fin n → ZMod 2) (h : (lamps m n).mulVec x = 0) (k : ℕ) :
    k ≤ m → row x k = chase (row x 1) k ∧ row x (k + 1) = chase (row x 1) (k + 1) := by
  induction k with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, funext fun j => ?_⟩
    have h3 := congrFun h (⟨k, hk⟩, j)
    rw [lamps_apply] at h3
    change row x (k + 2) j = inRow (chase (row x 1) (k + 1)) j + chase (row x 1) k j
    rw [← h1, ← h2]
    exact (CharTwo.add_eq_zero.1 h3).symm

/-- The plans that switch nothing correspond to the first rows for which the chase ends with a row of zeros
below the rectangle. -/
def silentPlans (m n : ℕ) : {x : Fin m × Fin n → ZMod 2 // (lamps m n).mulVec x = 0} ≃
    {r : Fin n → ZMod 2 // chase r (m + 1) = 0} where
  toFun x := ⟨row x.1 1, by
    rw [← (row_eq_chase x.1 x.2 m le_rfl).2]
    ext j
    simp [row]⟩
  invFun r := ⟨fun p => chase r.1 (p.1 + 1) p.2, by
    have key : ∀ k ≤ m + 1, row (fun p : Fin m × Fin n => chase r.1 (p.1 + 1) p.2) k =
        chase r.1 k := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        by_cases hm : k < m
        · simp [row, hm]
        · obtain rfl : k = m := by omega
          rw [r.2]
          ext j
          simp [row]
    ext ⟨i, j⟩
    rw [lamps_apply, key _ (by omega), key _ (by omega), key _ (by omega)]
    exact CharTwo.add_self_eq_zero (chase r.1 (i + 2) j)⟩
  left_inv x := by
    ext ⟨i, j⟩
    change chase (row x.1 1) (i + 1) j = _
    rw [← (row_eq_chase x.1 x.2 i i.2.le).2]
    simp [row]
  right_inv r := by
    ext j
    by_cases hm : 0 < m
    · simp [row, hm, chase]
    · obtain rfl : m = 0 := by omega
      have h : r.1 = 0 := r.2
      simp [row, h]

/-- Assignment `lamps`, the method of its second part, for every rectangle. The number of the patterns that
can be reached, times the number of first rows for which the chase ends with zeros, is the number of all
patterns. -/
theorem reachable_mul_chase (m n : ℕ) :
    Nat.card (reachable m n) * Nat.card {r : Fin n → ZMod 2 // chase r (m + 1) = 0} =
      2 ^ (m * n) := by
  let f := (lamps m n).mulVecLin.toAddMonoidHom
  have h1 : Nat.card (reachable m n) = Nat.card f.range := rfl
  have h2 : Nat.card {r : Fin n → ZMod 2 // chase r (m + 1) = 0} = Nat.card f.ker :=
    Nat.card_congr (silentPlans m n).symm
  rw [h1, h2, ← AddSubgroup.index_ker, AddSubgroup.index_mul_card]
  simp [Nat.card_eq_fintype_card]

/-- Assignment `lamps`, its note, first half. In a square of `3 × 3` lamps every pattern is reached by some
plan. -/
theorem three_by_three (y : Fin 3 × Fin 3 → ZMod 2) : ∃ x, (lamps 3 3).mulVec x = y := by
  have h0 : ∀ r : Fin 3 → ZMod 2, chase r 4 = 0 → r = 0 := by decide +kernel
  have hi : Function.Injective (lamps 3 3).mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h := (silentPlans 3 3).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨0, Matrix.mulVec_zero _⟩)
      (Subtype.ext ((h0 _ (silentPlans 3 3 _).2).trans (h0 _ (silentPlans 3 3 _).2).symm))
    exact congrArg Subtype.val h
  exact LinearMap.surjective_of_injective hi y

/-- Assignment `lamps`, its note, second half. In a square of `5 × 5` lamps exactly `2 ^ 23` patterns can be
reached, and this is a quarter of all patterns. -/
theorem five_by_five :
    Nat.card (reachable 5 5) = 2 ^ 23 ∧
      4 * Nat.card (reachable 5 5) = Nat.card (Fin 5 × Fin 5 → ZMod 2) := by
  have h4 : Fintype.card {r : Fin 5 → ZMod 2 // chase r 6 = 0} = 4 := by decide +kernel
  have h := reachable_mul_chase 5 5
  rw [Nat.card_eq_fintype_card (α := {r : Fin 5 → ZMod 2 // _}), h4] at h
  have h' : Nat.card (reachable 5 5) = 2 ^ 23 := by omega
  refine ⟨h', ?_⟩
  rw [h', Nat.card_eq_fintype_card]
  simp

end Lamps

/-! ### Measuring at the best places -/

/-- The rule of the note: the values at `1/2 - 1/(2√3)` and `1/2 + 1/(2√3)`, each with the weight `1/2`. -/
noncomputable def rule (f : ℝ → ℝ) : ℝ :=
  1 / 2 * f (1 / 2 - 1 / (2 * √3)) + 1 / 2 * f (1 / 2 + 1 / (2 * √3))

/-- Assignment `heights`, its note. The rule gives the integral from `0` to `1` for every real polynomial of
degree at most `3`, and not for `x ^ 4`. -/
theorem two_places :
    (∀ p : Polynomial ℝ, p.natDegree ≤ 3 →
      rule (fun x => p.eval x) = ∫ x in (0 : ℝ)..1, p.eval x) ∧
    rule (fun x => x ^ 4) ≠ ∫ x in (0 : ℝ)..1, x ^ 4 := by
  obtain ⟨s, hs, h2⟩ : ∃ s : ℝ, 1 / (2 * √3) = s ∧ s ^ 2 = 1 / 12 := by
    refine ⟨_, rfl, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨fun p hp => ?_, ?_⟩
  · have hi : ∀ (c : ℝ) (k : ℕ), IntervalIntegrable (fun x : ℝ => c * x ^ k)
        MeasureTheory.volume 0 1 := fun c k => (by fun_prop : Continuous _).intervalIntegrable _ _
    have he : ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range 4, p.coeff k * x ^ k := fun x =>
      Polynomial.eval_eq_sum_range' (by omega) x
    simp only [rule, hs, he]
    rw [intervalIntegral.integral_finsetSum fun k _ => hi _ k]
    simp only [intervalIntegral.integral_const_mul, integral_pow, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
    linear_combination (p.coeff 2 + 3 / 2 * p.coeff 3) * h2
  · rw [integral_pow, rule, hs]
    intro h
    have : s ^ 4 = 1 / 144 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, h2]; norm_num
    norm_num at h
    nlinarith

/-! ### Measuring groups -/

/-- Assignment `groups`, its note. The additive group `ZMod 2 × ZMod 4` has exactly `8` homomorphisms to the
multiplicative group of the complex numbers other than `0`, and only the zero homomorphism to the
integers. -/
theorem two_times_four :
    Nat.card (Multiplicative (ZMod 2 × ZMod 4) →* ℂˣ) = 8 ∧
      ∀ f : ZMod 2 × ZMod 4 →+ ℤ, f = 0 := by
  constructor
  · rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    simp [Nat.card_eq_fintype_card]
  · intro f
    ext x
    have h4 : ∀ x : ZMod 2 × ZMod 4, 4 • x = 0 := by decide
    have h := congrArg f (h4 x)
    rw [map_nsmul, map_zero] at h
    simpa using h

end Arche.Drills.Claims.Duals
