import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Roman I 4.11, 4.9 and two original returns. Column vectors throughout. -/

namespace Arche.QuarterTurn

open Matrix Polynomial

noncomputable section

abbrev Plane (K : Type*) := Fin 2 → K
abbrev Two (K : Type*) := Matrix (Fin 2) (Fin 2) K

def turn (K : Type*) [Field K] : Two K := !![0, 1; -1, 0]

variable {K : Type*} [Field K]

theorem tick (v : Plane K) : turn K *ᵥ v = ![v 1, -v 0] := by
  ext j
  fin_cases j <;> simp [turn, mulVec, dotProduct, Fin.sum_univ_two]

/-- Every old input produces its old output embedded in the larger plane. -/
theorem extendTick (v : Plane ℝ) :
    (fun j => ((turn ℝ *ᵥ v) j : ℂ)) = turn ℂ *ᵥ (fun j => (v j : ℂ)) := by
  rw [tick, tick]
  funext j
  fin_cases j <;> simp

/-- Eliminate y. Account for the forbidden zero arrow before cancelling x. -/
theorem slots (r : K) (v : Plane K) :
    (v ≠ 0 ∧ turn K *ᵥ v = r • v) ↔
      r ^ 2 + 1 = 0 ∧ v 0 ≠ 0 ∧ v 1 = r * v 0 := by
  rw [tick]
  constructor
  · rintro ⟨hne, hv⟩
    have first : v 1 = r * v 0 := congrFun hv 0
    have second : -v 0 = r * v 1 := congrFun hv 1
    have live : v 0 ≠ 0 := by
      intro hx
      apply hne
      funext j
      fin_cases j
      · exact hx
      · exact first.trans (by simp [hx])
    refine ⟨?_, live, first⟩
    rw [first] at second
    have h : (r ^ 2 + 1) * v 0 = 0 := by
      rw [add_mul, one_mul, sq, mul_assoc, ← second, neg_add_cancel]
    exact (mul_eq_zero.mp h).resolve_right live
  · rintro ⟨root, live, first⟩
    refine ⟨fun h => live (congrFun h 0), ?_⟩
    funext j
    fin_cases j
    · exact first
    · change -v 0 = r * v 1
      rw [first, ← mul_assoc, ← sq, eq_neg_of_add_eq_zero_left root, neg_one_mul]

theorem noReal (r : ℝ) : ¬ ∃ v : Plane ℝ, v ≠ 0 ∧ turn ℝ *ᵥ v = r • v := by
  rintro ⟨v, h⟩
  have root := ((slots r v).mp h).1
  linarith [sq_nonneg r]

theorem factor (z : ℂ) : z ^ 2 + 1 = 0 ↔ z = Complex.I ∨ z = -Complex.I := by
  have split : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by
    rw [mul_comm (z - Complex.I), ← sq_sub_sq, Complex.I_sq, sub_neg_eq_add]
  rw [split, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem allComplex (z : ℂ) (v : Plane ℂ) :
    (v ≠ 0 ∧ turn ℂ *ᵥ v = z • v) ↔
      (z = Complex.I ∨ z = -Complex.I) ∧ v 0 ≠ 0 ∧ v 1 = z * v 0 := by
  rw [slots, factor]

theorem multiple (z x : ℂ) : ![x, z * x] = x • ![1, z] := by
  funext j
  fin_cases j <;> simp [mul_comm]

theorem both (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    ![1, z] ≠ (0 : Plane ℂ) ∧ turn ℂ *ᵥ ![1, z] = z • ![1, z] :=
  (allComplex _ _).mpr ⟨hz, one_ne_zero, (mul_one z).symm⟩

theorem fieldSpectra :
    (∀ r : ℝ, ¬ ∃ v : Plane ℝ, v ≠ 0 ∧ turn ℝ *ᵥ v = r • v) ∧
    ∀ z : ℂ, (∃ v : Plane ℂ, v ≠ 0 ∧ turn ℂ *ᵥ v = z • v) ↔
      z = Complex.I ∨ z = -Complex.I := by
  refine ⟨noReal, fun z => ⟨?_, fun h => ⟨_, both z h⟩⟩⟩
  rintro ⟨v, h⟩
  exact ((allComplex z v).mp h).1

/-- On taking real and imaginary parts, the i-equation interchanges two real arrows. -/
theorem compareParts (v : Plane ℂ) (h : turn ℂ *ᵥ v = Complex.I • v) :
    turn ℝ *ᵥ (fun j => (v j).re) = -(fun j => (v j).im) ∧
    turn ℝ *ᵥ (fun j => (v j).im) = (fun j => (v j).re) := by
  rw [tick] at h
  constructor
  · rw [tick]
    funext j
    have hj := congrArg Complex.re (congrFun h j)
    fin_cases j <;> simpa [Complex.mul_re] using hj
  · rw [tick]
    funext j
    have hj := congrArg Complex.im (congrFun h j)
    fin_cases j <;> simpa [Complex.mul_im] using hj

def east : Plane ℝ := ![1, 0]
def north : Plane ℝ := ![0, 1]

theorem planeAgain :
    (fun j => (![1, Complex.I] j).re) = east ∧
    (fun j => (![1, Complex.I] j).im) = north ∧
    turn ℝ *ᵥ east = -north ∧ turn ℝ *ᵥ north = east ∧
    ∀ v : Plane ℝ, v = v 0 • east + v 1 • north ∧
      turn ℝ *ᵥ v = v 1 • east - v 0 • north := by
  have re : (fun j => (![1, Complex.I] j).re) = east := by
    funext j
    fin_cases j <;> simp [east]
  have im : (fun j => (![1, Complex.I] j).im) = north := by
    funext j
    fin_cases j <;> simp [north]
  have parts := compareParts _ (both _ (.inl rfl)).2
  rw [re, im] at parts
  refine ⟨re, im, parts.1, parts.2, fun v => ?_⟩
  rw [tick]
  constructor <;> funext j <;> fin_cases j <;> simp [east, north]


theorem spectra :
    (∀ r : ℝ, ¬ ∃ v : Plane ℝ, v ≠ 0 ∧ turn ℝ *ᵥ v = r • v) ∧
    (∀ z : ℂ, ∀ v : Plane ℂ, (v ≠ 0 ∧ turn ℂ *ᵥ v = z • v) ↔
      (z = Complex.I ∨ z = -Complex.I) ∧ v 0 ≠ 0 ∧ v 1 = z * v 0) ∧
    ∀ z : ℂ, z = Complex.I ∨ z = -Complex.I →
      ![1, z] ≠ (0 : Plane ℂ) ∧ turn ℂ *ᵥ ![1, z] = z • ![1, z] :=
  ⟨noReal, allComplex, both⟩

theorem arrows :
    (∀ v : Plane ℝ, (fun j => ((turn ℝ *ᵥ v) j : ℂ)) = turn ℂ *ᵥ (fun j => (v j : ℂ))) ∧
    (∀ r : ℝ, ¬ ∃ v : Plane ℝ, v ≠ 0 ∧ turn ℝ *ᵥ v = r • v) ∧
    (∀ z : ℂ, ∀ v : Plane ℂ, (v ≠ 0 ∧ turn ℂ *ᵥ v = z • v) ↔
      (z = Complex.I ∨ z = -Complex.I) ∧ v 0 ≠ 0 ∧ v 1 = z * v 0) ∧
    (∀ z : ℂ, z = Complex.I ∨ z = -Complex.I →
      ![1, z] ≠ (0 : Plane ℂ) ∧ turn ℂ *ᵥ ![1, z] = z • ![1, z]) ∧
    (∀ z x : ℂ, ![x, z * x] = x • ![1, z]) ∧
    (fun j => (![1, Complex.I] j).re) = east ∧
    (fun j => (![1, Complex.I] j).im) = north ∧
    turn ℝ *ᵥ east = -north ∧ turn ℝ *ᵥ north = east ∧
    ∀ v : Plane ℝ, v = v 0 • east + v 1 • north ∧
      turn ℝ *ᵥ v = v 1 • east - v 0 • north :=
  ⟨extendTick, spectra.1, spectra.2.1, spectra.2.2, multiple, planeAgain⟩


/-- Compute det(tI − J) over the indicated field, including ℝ and ℂ. -/
theorem clockDet (K : Type*) [Field K] : (turn K).charpoly = X ^ 2 + 1 := by
  rw [Matrix.charpoly, det_fin_two]
  simp [turn, sq]

theorem extendDet :
    ((turn ℝ).charpoly.map (algebraMap ℝ ℂ)) = (turn ℂ).charpoly := by
  simp [clockDet]

/-- The extension-root test passes for i, while the real eigenvalue test fails. -/
theorem falseReport : (turn ℂ).charpoly.IsRoot Complex.I ∧
    ¬ ∃ (r : ℝ) (v : Plane ℝ), v ≠ 0 ∧ turn ℝ *ᵥ v = r • v := by
  constructor
  · simp [clockDet, Polynomial.IsRoot, Complex.I_sq]
  · rintro ⟨r, hr⟩
    exact noReal r hr

/-- Two ticks on an arbitrary column. -/
theorem twice (K : Type*) [Field K] : turn K ^ 2 = -1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [sq, ← mulVec_mulVec, tick, tick, neg_mulVec, one_mulVec]
  funext j
  fin_cases j <;> simp

/-- Exclude the only monic constant. -/
theorem positive {A : Two K} {q : K[X]} (hm : q.Monic) (hq : aeval A q = 0) :
    1 ≤ q.natDegree := by
  by_contra! h
  have he := hm.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
  simp [he] at hq

/-- A nonzero upper-right entry survives adding every scalar matrix. -/
theorem upperRight {A : Two K} (ha : A 0 1 = 1) (c : K) :
    aeval A (X + C c) ≠ 0 := by
  intro h
  have hit := congrArg (fun M : Two K => M 0 1) h
  simp [ha, algebraMap_matrix_apply] at hit

theorem quadraticMin {A : Two K} (ha : A 0 1 = 1) {p : K[X]} (hm : p.Monic)
    (hd : p.natDegree = 2) (hp : aeval A p = 0) : minpoly K A = p := by
  symm
  apply minpoly.unique K A hm hp
  intro q hq hz
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hq.ne_zero, hd]
  suffices 2 ≤ q.natDegree from WithBot.coe_le_coe.mpr this
  have hpos := positive hq hz
  by_contra! h
  have hl : q.natDegree = 1 := by omega
  rw [hq.eq_X_add_C hl] at hz
  exact upperRight ha _ hz

theorem clockMin (K : Type*) [Field K] : minpoly K (turn K) = X ^ 2 + 1 := by
  apply quadraticMin (show turn K 0 1 = 1 from rfl)
  · simpa using (monic_X_pow_add_C (1 : K) (n := 2) (by decide))
  · simp
  · simp [twice]

theorem fieldReport :
    (turn ℝ).charpoly = X ^ 2 + 1 ∧ (turn ℂ).charpoly = X ^ 2 + 1 ∧
    minpoly ℝ (turn ℝ) = X ^ 2 + 1 ∧ minpoly ℂ (turn ℂ) = X ^ 2 + 1 ∧
    (turn ℂ).charpoly.IsRoot Complex.I ∧
    (¬ ∃ (r : ℝ) (v : Plane ℝ), v ≠ 0 ∧ turn ℝ *ᵥ v = r • v) ∧
    ∀ z : ℂ, (turn ℂ).charpoly.IsRoot z ↔
      (z = Complex.I ∨ z = -Complex.I) ∧
      ![1, z] ≠ (0 : Plane ℂ) ∧ turn ℂ *ᵥ ![1, z] = z • ![1, z] := by
  refine ⟨clockDet _, clockDet _, clockMin _, clockMin _, falseReport.1, falseReport.2, ?_⟩
  intro z
  simp only [clockDet, Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one, factor]
  exact ⟨fun h => ⟨h, both z h⟩, And.left⟩

def shear : Two ℝ := !![1, 1; 0, 1]

theorem move (v : Plane ℝ) : shear *ᵥ v = ![v 0 + v 1, v 1] := by
  funext j
  fin_cases j <;> simp [shear, mulVec, dotProduct, Fin.sum_univ_two]

/-- The bottom-left zero erases the top-right choice. This also covers the first hint. -/
theorem triangular (a b d : ℝ) :
    (!![a, b; 0, d]).charpoly = (X - C a) * (X - C d) := by
  rw [Matrix.charpoly, det_fin_two]
  simp

theorem sameDet :
    (1 : Two ℝ).charpoly = (X - 1) ^ 2 ∧ shear.charpoly = (X - 1) ^ 2 := by
  rw [Matrix.one_fin_two, shear, triangular, triangular]
  simp [sq]

theorem conjugate (P : (Two ℝ)ˣ) : (↑P⁻¹ : Two ℝ) * 1 * ↑P = 1 := by
  simp

/-- Roman I 4.9, with the conjugation argument given in the selected solution. -/
theorem nine : (1 : Two ℝ).charpoly = (X - 1) ^ 2 ∧ shear.charpoly = (X - 1) ^ 2 ∧
    ¬ ∃ P : (Two ℝ)ˣ, (↑P⁻¹ : Two ℝ) * 1 * ↑P = shear := by
  refine ⟨sameDet.1, sameDet.2, ?_⟩
  rintro ⟨P, h⟩
  rw [conjugate] at h
  have entry := congrArg (fun A : Two ℝ => A 0 1) h
  simp [shear] at entry

theorem repeated :
    east ≠ 0 ∧ (1 : Two ℝ) *ᵥ east = east ∧ shear *ᵥ east = east ∧
    (1 : Two ℝ).charpoly.rootMultiplicity 1 = 2 ∧ shear.charpoly.rootMultiplicity 1 = 2 := by
  have live : east ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
  have mult : ((X - 1 : ℝ[X]) ^ 2).rootMultiplicity 1 = 2 := by
    simpa using rootMultiplicity_X_sub_C_pow (1 : ℝ) 2
  rw [one_mulVec, move, sameDet.1, sameDet.2]
  exact ⟨live, rfl, by simp [east], mult, mult⟩

theorem identityMin : minpoly ℝ (1 : Two ℝ) = X - 1 := by
  have hm : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  symm
  apply minpoly.unique ℝ _ hm (by simp)
  intro q hq hz
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hq.ne_zero]
  have hd : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  rw [hd]
  exact WithBot.coe_le_coe.mpr (positive hq hz)

theorem displacement (v : Plane ℝ) : (shear - 1) *ᵥ v = ![v 1, 0] := by
  rw [sub_mulVec, move, one_mulVec]
  funext j
  fin_cases j <;> simp

theorem squareZero : (shear - 1) ^ 2 = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [sq, ← mulVec_mulVec, displacement, displacement, zero_mulVec]
  funext j
  fin_cases j <;> simp

theorem shearMin : minpoly ℝ shear = (X - 1) ^ 2 := by
  have hm : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  apply quadraticMin (show shear 0 1 = 1 from rfl) (hm.pow 2)
  · rw [hm.natDegree_pow]
    simpa using natDegree_X_sub_C (1 : ℝ)
  · simp [squareZero]

theorem shortest :
    minpoly ℝ (1 : Two ℝ) = X - 1 ∧ minpoly ℝ shear = (X - 1) ^ 2 ∧
    (1 : Two ℝ).charpoly = (X - 1) ^ 2 ∧ shear.charpoly = (X - 1) ^ 2 :=
  ⟨identityMin, shearMin, sameDet⟩

end

end Arche.QuarterTurn
