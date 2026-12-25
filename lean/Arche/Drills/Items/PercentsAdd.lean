import Arche.Lessons.First.W5Linearise.Determinant
import Arche.Lessons.First.W5Operators.FalseExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.PercentsAdd

/-!
Certificates for the drills of `library/drills/dev.ana.linearise.determinant.percents-add.yaml`.

`!![a, b; c, d]` is the matrix with the rows `a, b` and `c, d`, and `A *ᵥ x` is the matrix `A` applied
to the column `x`. `NormedSpace.exp A` is the sum of the series `1 + A + A²/2 + ⋯`, and `volume` is the
area in the plane `Fin 2 → ℝ`, a number from `0` to `∞`. The rule `det (e^A) = e^(tr A)` is taken from
the certificate of `ana.linearise.determinant`, and the solution of `x' = Ax` from the certificate of
`ana.operators.exponential`.
-/

open Matrix MeasureTheory Filter Topology
open scoped Nat ENNReal
open Arche.Lessons.First.W5Operators Arche.Lessons.First.W5Linearise

/-! ### The slope at `0` -/

/-- A function `1 + pt + t²q(t)`, with a continuous `q`, has at `0` the slope `p` and no other. -/
theorem slope_iff {f q : ℝ → ℝ} {k p : ℝ} (hq : Differentiable ℝ q)
    (hf : ∀ t, f t = k + p * t + t ^ 2 * q t) (s : ℝ) : HasDerivAt f s 0 ↔ s = p := by
  have h : HasDerivAt f p 0 := by
    rw [funext hf]
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul p).const_add k).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).fun_mul (hq 0).hasDerivAt)
    simpa using h1
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- The formula for two rows and two columns. -/
theorem det_two (a b c d t : ℝ) :
    (1 + t • !![a, b; c, d]).det = 1 + t * (a + d) + t ^ 2 * (a * d - b * c) := by
  simp [det_fin_two]
  ring

/-- `three-edges`. For the matrix `H` of the question `det (1 + tH) = 1 - 2t - 52t² + 17t³`. Every
polynomial with the values `det (1 + tH)` has the constant term `1`, and `-2` at the first power, and
no other number. For every matrix with three rows and three columns: if only the edge `j` of the unit
cube is replaced by the column `j` of `M`, the determinant is the entry `j` of the diagonal; the number
at the first power is the sum of these three entries; and the other entries appear only at `t²` and
`t³`. -/
theorem three_edges :
    (∀ t : ℝ, (1 + t • !![2, 7, 1; 0, -5, 4; 3, 9, 1] : Matrix (Fin 3) (Fin 3) ℝ).det =
      1 + -2 * t + -52 * t ^ 2 + 17 * t ^ 3) ∧
    (∀ P : Polynomial ℝ, (∀ t : ℝ, P.eval t =
        (1 + t • !![2, 7, 1; 0, -5, 4; 3, 9, 1] : Matrix (Fin 3) (Fin 3) ℝ).det) →
      P.coeff 0 = 1 ∧ ∀ c, P.coeff 1 = c ↔ c = -2) ∧
    ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ j, ((1 : Matrix (Fin 3) (Fin 3) ℝ).updateCol j fun i => M i j).det = M j j) ∧
      ∀ t : ℝ, (1 + t • M).det = 1 + (M 0 0 + M 1 1 + M 2 2) * t +
        ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * t ^ 2 + M.det * t ^ 3 := by
  have formula : ∀ t : ℝ, (1 + t • !![2, 7, 1; 0, -5, 4; 3, 9, 1] : Matrix (Fin 3) (Fin 3) ℝ).det =
      1 + -2 * t + -52 * t ^ 2 + 17 * t ^ 3 := fun t => by
    simp [det_fin_three]
    ring
  refine ⟨formula, fun P hP => ?_, fun M => ⟨fun j => ?_, fun t => ?_⟩⟩
  · have e : P = Polynomial.C 1 + Polynomial.C (-2) * Polynomial.X +
        Polynomial.C (-52) * Polynomial.X ^ 2 + Polynomial.C 17 * Polynomial.X ^ 3 :=
      Polynomial.funext fun t => by
        rw [hP, formula]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
    have h0 : P.coeff 0 = 1 := by
      rw [e]
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, -map_neg]
    have h1 : P.coeff 1 = -2 := by
      rw [e]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_C,
        -map_neg]
    exact ⟨h0, fun c => by rw [h1, eq_comm]⟩
  · fin_cases j <;> simp [det_fin_three]
  · simp [det_fin_three]
    ring

/-- The unit square. -/
def square : Set (Fin 2 → ℝ) := Set.Icc 0 1

theorem volume_square : volume square = 1 := by
  simp [square, Real.volume_Icc_pi]

/-- A matrix multiplies every area by the size of its determinant. -/
theorem area_image (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Set (Fin 2 → ℝ)) :
    volume ((fun x => A *ᵥ x) '' S) = ENNReal.ofReal |A.det| * volume S := by
  have h := Measure.addHaar_image_linearMap volume A.mulVecLin S
  rwa [det_mulVecLin] at h

/-- `nothing-at-first`. For every `H` with the rows `a, b` and `c, d` the formula of the explanation
holds, for all small `t` the area of the image of the unit square is `det (1 + tH)`, and the slope at
`t = 0` is `a + d` and no other number. So the slope is `0` for the first, the second and the fourth
matrix, and it is not `0` for the third. The rest is what the explanation says of the sides. The
images of the two sides are the columns of `1 + tH`: under the first matrix one side stays and the
other leans; under the second the sides become `1 + t` and `1 - t` long; under the third both become
`1 + t` long. The fourth matrix is the rate at which a turn by the angle `t` begins. -/
theorem nothing_at_first :
    (∀ a b c d : ℝ,
      (∀ t : ℝ, (1 + t • !![a, b; c, d]).det = 1 + t * (a + d) + t ^ 2 * (a * d - b * c)) ∧
      (∀ᶠ t : ℝ in 𝓝 0, volume ((fun x => (1 + t • !![a, b; c, d]) *ᵥ x) '' square) =
        ENNReal.ofReal (1 + t • !![a, b; c, d]).det ∧ 0 < (1 + t • !![a, b; c, d]).det) ∧
      ∀ s, HasDerivAt (fun t : ℝ => (1 + t • !![a, b; c, d]).det) s 0 ↔ s = a + d) ∧
    (HasDerivAt (fun t : ℝ => (1 + t • !![(0 : ℝ), 1; 0, 0]).det) 0 0 ∧
      HasDerivAt (fun t : ℝ => (1 + t • !![(1 : ℝ), 0; 0, -1]).det) 0 0 ∧
      ¬ HasDerivAt (fun t : ℝ => (1 + t • !![(1 : ℝ), 0; 0, 1]).det) 0 0 ∧
      HasDerivAt (fun t : ℝ => (1 + t • !![(0 : ℝ), -1; 1, 0]).det) 0 0) ∧
    (∀ t : ℝ, 1 + t • !![(0 : ℝ), 1; 0, 0] = !![1, t; 0, 1] ∧
      1 + t • !![(1 : ℝ), 0; 0, -1] = !![1 + t, 0; 0, 1 - t] ∧
      1 + t • !![(1 : ℝ), 0; 0, 1] = !![1 + t, 0; 0, 1 + t]) ∧
    ∀ i j, HasDerivAt (fun t : ℝ => !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] i j)
      (!![(0 : ℝ), -1; 1, 0] i j) 0 := by
  have slope : ∀ a b c d s : ℝ,
      HasDerivAt (fun t : ℝ => (1 + t • !![a, b; c, d]).det) s 0 ↔ s = a + d := fun a b c d =>
    slope_iff (k := 1) (q := fun _ => a * d - b * c) (differentiable_const _)
      fun t => by rw [det_two]; ring
  refine ⟨fun a b c d => ⟨det_two a b c d, ?_, slope a b c d⟩, ?_, fun t => ?_, fun i j => ?_⟩
  · have cont : ContinuousAt (fun t : ℝ => (1 + t • !![a, b; c, d]).det) 0 :=
      ((slope a b c d _).2 rfl).continuousAt
    have pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < (1 + t • !![a, b; c, d]).det :=
      cont.eventually (lt_mem_nhds (by simp))
    filter_upwards [pos] with t ht
    exact ⟨by rw [area_image, volume_square, mul_one, abs_of_pos ht], ht⟩
  · simp only [slope]
    norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sub_eq_add_neg]
  · have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
    fin_cases i <;> fin_cases j
    · simpa using hc
    · simpa using hs.fun_neg
    · simpa using hs
    · simpa using hc

/-- `at-another-place`. The formula of the explanation holds, and the slope of `det (A + tH)` at
`t = 0` is `22` and no other number. The second way gives the same: `A` is invertible with the
determinant `6`, the trace of `A⁻¹H` is `4/2 + 5/3`, and the product is `22`. The slope is not the
trace `9` of `H`. -/
theorem at_another_place :
    (∀ t : ℝ, (!![2, 0; 0, 3] + t • !![4, 9; 7, 5] : Matrix (Fin 2) (Fin 2) ℝ).det =
      (2 + 4 * t) * (3 + 5 * t) - 63 * t ^ 2) ∧
    (∀ s, HasDerivAt
      (fun t : ℝ => (!![2, 0; 0, 3] + t • !![4, 9; 7, 5] : Matrix (Fin 2) (Fin 2) ℝ).det) s 0 ↔
        s = 22) ∧
    (!![2, 0; 0, 3] * (!![2, 0; 0, 3])⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ).det = 6 ∧
      ((!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![4, 9; 7, 5]).trace = 4 / 2 + 5 / 3 ∧
      (6 : ℝ) * (4 / 2 + 5 / 3) = 22) ∧
    (!![4, 9; 7, 5] : Matrix (Fin 2) (Fin 2) ℝ).trace = 9 := by
  have formula : ∀ t : ℝ, (!![2, 0; 0, 3] + t • !![4, 9; 7, 5] : Matrix (Fin 2) (Fin 2) ℝ).det =
      (2 + 4 * t) * (3 + 5 * t) - 63 * t ^ 2 := fun t => by
    simp [det_fin_two]
    ring
  have d : (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ).det = 6 := by norm_num [det_fin_two]
  refine ⟨formula, slope_iff (k := 6) (q := fun _ => -43) (differentiable_const _) fun t => ?_,
    ⟨mul_nonsing_inv _ (by rw [d]; norm_num), d, ?_, by norm_num⟩, ?_⟩
  · rw [formula]
    ring
  · rw [inv_def, d, adjugate_fin_two]
    norm_num [trace_fin_two]
  · norm_num [trace_fin_two]

/-! ### The exponential -/

section Exponential

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bounded linear map `x ↦ Ax` of a matrix. -/
noncomputable def toMap : Matrix n n ℝ ≃ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
  toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (n → ℝ))

theorem toMap_apply (A : Matrix n n ℝ) (x : n → ℝ) : toMap A x = A *ᵥ x := rfl

theorem det_toMap (A : Matrix n n ℝ) : Determinant.det (toMap A) = A.det :=
  det_mulVecLin A

theorem tr_toMap (A : Matrix n n ℝ) : Determinant.tr (toMap A) = A.trace :=
  trace_mulVecLin_eq A

/-- The exponential of a matrix is the certified exponential of its linear map. -/
theorem exp_toMap (A : Matrix n n ℝ) :
    toMap (NormedSpace.exp A) = Exponential.exp (toMap A) := by
  let L := (toMap (n := n)).toLinearEquiv.toContinuousLinearEquiv
  have hL : ∀ X, L X = toMap X := fun _ => rfl
  rw [NormedSpace.exp_eq_tsum ℝ, ← hL, L.map_tsum, Exponential.exp]
  refine tsum_congr fun k => ?_
  rw [hL, map_smul, map_pow, Exponential.term]

/-- `det (e^A) = e^(tr A)`, from the certificate of `ana.linearise.determinant`. -/
theorem det_exp (A : Matrix n n ℝ) : (NormedSpace.exp A).det = Real.exp A.trace := by
  rw [← det_toMap, exp_toMap, Determinant.det_exp, tr_toMap, Real.exp_eq_exp_ℝ]

/-- The series of the exponential of a matrix. -/
theorem hasSum_exp (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ => ((k ! : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) := by
  let L := (toMap (n := n)).toLinearEquiv.toContinuousLinearEquiv
  have h := Exponential.hasSum_exp (toMap A)
  rw [← exp_toMap] at h
  refine (L.hasSum' (f := fun k : ℕ => ((k ! : ℝ)⁻¹) • A ^ k)).1 (h.congr_fun fun k => ?_)
  change toMap _ = _
  rw [map_smul, map_pow, Exponential.term]

end Exponential

/-- `F` is the motion of the water in the stream in which the water at `x` has the velocity `Ax`:
`F t x` is the place at the time `t` of the water that is at `x` at the time `0`. -/
def IsStream (A : Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ x, F 0 x = x ∧ ∀ t, HasDerivAt (fun s => F s x) (A *ᵥ F t x) t

/-- The only motion of the stream is `F t x = e^(tA) x`. -/
theorem stream_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsStream A F ↔ F = fun t x => NormedSpace.exp (t • A) *ᵥ x := by
  have key : ∀ (t : ℝ) x, NormedSpace.exp (t • A) *ᵥ x = Exponential.exp (t • toMap A) x :=
    fun t x => by rw [← toMap_apply, exp_toMap, map_smul]
  constructor
  · intro h
    funext t x
    rw [key]
    exact Exponential.unique (toMap A) x (h x).2 (h x).1 t
  · rintro rfl x
    simp only [key]
    exact ⟨by simp [Exponential.exp_zero], Exponential.solves (toMap A) x⟩

/-- In the time `t` every area is multiplied by `e^(t tr A)`. -/
theorem stream_area {A : Matrix (Fin 2) (Fin 2) ℝ} {F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ}
    (h : IsStream A F) (t : ℝ) (S : Set (Fin 2 → ℝ)) :
    volume (F t '' S) = ENNReal.ofReal (Real.exp (t * A.trace)) * volume S := by
  rw [(stream_iff A F).1 h, area_image, det_exp, trace_smul, smul_eq_mul,
    abs_of_pos (Real.exp_pos _)]

/-- If all areas are multiplied by `r`, then only `r` is a number by which all are multiplied. -/
theorem factor_iff {f : (Fin 2 → ℝ) → Fin 2 → ℝ} {r : ℝ≥0∞}
    (h : ∀ S, volume (f '' S) = r * volume S) (c : ℝ≥0∞) :
    (∀ S, MeasurableSet S → volume (f '' S) = c * volume S) ↔ c = r := by
  refine ⟨fun h' => ?_, fun e S _ => e ▸ h S⟩
  have e := (h' square measurableSet_Icc).symm.trans (h square)
  rwa [volume_square, mul_one, mul_one] at e

/-- `three-seconds`. Let the water at `x` have the velocity `Ax`, for any real matrix `A` with two rows
and two columns, and let the area of each drop be multiplied by `8` in one second. Then `e^(tr A) = 8`,
in the time `t` each area is multiplied by `e^(t tr A)`, in two seconds by `64` and in a third of a
second by `2`, and by no other numbers; `2` is the only real number with the third power `8`. There is
such a stream. -/
theorem three_seconds :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ), IsStream A F →
      (∀ S, MeasurableSet S → volume (F 1 '' S) = 8 * volume S) →
      Real.exp A.trace = 8 ∧
      (∀ t S, volume (F t '' S) = ENNReal.ofReal (Real.exp (t * A.trace)) * volume S) ∧
      (∀ c, (∀ S, MeasurableSet S → volume (F 2 '' S) = c * volume S) ↔ c = 64) ∧
      ∀ c, (∀ S, MeasurableSet S → volume (F (1 / 3) '' S) = c * volume S) ↔ c = 2) ∧
    (∀ r : ℝ, r ^ 3 = 8 ↔ r = 2) ∧
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ), IsStream A F ∧
      ∀ S, MeasurableSet S → volume (F 1 '' S) = 8 * volume S := by
  have cube : ∀ r : ℝ, r ^ 3 = 8 ↔ r = 2 := fun r => by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective.eq_iff
  refine ⟨fun A F hF h1 => ?_, cube, ?_⟩
  · have area := stream_area hF
    have e : Real.exp A.trace = 8 := by
      have h := (factor_iff (area 1) 8).1 h1
      rw [one_mul] at h
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
      simpa using this.symm
    have e2 : Real.exp (2 * A.trace) = 64 := by
      rw [two_mul, Real.exp_add, e]
      norm_num
    have e3 : Real.exp (1 / 3 * A.trace) = 2 := by
      rw [← cube, ← Real.exp_natCast_mul, ← e]
      congr 1
      push_cast
      ring
    refine ⟨e, area, fun c => ?_, fun c => ?_⟩
    · rw [factor_iff (area 2), e2]
      norm_num
    · rw [factor_iff (area (1 / 3)), e3]
      norm_num
  · have hs := (stream_iff !![Real.log 8, 0; 0, 0] _).2 rfl
    refine ⟨_, _, hs, fun S _ => ?_⟩
    rw [stream_area hs]
    simp [trace_fin_two, Real.exp_log]

/-- `which-power-of-e`. The exponential is the sum of the series in the question. For the matrix `A` of
the question `det (e^A) = e^p` holds for the real number `p = -2` only, and `det (e^(3A)) = e^q` for the
real number `q = -6` only. These are the traces of `A` and `3A`, and with any other entries in the
places of `4` and `2` the determinants are the same. -/
theorem which_power_of_e :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      HasSum (fun k : ℕ => ((k ! : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) ∧
      (NormedSpace.exp A).det = Real.exp A.trace) ∧
    (∀ p : ℝ, (NormedSpace.exp (!![1, 4; 2, -3] : Matrix (Fin 2) (Fin 2) ℝ)).det = Real.exp p ↔
      p = -2) ∧
    (∀ q : ℝ, (NormedSpace.exp ((3 : ℝ) • !![1, 4; 2, -3] : Matrix (Fin 2) (Fin 2) ℝ)).det =
      Real.exp q ↔ q = -6) ∧
    (!![1, 4; 2, -3] : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 ∧
    ((3 : ℝ) • !![1, 4; 2, -3] : Matrix (Fin 2) (Fin 2) ℝ).trace = -6 ∧
    ∀ b c : ℝ, (NormedSpace.exp !![1, b; c, -3]).det = Real.exp (-2) ∧
      (NormedSpace.exp ((3 : ℝ) • !![1, b; c, -3])).det = Real.exp (-6) := by
  have t1 : ∀ b c : ℝ, (!![1, b; c, -3] : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 := fun b c => by
    norm_num [trace_fin_two]
  have t3 : ∀ b c : ℝ, ((3 : ℝ) • !![1, b; c, -3] : Matrix (Fin 2) (Fin 2) ℝ).trace = -6 :=
    fun b c => by rw [trace_smul, t1]; norm_num
  refine ⟨fun A => ⟨hasSum_exp A, det_exp A⟩, fun p => ?_, fun q => ?_, t1 4 2, t3 4 2,
    fun b c => ⟨by rw [det_exp, t1], by rw [det_exp, t3]⟩⟩
  · rw [det_exp, t1, Real.exp_eq_exp, eq_comm]
  · rw [det_exp, t3, Real.exp_eq_exp, eq_comm]

/-- `order-and-volume`. Let `A` and `B` be real square matrices of the same size with `AB ≠ BA`, and let
`e^A` have the determinant `5` and `e^B` the determinant `2`. Then `e^(A + B)` has the determinant `10`
and `e^(2A + B)` the determinant `50`, with the steps of the explanation. There are such `A` and `B`, so
the question is not empty. The last part says that `e^(A + B)` and `e^A e^B` are different for some `A`
and `B` with `AB ≠ BA`. -/
theorem order_and_volume :
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ), A * B ≠ B * A →
      (NormedSpace.exp A).det = 5 → (NormedSpace.exp B).det = 2 →
      (NormedSpace.exp (A + B)).det = 10 ∧ (NormedSpace.exp ((2 : ℝ) • A + B)).det = 50) ∧
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ),
      (NormedSpace.exp A).det = Real.exp A.trace ∧
      (NormedSpace.exp (A + B)).det = Real.exp A.trace * Real.exp B.trace ∧
      (NormedSpace.exp ((2 : ℝ) • A + B)).det = Real.exp A.trace ^ 2 * Real.exp B.trace) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A ∧
      (NormedSpace.exp A).det = 5 ∧ (NormedSpace.exp B).det = 2) ∧
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A ∧
      NormedSpace.exp (A + B) ≠ NormedSpace.exp A * NormedSpace.exp B := by
  refine ⟨fun n _ _ A B _ hA hB => ?_, fun n _ _ A B => ⟨det_exp A, ?_, ?_⟩, ?_, ?_⟩
  · rw [det_exp] at hA hB
    constructor
    · rw [det_exp, trace_add, Real.exp_add, hA, hB]
      norm_num
    · rw [det_exp, trace_add, trace_smul, smul_eq_mul, two_mul, Real.exp_add, Real.exp_add, hA, hB]
      norm_num
  · rw [det_exp, trace_add, Real.exp_add]
  · rw [det_exp, trace_add, trace_smul, smul_eq_mul, two_mul, Real.exp_add, Real.exp_add, pow_two]
  · refine ⟨!![Real.log 5, 1; 0, 0], !![Real.log 2, 0; 1, 0], fun e => ?_, ?_, ?_⟩
    · have h := congrFun (congrFun e 1) 1
      simp at h
    · rw [det_exp]
      simp [trace_fin_two, Real.exp_log]
    · rw [det_exp]
      simp [trace_fin_two, Real.exp_log]
  · have h := FalseExponential.witness
    simp only [FalseExponential.Claim, not_forall] at h
    obtain ⟨A, B, h⟩ := h
    exact ⟨A, B, fun e => h (FalseExponential.exp_add_of_commute e), h⟩

end Arche.Drills.Items.PercentsAdd
