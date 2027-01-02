import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Nearest

open Matrix Finset
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℝ

def cost (X : Mat n) := ∑ i, ∑ j, (X j i)^2

lemma rotate (X V : Mat n) (hv : Vᵀ * V = 1) : cost (X * V) = cost X := by
  have tr (M : Mat n) : cost M = (M * Mᵀ).trace := by
    unfold cost
    rw [sum_comm]
    simp [trace, Matrix.mul_apply, sq]
  rw [tr, tr, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X V,
    mul_eq_one_comm.mp hv, Matrix.mul_one]

lemma unitcol (X : Mat n) (hx : Xᵀ * X = 1) (i : n) :
    ∑ j, (X j i)^2 = 1 := by
  simpa [Matrix.mul_apply, sq] using congrArg (fun M : Mat n => M i i) hx

theorem m2 (A V U : Mat n) (s : n → ℝ)
    (hv : Vᵀ * V = 1) (hu : Uᵀ * U = 1) (hs : ∀ i, 0 ≤ s i)
    (ha : ∀ i j, (A * V) j i = s i * U j i) :
    let R := U * Vᵀ
    let d := ∑ i, (s i - 1)^2
    Rᵀ * R = 1 ∧ R * V = U ∧ cost (A - R) = d ∧
    ∀ Q : Mat n, Qᵀ * Q = 1 →
      d ≤ cost (A - Q) ∧
      (cost (A - Q) = d ↔ ∀ i, 0 < s i → ∀ j, (Q * V) j i = U j i) ∧
      ((∀ i, 0 < s i) → (cost (A - Q) = d ↔ Q = R)) := by
  intro R d
  have vv : V * Vᵀ = 1 := mul_eq_one_comm.mp hv
  have orth (Q : Mat n) (hq : Qᵀ * Q = 1) : (Q * V)ᵀ * (Q * V) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hq, Matrix.one_mul, hv]
  have hr : Rᵀ * R = 1 := by
    unfold R
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
      hu, Matrix.one_mul, vv]
  have rv : R * V = U := by simp [R, Matrix.mul_assoc, hv]
  have main (Q : Mat n) (hq : Qᵀ * Q = 1) :
      d ≤ cost (A - Q) ∧
      (cost (A - Q) = d ↔ ∀ i, 0 < s i → ∀ j, (Q * V) j i = U j i) := by
    let e := fun i j => ((Q * V) j i - U j i)^2
    have ep (i j) : 0 ≤ e i j := sq_nonneg _
    have pos (i) : 0 ≤ s i * ∑ j, e i j :=
      mul_nonneg (hs i) (sum_nonneg fun j _ => ep i j)
    have expand : cost (A - Q) = d + ∑ i, s i * ∑ j, e i j := by
      rw [← rotate (A-Q) V hv, cost, sub_mul, show d = ∑ i, (s i - 1)^2 from rfl, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have term (j) : ((A * V - Q * V) j i)^2 =
          (s i ^ 2 - s i) * (U j i)^2 + (1-s i) * ((Q*V) j i)^2 + s i * e i j := by
        rw [Matrix.sub_apply, ha]
        unfold e
        ring
      simp only [term, sum_add_distrib, ← mul_sum, unitcol U hu, unitcol _ (orth Q hq)]
      ring
    rw [expand, le_add_iff_nonneg_right, add_eq_left]
    refine ⟨sum_nonneg fun i _ => pos i, ?_⟩
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => pos i)]
    constructor
    · intro h i hi j
      have z := (mul_eq_zero.mp (h i (mem_univ i))).resolve_left hi.ne'
      have f := (sum_eq_zero_iff_of_nonneg (fun k _ => ep i k)).mp z j (mem_univ j)
      simpa [e, sub_eq_zero] using f
    · intro h i _
      rcases (hs i).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul]
      · simp [e, h i hp]
  refine ⟨hr, rv, (main R hr).2.mpr (by simp [rv]), fun Q hq =>
    ⟨(main Q hq).1, (main Q hq).2, fun hp => ?_⟩⟩
  rw [(main Q hq).2]
  constructor
  · intro h
    have he : Q * V = U := Matrix.ext fun j i => h i (hp i) j
    rw [show R = U * Vᵀ from rfl, ← he, Matrix.mul_assoc, vv, Matrix.mul_one]
  · rintro rfl
    simp [rv]

end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Nearest
