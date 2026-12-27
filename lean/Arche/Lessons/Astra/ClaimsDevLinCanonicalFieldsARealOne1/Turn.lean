import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne1.Turn

open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Vec := Fin 2 → ℤ

def frame (A : Mat) (v : Vec) : Mat := !![v 0, (A *ᵥ v) 0; v 1, (A *ᵥ v) 1]
def J : Mat := !![0, -1; 1, 0]

theorem m3 (x y : ℤ) :
    let v : Vec := ![x,y]
    let A : Mat := !![0,-5;1,0]
    let B : Mat := !![-1,-3;2,1]
    (frame A v).det = x^2 + 5*y^2 ∧
    (frame B v).det = 2*x^2 + 2*x*y + 3*y^2 ∧
    (frame B v).det ≠ 1 ∧ (frame B v).det ≠ -1 := by
  intro v A B
  have b : (frame B v).det = 2*x^2 + 2*x*y + 3*y^2 := by
    simp [frame, B, v, mulVec, dotProduct, det_fin_two]; ring
  refine ⟨by simp [frame, A, v, mulVec, dotProduct, det_fin_two]; ring, b, ?_⟩
  rw [b, show 2*x^2 + 2*x*y + 3*y^2 = x^2 + (x+y)^2 + 2*y^2 by ring]
  by_cases h : y = 0
  · subst y
    simp only [add_zero, ne_eq, zero_pow (by decide : 2 ≠ 0), mul_zero]
    omega
  · have hy : 0 < y^2 := sq_pos_of_ne_zero h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x+y)]

private lemma intertwine {A : Mat} (h : A^2 = -1) (v : Vec) :
    A * frame A v = frame A v * J := by
  have hh : A *ᵥ (A *ᵥ v) = -v := by
    rw [mulVec_mulVec, ← sq, h, neg_mulVec, one_mulVec]
  ext i j
  have e := congrFun hh i
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, frame, J, mulVec, dotProduct] at e ⊢ <;> assumption

private lemma scaled (A : Mat) (w : Vec) (d : ℤ) :
    (frame A (d • w)).det = d^2 * (frame A w).det := by
  simp [frame, det_fin_two]
  ring

private lemma rotate {A : Mat} (h : A^2 = -1) (v z : Vec) :
    (frame A (frame A v *ᵥ z)).det = (frame A v).det * (z 0 ^ 2 + z 1 ^ 2) := by
  let P := frame A v
  have eq : frame A (P *ᵥ z) = P * frame J z := by
    have hh : A *ᵥ (P *ᵥ z) = P *ᵥ (J *ᵥ z) := by
      rw [mulVec_mulVec, mulVec_mulVec, show A * P = P * J from intertwine h v]
    unfold frame
    rw [hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct]
  rw [eq, det_mul, show (frame J z).det = z 0 ^ 2 + z 1 ^ 2 by
    simp [frame, J, det_fin_two, mulVec, dotProduct]; ring]

private lemma nearest (d x : ℤ) (hd : d ≠ 0) : ∃ k : ℤ, 4*(x-d*k)^2 ≤ d^2 := by
  let m := d.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hd
  have hl := Int.le_bmod (x := x) hm
  have hu := Int.bmod_le (x := x) hm
  have bound : 4*(x.bmod m)^2 ≤ (m:ℤ)^2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ) - 2*x.bmod m)
      (by omega : 0 ≤ (m:ℤ) + 2*x.bmod m)]
  rw [Int.bmod_eq_self_sub_mul_bdiv] at bound
  rcases le_total 0 d with h | h
  · exact ⟨x.bdiv m, by simpa [m, abs_of_nonneg h] using bound⟩
  · refine ⟨-x.bdiv m, ?_⟩
    simpa [m, abs_of_nonpos h] using bound

/-- Choose a nonzero signed area of least magnitude. -/
private lemma minimal {A : Mat} (h : A^2 = -1) :
    ∃ v, (frame A v).det ≠ 0 ∧
      ∀ w, (frame A w).det ≠ 0 → |(frame A v).det| ≤ |(frame A w).det| := by
  classical
  have hb : (frame A ![1,0]).det ≠ 0 := by
    have e := congrArg (fun M : Mat => M 0 0) h
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at e
    simp [frame, det_fin_two, mulVec, dotProduct]
    intro he
    rw [he, mul_zero] at e
    nlinarith [sq_nonneg (A 0 0)]
  have he : ∃ n : ℕ, ∃ v, (frame A v).det ≠ 0 ∧ (frame A v).det.natAbs = n :=
    ⟨_, _, hb, rfl⟩
  obtain ⟨v, hv, heq⟩ := Nat.find_spec he
  refine ⟨v, hv, fun w hw => ?_⟩
  have hl := Nat.find_min' he (show ∃ u, (frame A u).det ≠ 0 ∧
    (frame A u).det.natAbs = (frame A w).det.natAbs from ⟨w, hw, rfl⟩)
  rw [← heq] at hl
  simpa using (Int.ofNat_le.mpr hl)

/-- Use balanced remainders for the two coordinates with common denominator det P.
This is the nearest-corner argument with the denominator cleared. -/
theorem m4 (A : Mat) (h : A^2 = -1) :
    ∃ P : GL (Fin 2) ℤ, A = P.val * J * P⁻¹.val := by
  obtain ⟨v, hv, hmin⟩ := minimal h
  let P := frame A v
  let d := P.det
  have hd : d ≠ 0 := hv
  have onto : Function.Surjective P.mulVec := by
    intro w
    let x := P.adjugate *ᵥ w
    obtain ⟨i, hi⟩ := nearest d (x 0) hd
    obtain ⟨j, hj⟩ := nearest d (x 1) hd
    let k : Vec := ![i,j]
    let r := x - d • k
    let u := w - P *ᵥ k
    have eq : P *ᵥ r = d • u := by
      unfold r x u
      rw [mulVec_sub, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        mulVec_smul, smul_sub]
    have he := rotate h v r
    change (frame A (P *ᵥ r)).det = d * _ at he
    rw [eq, scaled] at he
    have e : d * (frame A u).det = r 0 ^ 2 + r 1 ^ 2 := by
      apply mul_left_cancel₀ hd
      rw [← mul_assoc, ← sq, he]
    have small : 4 * (r 0 ^ 2 + r 1 ^ 2) ≤ 2*d^2 := by
      change 4*((x 0 - d*i)^2 + (x 1 - d*j)^2) ≤ 2*d^2
      linarith
    have hz : (frame A u).det = 0 := by
      by_contra hn
      have hm : |d| ≤ |(frame A u).det| := hmin u hn
      have big := mul_le_mul_of_nonneg_left hm (abs_nonneg d)
      rw [← sq, sq_abs, ← abs_mul, e, abs_of_nonneg (by positivity)] at big
      nlinarith [sq_pos_of_ne_zero hd]
    rw [hz, mul_zero] at e
    have hr : r = 0 := by
      ext l
      fin_cases l <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    rw [hr, mulVec_zero] at eq
    have hu := (smul_eq_zero.mp eq.symm).resolve_left hd
    exact ⟨k, (sub_eq_zero.mp hu).symm⟩
  obtain ⟨Q, hQ⟩ := Matrix.mulVec_surjective_iff_isUnit.mp onto
  refine ⟨Q, ?_⟩
  have he : A * Q.val = Q.val * J := by rw [hQ]; exact intertwine h v
  rw [← he, mul_assoc, Units.mul_inv, mul_one]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne1.Turn
