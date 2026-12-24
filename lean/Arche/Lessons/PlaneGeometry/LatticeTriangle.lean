import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.LatticeTriangle

abbrev Point := ℤ × ℤ
def sq (p q : Point) : ℤ := (p.1-q.1)^2+(p.2-q.2)^2

/-- geo.plane.lattice-triangle.proof -/
theorem impossible (p q r : Point) (pos : 0 < sq q p)
    (h : sq r p = sq q p) (k : sq q r = sq q p) : False := by
  let a := q.1-p.1
  let b := q.2-p.2
  let c := r.1-p.1
  let d := r.2-p.2
  let S := a^2+b^2
  let D := a*d-b*c
  have side : c^2+d^2 = S := h
  have third : (a-c)^2+(b-d)^2 = S := by
    unfold a b c d
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact k
  have dot : 2*(a*c+b*d) = S := by
    unfold S at *
    linear_combination side - third
  have gram : 4*D^2 = 3*S^2 := by
    calc
      _ = 4*S*(c^2+d^2)-(2*(a*c+b*d))^2 := by unfold D S; ring
      _ = _ := by rw [dot,side]; ring
  have hp : (0 : ℝ) < S := by exact_mod_cast (show 0 < S from pos)
  have gr : 4*(D:ℝ)^2 = 3*(S:ℝ)^2 := by exact_mod_cast gram
  have area : |(D:ℝ)|/2 = Real.sqrt 3 / 4 * S := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,sq_abs,mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
    linarith
  have irr : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  apply irr
  refine ⟨2 * |(D : ℚ)| / S, ?_⟩
  push_cast
  apply (div_eq_iff hp.ne').mpr
  linarith

/-- geo.plane.lattice-triangle.proof, the spatial example in the remarks. -/
theorem spaceExample :
    let dist2 := fun (x y : ℤ × ℤ × ℤ) =>
      (x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2
    dist2 (1,0,0) (0,1,0) = 2 ∧ dist2 (0,1,0) (0,0,1) = 2 ∧
    dist2 (0,0,1) (1,0,0) = 2 := by decide

end Arche.Lessons.PlaneGeometry.LatticeTriangle
