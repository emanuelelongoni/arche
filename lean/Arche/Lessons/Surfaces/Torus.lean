import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Surfaces.Torus

abbrev V := ℝ × ℝ × ℝ
def dot (a b : V) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def du (f : ℝ → ℝ → V) (u v : ℝ) := deriv (fun s => f s v) u
def dv (f : ℝ → ℝ → V) (u v : ℝ) := deriv (f u) v

def X (R r u v : ℝ) : V :=
  ((R+r*cos v)*cos u,(R+r*cos v)*sin u,r*sin v)
def U (R r u v : ℝ) : V :=
  (-(R+r*cos v)*sin u,(R+r*cos v)*cos u,0)
def W (r u v : ℝ) : V :=
  (-r*sin v*cos u,-r*sin v*sin u,r*cos v)
def N (u v : ℝ) : V := (cos v*cos u,cos v*sin u,sin v)

variable (R r u v : ℝ)

lemma firstU : du (X R r) u v = U R r u v := by
  unfold du X U
  convert (((hasDerivAt_cos u).const_mul (R+r*cos v)).prodMk
    (((hasDerivAt_sin u).const_mul (R+r*cos v)).prodMk
      (hasDerivAt_const u (r*sin v)))).deriv using 1
  simp; ring

lemma firstV : dv (X R r) u v = W r u v := by
  have d := ((hasDerivAt_cos v).const_mul r).const_add R
  unfold dv X W
  convert ((d.mul_const (cos u)).prodMk ((d.mul_const (sin u)).prodMk
    ((hasDerivAt_sin v).const_mul r))).deriv using 1
  simp

lemma secondU : du (U R r) u v =
    (-(R+r*cos v)*cos u,-(R+r*cos v)*sin u,0) := by
  unfold du U
  convert (((hasDerivAt_sin u).const_mul (-(R+r*cos v))).prodMk
    (((hasDerivAt_cos u).const_mul (R+r*cos v)).prodMk
      (hasDerivAt_const u (0:ℝ)))).deriv using 1
  simp; ring

lemma mixed : du (W r) u v =
    (r*sin v*sin u,-r*sin v*cos u,0) := by
  unfold du W
  convert (((hasDerivAt_cos u).const_mul (-r*sin v)).prodMk
    (((hasDerivAt_sin u).const_mul (-r*sin v)).prodMk
      (hasDerivAt_const u (r*cos v)))).deriv using 1
  simp

lemma secondV : dv (W r) u v =
    (-r*cos v*cos u,-r*cos v*sin u,-r*sin v) := by
  have d := (hasDerivAt_sin v).const_mul (-r)
  unfold dv W
  convert ((d.mul_const (cos u)).prodMk ((d.mul_const (sin u)).prodMk
    ((hasDerivAt_cos v).const_mul r))).deriv using 1
  simp


def D (u v : ℝ) := dot (du (X R r) u v) (du (X R r) u v) *
  dot (dv (X R r) u v) (dv (X R r) u v) -
  dot (du (X R r) u v) (dv (X R r) u v) ^ 2
def K (u v : ℝ) :=
  (dot (du (du (X R r)) u v) (N u v) * dot (dv (dv (X R r)) u v) (N u v) -
    dot (du (dv (X R r)) u v) (N u v)^2) / D R r u v

lemma metric : D R r u v = (r*(R+r*cos v))^2 := by
  have E : dot (U R r u v) (U R r u v) = (R+r*cos v)^2 := by
    unfold dot U
    dsimp
    linear_combination (R+r*cos v)^2 * sin_sq_add_cos_sq u
  have F : dot (U R r u v) (W r u v) = 0 := by simp [dot,U,W]; ring
  have G : dot (W r u v) (W r u v) = r^2 := by
    simp only [dot,W]
    linear_combination r^2*sin v^2 * sin_sq_add_cos_sq u + r^2 * sin_sq_add_cos_sq v
  rw [D,firstU,firstV,E,F,G]
  ring

lemma orientation :
    cross (du (X R r) u v) (dv (X R r) u v) = (r*(R+r*cos v)) • N u v ∧
    dot (N u v) (N u v) = 1 := by
  rw [firstU,firstV]
  constructor
  · ext <;> simp [cross,U,W,N] <;> ring_nf
    linear_combination r*(R+r*cos v)*sin v * sin_sq_add_cos_sq u
  · simp only [dot,N]
    linear_combination cos v^2 * sin_sq_add_cos_sq u + sin_sq_add_cos_sq v

lemma radial (hr : 0 < r) (hR : r < R) : 0 < R+r*cos v := by
  nlinarith [neg_one_le_cos v]

/-- x.geo.surfaces.torus.solution, step 1. -/
theorem curvature (hr : 0 < r) (hR : r < R) :
    K R r u v = cos v / (r*(R+r*cos v)) ∧ (0 < K R r u v ↔ 0 < cos v) := by
  have L : dot (du (U R r) u v) (N u v) = -(R+r*cos v)*cos v := by
    rw [secondU]
    simp only [dot,N]
    linear_combination -(R+r*cos v)*cos v * sin_sq_add_cos_sq u
  have M : dot (du (W r) u v) (N u v) = 0 := by rw [mixed]; simp [dot,N]; ring
  have P : dot (dv (W r) u v) (N u v) = -r := by
    rw [secondV]
    simp only [dot,N]
    linear_combination -r*cos v^2 * sin_sq_add_cos_sq u - r * sin_sq_add_cos_sq v
  have hp := radial R r v hr hR
  have k : K R r u v = cos v / (r*(R+r*cos v)) := by
    rw [K, show du (X R r) = U R r from funext fun a => funext (firstU R r a),
      show dv (X R r) = W r from funext fun a => funext (firstV R r a),L,M,P,metric]
    field_simp
    ring
  rw [k]
  exact ⟨rfl, div_pos_iff_of_pos_right (mul_pos hr hp)⟩

/-- x.geo.surfaces.torus.solution, step 2. -/
theorem total (hr : 0 < r) (hR : r < R) :
    (∫ y in (0:ℝ)..2*π, ∫ x in (0:ℝ)..2*π, K R r x y * √(D R r x y)) = 0 := by
  have cancel (x y : ℝ) : K R r x y * √(D R r x y) = cos y := by
    have h := mul_pos hr (radial R r y hr hR)
    rw [(curvature R r x y hr hR).1, metric, sqrt_sq h.le, div_mul_cancel₀ _ h.ne']
  simp_rw [cancel, intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_cos]
  simp

end Arche.Lessons.Surfaces.Torus
