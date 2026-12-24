import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic

/-! Triangles on the unit sphere with given angles (Steps 1 and 2 of geo.tilings.triangle.proof). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.SphereTriangle
open Real
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The angle at the corner `a` of the spherical triangle `a b c`: the angle between the tangents
at `a` of the arcs to `b` and to `c`. -/
def angle (a b c : E3) : ℝ := InnerProductGeometry.angle (b - ⟪a, b⟫ • a) (c - ⟪a, c⟫ • a)

/-- Three unit vectors that are linearly independent are the corners of a spherical triangle. -/
structure Triangle (a b c : E3) : Prop where
  (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1)
  ind : LinearIndependent ℝ ![a, b, c]

lemma Triangle.rot {a b c : E3} (h : Triangle a b c) : Triangle b c a := by
  refine ⟨h.nb, h.nc, h.na, ?_⟩
  have := h.ind.comp ![1, 2, 0] (by decide)
  convert this using 1
  funext i; fin_cases i <;> rfl

/-- The determinant of the matrix of the products. -/
def gram (x y z : ℝ) : ℝ := 1 - x^2 - y^2 - z^2 + 2*x*y*z

lemma sq_one {a : E3} (h : ‖a‖ = 1) : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h]; norm_num

/-- For independent unit vectors the products are less than `1` in absolute value, and the
determinant is positive. -/
lemma Triangle.pos {a b c : E3} (h : Triangle a b c) :
    ⟪a, b⟫^2 < 1 ∧ 0 < gram ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫ := by
  have ind := Fintype.linearIndependent_iff.mp h.ind
  set x := ⟪b, c⟫ with hx
  set y := ⟪c, a⟫ with hy
  set z := ⟪a, b⟫ with hz
  have aa := sq_one h.na
  have bb := sq_one h.nb
  have cc := sq_one h.nc
  have ba : ⟪b, a⟫ = z := real_inner_comm _ _
  have cb : ⟪c, b⟫ = x := real_inner_comm _ _
  have ac : ⟪a, c⟫ = y := real_inner_comm _ _
  have z1 : 0 < 1 - z^2 := by
    have e : ⟪b - z • a, b - z • a⟫ = 1 - z^2 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, ← hz]
      ring
    rw [← e]
    refine lt_of_le_of_ne real_inner_self_nonneg fun k => ?_
    have k := inner_self_eq_zero.mp k.symm
    have := ind ![-z, 1, 0] (by rw [Fin.sum_univ_three]; simp; rw [← k]; module) 1
    simp at this
  refine ⟨by linarith, ?_⟩
  -- the part of `c` across the plane of `a` and `b`, times `1 - z²`
  let w : E3 := (1 - z^2) • c - (y - z*x) • a - (x - z*y) • b
  have e : ⟪w, w⟫ = (1 - z^2) * gram x y z := by
    simp only [w, gram, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      aa, bb, cc, ba, cb, ac, ← hx, ← hy, ← hz]
    ring
  have p : 0 < ⟪w, w⟫ := by
    refine lt_of_le_of_ne real_inner_self_nonneg fun k => ?_
    have k := inner_self_eq_zero.mp k.symm
    have := ind ![-(y - z*x), -(x - z*y), 1 - z^2] (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← k]; simp only [w]; module) 2
    simp only [Matrix.cons_val] at this
    linarith
  rw [e] at p
  exact pos_of_mul_pos_right p z1.le

lemma tangent_inner {a : E3} (h : ‖a‖ = 1) (v w : E3) :
    ⟪v - ⟪a, v⟫ • a, w - ⟪a, w⟫ • a⟫ = ⟪v, w⟫ - ⟪a, v⟫ * ⟪a, w⟫ := by
  have aa := sq_one h
  have va : ⟪v, a⟫ = ⟪a, v⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, va]
  ring

lemma tangent_norm {a v : E3} (h : ‖a‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - ⟪a, v⟫ • a‖ = √(1 - ⟪a, v⟫^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, tangent_inner h, sq_one hv, pow_two]

/-- The cosine and the sine of the angle at `a`, from the three products. -/
lemma cos_sin {a b c : E3} (h : Triangle a b c) :
    0 < √(1 - ⟪c, a⟫^2) ∧ 0 < √(1 - ⟪a, b⟫^2) ∧
    cos (angle a b c) * (√(1 - ⟪c, a⟫^2) * √(1 - ⟪a, b⟫^2)) = ⟪b, c⟫ - ⟪c, a⟫ * ⟪a, b⟫ ∧
    sin (angle a b c) * (√(1 - ⟪c, a⟫^2) * √(1 - ⟪a, b⟫^2)) = √(gram ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫) := by
  have z1 : 0 < 1 - ⟪a, b⟫^2 := by linarith [h.pos.1]
  have y1 : 0 < 1 - ⟪c, a⟫^2 := by linarith [h.rot.rot.pos.1]
  have py := Real.sqrt_pos.mpr y1
  have pz := Real.sqrt_pos.mpr z1
  have ac : ⟪a, c⟫ = ⟪c, a⟫ := real_inner_comm _ _
  have cs := InnerProductGeometry.cos_angle_mul_norm_mul_norm (b - ⟪a, b⟫ • a) (c - ⟪a, c⟫ • a)
  rw [tangent_norm h.na h.nb, tangent_norm h.na h.nc, tangent_inner h.na, ac] at cs
  change cos (InnerProductGeometry.angle (b - ⟪a, b⟫ • a) (c - ⟪c, a⟫ • a)) * _ = _ at cs
  rw [← ac] at cs
  change cos (angle a b c) * _ = _ at cs
  rw [ac] at cs
  have s0 : 0 ≤ sin (angle a b c) := InnerProductGeometry.sin_angle_nonneg _ _
  have sn := sin_sq (angle a b c)
  have Y := Real.sq_sqrt y1.le
  have Z := Real.sq_sqrt z1.le
  refine ⟨py, pz, ?_, ?_⟩
  · linear_combination cs
  · rw [← Real.sqrt_sq (mul_nonneg s0 (mul_pos py pz).le)]
    congr 1
    generalize √(1 - ⟪c, a⟫^2) = Y' at *
    generalize √(1 - ⟪a, b⟫^2) = Z' at *
    have k : (cos (angle a b c) * (Z' * Y'))^2 = (⟪b, c⟫ - ⟪a, b⟫ * ⟪c, a⟫)^2 := by rw [cs]
    unfold gram
    linear_combination (Y'^2*Z'^2) * sn - k + Z'^2 * Y + (1 - ⟪c, a⟫^2) * Z

lemma angle_range (a b c : E3) (h : Triangle a b c) : 0 < angle a b c ∧ angle a b c < π := by
  obtain ⟨p, q, -, s⟩ := cos_sin h
  have : 0 < sin (angle a b c) := by
    refine pos_of_mul_pos_left (b := √(1 - ⟪c, a⟫^2) * √(1 - ⟪a, b⟫^2)) ?_ (mul_pos p q).le
    rw [s]; exact Real.sqrt_pos.mpr h.pos.2
  constructor
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun k => ?_
    rw [← k, sin_zero] at this; exact lt_irrefl _ this
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun k => ?_
    rw [k, sin_pi] at this; exact lt_irrefl _ this

/-- The second cosine law: the angles determine the sides. -/
theorem second {a b c : E3} (h : Triangle a b c) :
    cos (angle a b c) + cos (angle b c a) * cos (angle c a b) =
      sin (angle b c a) * sin (angle c a b) * ⟪b, c⟫ := by
  obtain ⟨py, pz, c1, s1⟩ := cos_sin h
  obtain ⟨-, px, c2, s2⟩ := cos_sin h.rot
  obtain ⟨-, -, c3, s3⟩ := cos_sin h.rot.rot
  have g : gram ⟪c, a⟫ ⟪a, b⟫ ⟪b, c⟫ = gram ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫ := by unfold gram; ring
  have g' : gram ⟪a, b⟫ ⟪b, c⟫ ⟪c, a⟫ = gram ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫ := by unfold gram; ring
  rw [g] at s2
  rw [g'] at s3
  have G := Real.sq_sqrt h.pos.2.le
  have X := Real.sq_sqrt (Real.sqrt_pos.mp px).le
  generalize √(gram ⟪b, c⟫ ⟪c, a⟫ ⟪a, b⟫) = r at *
  generalize √(1 - ⟪b, c⟫^2) = X' at *
  generalize √(1 - ⟪c, a⟫^2) = Y' at *
  generalize √(1 - ⟪a, b⟫^2) = Z' at *
  have ne : (Z' * X') * (X' * Y') ≠ 0 := by positivity
  apply mul_right_cancel₀ ne
  have L : (cos (angle a b c) + cos (angle b c a) * cos (angle c a b)) * ((Z' * X') * (X' * Y')) =
      (cos (angle a b c) * (Y' * Z')) * X'^2 +
      (cos (angle b c a) * (Z' * X')) * (cos (angle c a b) * (X' * Y')) := by ring
  have R : sin (angle b c a) * sin (angle c a b) * ⟪b, c⟫ * ((Z' * X') * (X' * Y')) =
      (sin (angle b c a) * (Z' * X')) * (sin (angle c a b) * (X' * Y')) * ⟪b, c⟫ := by ring
  rw [L, R, c1, c2, c3, s2, s3, X, ← pow_two, G, gram]
  ring

/-- Step 1. The sum of the angles of a spherical triangle is greater than `π`. -/
theorem sum_gt {a b c : E3} (h : Triangle a b c) : π < angle a b c + angle b c a + angle c a b := by
  obtain ⟨a0, a1⟩ := angle_range _ _ _ h
  obtain ⟨b0, b1⟩ := angle_range _ _ _ h.rot
  obtain ⟨c0, c1⟩ := angle_range _ _ _ h.rot.rot
  by_contra! k
  have x1 : ⟪b, c⟫ < 1 := by nlinarith [h.rot.pos.1]
  have s := second h
  have p := mul_pos (sin_pos_of_pos_of_lt_pi b0 b1) (sin_pos_of_pos_of_lt_pi c0 c1)
  have lt : cos (angle a b c) < cos (π - (angle b c a + angle c a b)) := by
    rw [cos_pi_sub, cos_add]
    nlinarith
  have := (strictAntiOn_cos.lt_iff_gt ⟨a0.le, a1.le⟩ ⟨by linarith, by linarith⟩).mp lt
  linarith

/-- The determinant of the products `-cos α, -cos β, -cos γ` as a product of cosines. -/
lemma det_eq (α β γ : ℝ) : 1 - cos α^2 - cos β^2 - cos γ^2 - 2*cos α*cos β*cos γ =
    -4 * cos ((α+β+γ)/2) * cos ((α+β+γ)/2 - α) * cos ((α+β+γ)/2 - β) * cos ((α+β+γ)/2 - γ) := by
  set s := (α+β+γ)/2 with hs
  have e1 : 2 * cos s * cos (s-α) = cos (β+γ) + cos α := by
    have h1 : cos (β+γ) = cos s * cos (s-α) - sin s * sin (s-α) := by
      rw [← cos_add]; congr 1; rw [hs]; ring
    have h2 : cos α = cos s * cos (s-α) + sin s * sin (s-α) := by
      rw [← cos_sub]; congr 1; ring
    linear_combination -h1 - h2
  have e2 : 2 * cos (s-β) * cos (s-γ) = cos α + cos (β-γ) := by
    have h1 : cos α = cos (s-β) * cos (s-γ) - sin (s-β) * sin (s-γ) := by
      rw [← cos_add]; congr 1; rw [hs]; ring
    have h2 : cos (β-γ) = cos (s-γ) * cos (s-β) + sin (s-γ) * sin (s-β) := by
      rw [← cos_sub]; congr 1; ring
    linear_combination -h1 - h2
  have e : -4 * cos s * cos (s-α) * cos (s-β) * cos (s-γ) =
      -((2 * cos s * cos (s-α)) * (2 * cos (s-β) * cos (s-γ))) := by ring
  rw [e, e1, e2, cos_add, cos_sub]
  linear_combination -(sin γ^2) * sin_sq β - (1 - cos β^2) * sin_sq γ

/-- The determinant is positive for angles up to `π/2` with a sum above `π`. -/
lemma det_pos {α β γ : ℝ} (a0 : 0 < α) (b0 : 0 < β) (c0 : 0 < γ) (a1 : α ≤ π/2) (b1 : β ≤ π/2)
    (c1 : γ ≤ π/2) (h : π < α+β+γ) :
    0 < 1 - cos α^2 - cos β^2 - cos γ^2 - 2*cos α*cos β*cos γ := by
  rw [det_eq]
  have h0 : cos ((α+β+γ)/2) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have h1 : 0 < cos ((α+β+γ)/2 - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < cos ((α+β+γ)/2 - β) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 : 0 < cos ((α+β+γ)/2 - γ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (neg_pos.mpr h0)) h1) h2) h3
  linarith

lemma inner3 (x y : E3) : ⟪x, y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The angle at `a`, if the products of the corners are those of the second cosine law. -/
lemma angle_eq {a b c : E3} (h : Triangle a b c) {α β γ : ℝ} (ha : α ∈ Set.Ioo 0 π)
    (hb : β ∈ Set.Ioo 0 π) (hc : γ ∈ Set.Ioo 0 π)
    (M : 0 < 1 - cos α^2 - cos β^2 - cos γ^2 - 2*cos α*cos β*cos γ)
    (hx : ⟪b, c⟫ = (cos α + cos β*cos γ)/(sin β*sin γ))
    (hy : ⟪c, a⟫ = (cos β + cos γ*cos α)/(sin γ*sin α))
    (hz : ⟪a, b⟫ = (cos γ + cos α*cos β)/(sin α*sin β)) : angle a b c = α := by
  have sa := sin_pos_of_mem_Ioo ha
  have sb := sin_pos_of_mem_Ioo hb
  have sc := sin_pos_of_mem_Ioo hc
  have A := sin_sq α
  have B := sin_sq β
  have G := sin_sq γ
  obtain ⟨-, -, cs, -⟩ := cos_sin h
  set m := 1 - cos α^2 - cos β^2 - cos γ^2 - 2*cos α*cos β*cos γ with hm
  have Y : √(1 - ⟪c, a⟫^2) = √m/(sin γ*sin α) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √m/(sin γ*sin α)), div_pow, Real.sq_sqrt M.le, hy]
    congr 1; field_simp; rw [A, G, hm]; ring
  have Z : √(1 - ⟪a, b⟫^2) = √m/(sin α*sin β) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √m/(sin α*sin β)), div_pow, Real.sq_sqrt M.le, hz]
    congr 1; field_simp; rw [A, B, hm]; ring
  have mm : √m * √m = m := Real.mul_self_sqrt M.le
  have pm := Real.sqrt_pos.mpr M
  have e : ⟪b, c⟫ - ⟪c, a⟫ * ⟪a, b⟫ = cos α * (√m/(sin γ*sin α) * (√m/(sin α*sin β))) := by
    rw [div_mul_div_comm, mm, hx, hy, hz]; field_simp; rw [A, hm]; ring
  rw [Y, Z, e] at cs
  obtain ⟨p, q⟩ := angle_range _ _ _ h
  exact injOn_cos ⟨p.le, q.le⟩ ⟨ha.1.le, ha.2.le⟩ (mul_right_cancel₀ (by positivity) cs)

/-- Step 2, existence. The normals `n₁, n₂, n₃` of the sides are unit vectors with the products
`-cos α, -cos β, -cos γ`; the corners are the vectors of the dual basis with the length `1`. -/
theorem exists_triangle {α β γ : ℝ} (ha : α ∈ Set.Ioo 0 π) (hb : β ∈ Set.Ioo 0 π) (hc : γ ∈ Set.Ioo 0 π)
    (M : 0 < 1 - cos α^2 - cos β^2 - cos γ^2 - 2*cos α*cos β*cos γ) :
    ∃ a b c n₁ n₂ n₃ : E3, Triangle a b c ∧
      (⟪n₁, n₁⟫ = 1 ∧ ⟪n₂, n₂⟫ = 1 ∧ ⟪n₃, n₃⟫ = 1) ∧
      (⟪n₂, n₃⟫ = -cos α ∧ ⟪n₃, n₁⟫ = -cos β ∧ ⟪n₁, n₂⟫ = -cos γ) ∧
      (0 < ⟪a, n₁⟫ ∧ ⟪a, n₂⟫ = 0 ∧ ⟪a, n₃⟫ = 0) ∧ (⟪b, n₁⟫ = 0 ∧ 0 < ⟪b, n₂⟫ ∧ ⟪b, n₃⟫ = 0) ∧
      (⟪c, n₁⟫ = 0 ∧ ⟪c, n₂⟫ = 0 ∧ 0 < ⟪c, n₃⟫) ∧
      angle a b c = α ∧ angle b c a = β ∧ angle c a b = γ := by
  have sa := sin_pos_of_mem_Ioo ha
  have sb := sin_pos_of_mem_Ioo hb
  have sc := sin_pos_of_mem_Ioo hc
  have A := sin_sq α
  have B := sin_sq β
  have G := sin_sq γ
  set m := 1 - cos α^2 - cos β^2 - cos γ^2 - 2*cos α*cos β*cos γ with hm
  let u := (-cos α - cos β*cos γ)/sin γ
  let v := √m/sin γ
  have hv : 0 < v := div_pos (Real.sqrt_pos.mpr M) sc
  have hu : u * sin γ = -cos α - cos β*cos γ := div_mul_cancel₀ _ sc.ne'
  have hv2 : v^2 * sin γ^2 = m := by
    simp only [v]; rw [div_pow, Real.sq_sqrt M.le]; field_simp
  have uv : u^2 + v^2 = sin β^2 := by
    have v2 : v^2 = m/sin γ^2 := by simp only [v]; rw [div_pow, Real.sq_sqrt M.le]
    rw [v2]; simp only [u]; rw [div_pow, ← add_div, div_eq_iff (by positivity), B, G, hm]; ring
  let n₁ : E3 := !₂[1, 0, 0]
  let n₂ : E3 := !₂[-cos γ, sin γ, 0]
  let n₃ : E3 := !₂[-cos β, u, v]
  let a : E3 := !₂[sin γ*v/sin α, cos γ*v/sin α, (sin γ*cos β - cos γ*u)/sin α]
  let b : E3 := !₂[0, v/sin β, -u/sin β]
  let c : E3 := !₂[0, 0, 1]
  have g0 : a 0 = sin γ*v/sin α ∧ a 1 = cos γ*v/sin α ∧ a 2 = (sin γ*cos β - cos γ*u)/sin α := ⟨rfl, rfl, rfl⟩
  have g1 : b 0 = 0 ∧ b 1 = v/sin β ∧ b 2 = -u/sin β := ⟨rfl, rfl, rfl⟩
  have g2 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 1 := ⟨rfl, rfl, rfl⟩
  have k1 : n₁ 0 = 1 ∧ n₁ 1 = 0 ∧ n₁ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have k2 : n₂ 0 = -cos γ ∧ n₂ 1 = sin γ ∧ n₂ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have k3 : n₃ 0 = -cos β ∧ n₃ 1 = u ∧ n₃ 2 = v := ⟨rfl, rfl, rfl⟩
  clear_value a b c n₁ n₂ n₃ u v
  have p1 : ⟪a, n₁⟫ = sin γ*v/sin α := by rw [inner3, g0.1, g0.2.1, g0.2.2, k1.1, k1.2.1, k1.2.2]; ring
  have p2 : ⟪a, n₂⟫ = 0 := by rw [inner3, g0.1, g0.2.1, g0.2.2, k2.1, k2.2.1, k2.2.2]; ring
  have p3 : ⟪a, n₃⟫ = 0 := by rw [inner3, g0.1, g0.2.1, g0.2.2, k3.1, k3.2.1, k3.2.2]; ring
  have q1 : ⟪b, n₁⟫ = 0 := by rw [inner3, g1.1, g1.2.1, g1.2.2, k1.1, k1.2.1, k1.2.2]; ring
  have q2 : ⟪b, n₂⟫ = v*sin γ/sin β := by rw [inner3, g1.1, g1.2.1, g1.2.2, k2.1, k2.2.1, k2.2.2]; ring
  have q3 : ⟪b, n₃⟫ = 0 := by rw [inner3, g1.1, g1.2.1, g1.2.2, k3.1, k3.2.1, k3.2.2]; ring
  have r1 : ⟪c, n₁⟫ = 0 := by rw [inner3, g2.1, g2.2.1, g2.2.2, k1.1, k1.2.1, k1.2.2]; ring
  have r2 : ⟪c, n₂⟫ = 0 := by rw [inner3, g2.1, g2.2.1, g2.2.2, k2.1, k2.2.1, k2.2.2]; ring
  have r3 : ⟪c, n₃⟫ = v := by rw [inner3, g2.1, g2.2.1, g2.2.2, k3.1, k3.2.1, k3.2.2]; ring
  have one : ∀ {w : E3}, ⟪w, w⟫ = 1 → ‖w‖ = 1 := fun h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have ind : LinearIndependent ℝ ![a, b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fin.sum_univ_three] at hf
    change f 0 • a + f 1 • b + f 2 • c = 0 at hf
    have t : ∀ n : E3, f 0 * ⟪a, n⟫ + f 1 * ⟪b, n⟫ + f 2 * ⟪c, n⟫ = 0 := fun n => by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
        ← inner_add_left, hf, inner_zero_left]
    have t1 := t n₁
    have t2 := t n₂
    have t3 := t n₃
    rw [p1, q1, r1, mul_zero, mul_zero, add_zero, add_zero] at t1
    rw [p2, q2, r2, mul_zero, mul_zero, zero_add, add_zero] at t2
    rw [p3, q3, r3, mul_zero, mul_zero, zero_add, zero_add] at t3
    intro i; fin_cases i
    · exact (mul_eq_zero.mp t1).resolve_right (by positivity)
    · exact (mul_eq_zero.mp t2).resolve_right (by positivity)
    · exact (mul_eq_zero.mp t3).resolve_right hv.ne'
  have naa : ⟪a, a⟫ = 1 := by
    rw [inner3, g0.1, g0.2.1, g0.2.2]; field_simp
    linear_combination (cos γ^2) * uv - A + v^2 * G + (cos β^2) * G + (cos γ^2) * B - 2*cos γ*cos β*hu
      + hv2 - v^2 * G
  have nbb : ⟪b, b⟫ = 1 := by
    rw [inner3, g1.1, g1.2.1, g1.2.2]; field_simp; linear_combination uv
  have T : Triangle a b c := ⟨one naa, one nbb, one (by rw [inner3, g2.1, g2.2.1, g2.2.2]; ring), ind⟩
  have hx : ⟪b, c⟫ = (cos α + cos β*cos γ)/(sin β*sin γ) := by
    rw [inner3, g1.1, g1.2.1, g1.2.2, g2.1, g2.2.1, g2.2.2]; field_simp; linear_combination -hu
  have hy : ⟪c, a⟫ = (cos β + cos γ*cos α)/(sin γ*sin α) := by
    rw [inner3, g0.1, g0.2.1, g0.2.2, g2.1, g2.2.1, g2.2.2]; field_simp
    linear_combination (cos β) * G - cos γ * hu
  have hz : ⟪a, b⟫ = (cos γ + cos α*cos β)/(sin α*sin β) := by
    rw [inner3, g0.1, g0.2.1, g0.2.2, g1.1, g1.2.1, g1.2.2]; field_simp
    linear_combination (cos γ) * uv + cos γ * B - cos β * hu
  refine ⟨a, b, c, n₁, n₂, n₃, T, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨by rw [p1]; positivity, p2, p3⟩,
    ⟨q1, by rw [q2]; positivity, q3⟩, ⟨r1, r2, by rw [r3]; exact hv⟩,
    angle_eq T ha hb hc M hx hy hz, ?_, ?_⟩
  · rw [inner3, k1.1, k1.2.1, k1.2.2]; ring
  · rw [inner3, k2.1, k2.2.1, k2.2.2]; linear_combination G
  · rw [inner3, k3.1, k3.2.1, k3.2.2]; linear_combination uv + B
  · rw [inner3, k2.1, k2.2.1, k2.2.2, k3.1, k3.2.1, k3.2.2]; linear_combination hu
  · rw [inner3, k1.1, k1.2.1, k1.2.2, k3.1, k3.2.1, k3.2.2]; ring
  · rw [inner3, k1.1, k1.2.1, k1.2.2, k2.1, k2.2.1, k2.2.2]; ring
  · exact angle_eq T.rot hb hc ha (by linarith) hy hz hx
  · exact angle_eq T.rot.rot hc ha hb (by linarith) hz hx hy

/-- Step 2, uniqueness: two triangles with the same angles are exchanged by an orthogonal map,
since the products of their corners agree. -/
theorem unique {a b c a' b' c' : E3} (h : Triangle a b c) (h' : Triangle a' b' c')
    (h1 : angle a b c = angle a' b' c') (h2 : angle b c a = angle b' c' a')
    (h3 : angle c a b = angle c' a' b') : ∃ g : E3 ≃ₗᵢ[ℝ] E3, g a = a' ∧ g b = b' ∧ g c = c' := by
  have side : ∀ {a b c a' b' c' : E3}, Triangle a b c → Triangle a' b' c' →
      angle a b c = angle a' b' c' → angle b c a = angle b' c' a' →
      angle c a b = angle c' a' b' → ⟪b, c⟫ = ⟪b', c'⟫ := by
    intro a b c a' b' c' h h' h1 h2 h3
    have k := second h
    rw [h1, h2, h3, second h', ← h2, ← h3] at k
    obtain ⟨p, q⟩ := angle_range _ _ _ h.rot
    obtain ⟨p', q'⟩ := angle_range _ _ _ h.rot.rot
    exact (mul_left_cancel₀ (mul_pos (sin_pos_of_pos_of_lt_pi p q)
      (sin_pos_of_pos_of_lt_pi p' q')).ne' k).symm
  have bc := side h h' h1 h2 h3
  have ca := side h.rot h'.rot h2 h3 h1
  have ab := side h.rot.rot h'.rot.rot h3 h1 h2
  let B := basisOfLinearIndependentOfCardEqFinrank h.ind (by simp)
  let B' := basisOfLinearIndependentOfCardEqFinrank h'.ind (by simp)
  have hB : ∀ i, B i = ![a, b, c] i := fun i => by simp [B]
  have hB' : ∀ i, B' i = ![a', b', c'] i := fun i => by simp [B']
  have gr : ∀ i j, ⟪B' i, B' j⟫ = ⟪B i, B j⟫ := by
    intro i j
    rw [hB, hB, hB', hB']
    have := real_inner_comm a b
    have := real_inner_comm b c
    have := real_inner_comm c a
    have := real_inner_comm a' b'
    have := real_inner_comm b' c'
    have := real_inner_comm c' a'
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [h.na, h.nb, h.nc, h'.na, h'.nb, h'.nc]; done)
      | (simp; linarith)
  let L := B.equiv B' (Equiv.refl _)
  have LB : ∀ i, L (B i) = B' i := fun i => by simp [L]
  have pres : ∀ x y, ⟪L x, L y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, map_smul, LB, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gr]
  refine ⟨L.isometryOfInner pres, ?_, ?_, ?_⟩
  · have := LB 0; rwa [hB, hB'] at this
  · have := LB 1; rwa [hB, hB'] at this
  · have := LB 2; rwa [hB, hB'] at this

end Arche.Lessons.GeoPlane.SphereTriangle
