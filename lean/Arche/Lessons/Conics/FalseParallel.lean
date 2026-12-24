import Arche.Lessons.Conics.Focal
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# A curve at constant distance from an ellipse is not an ellipse

Certificate for `geo.conics.false-parallel.witness`, with `a = 2`, `b = 1` and `w = 1`. An
ellipse in any position is the image of the unit circle under an affine bijection.
-/

namespace Arche.Lessons.Conics.FalseParallel

open Real Metric Arche.Lessons.Conics.Focal
open scoped RealInnerProductSpace

/-- An ellipse in any position: the image of the unit circle under an affine bijection. -/
def IsEllipse (S : Set Plane) : Prop := ∃ A : Plane ≃ᵃ[ℝ] Plane, S = A '' sphere 0 1

/-- The points outside the ellipse with the half axes `a`, `b` at the distance `w` from it. -/
def parallel (a b w : ℝ) : Set Plane :=
  {X | 1 < X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 ∧ infDist X (ellipse a b) = w}

/-- `geo.conics.false-parallel`, the claim that is refuted. -/
def Claim : Prop := ∀ a b w : ℝ, 0 < b → b < a → 0 < w → IsEllipse (parallel a b w)

theorem mem_sphere_iff (X : Plane) : X ∈ sphere (0 : Plane) 1 ↔ X 0 ^ 2 + X 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- The definition of `IsEllipse` covers the ellipses with the equation of the claim. -/
theorem isEllipse_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsEllipse (ellipse a b) := by
  let L : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun X => !₂[a * X 0, b * X 1]
      invFun := fun X => !₂[X 0 / a, X 1 / b]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r X => by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun X => by ext i; fin_cases i <;> simp [ha.ne', hb.ne']
      right_inv := fun X => by ext i; fin_cases i <;> simp <;> field_simp }
  refine ⟨L.toAffineEquiv, ?_⟩
  ext X
  constructor
  · intro hX
    have hX : X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2 = 1 := hX
    refine ⟨L.symm X, (mem_sphere_iff _).2 ?_, L.apply_symm_apply X⟩
    change (X 0 / a) ^ 2 + (X 1 / b) ^ 2 = 1
    rw [div_pow, div_pow, hX]
  · rintro ⟨Y, hY, rfl⟩
    rw [mem_sphere_iff] at hY
    change (a * Y 0) ^ 2 / a ^ 2 + (b * Y 1) ^ 2 / b ^ 2 = 1
    field_simp
    exact hY

theorem inner_eq (X : Plane) (p q : ℝ) : ⟪X, !₂[p, q]⟫ = X 0 * p + X 1 * q := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The half plane: if the ellipse with its inside lies in `⟨X, ν⟩ ≤ h` and touches the border
in `M`, then `M + ν` is outside and has the distance `1` from the ellipse. -/
theorem half_plane {ν M : Plane} {h : ℝ} (hν : ‖ν‖ = 1)
    (hin : ∀ X : Plane, X 0 ^ 2 / 2 ^ 2 + X 1 ^ 2 / 1 ^ 2 ≤ 1 → ⟪X, ν⟫ ≤ h)
    (hM : M ∈ ellipse 2 1) (hMh : ⟪M, ν⟫ = h) : M + ν ∈ parallel 2 1 1 := by
  have hval : ⟪M + ν, ν⟫ = h + 1 := by
    rw [inner_add_left, hMh, real_inner_self_eq_norm_sq, hν]; norm_num
  constructor
  · by_contra hcon
    have := hin _ (not_lt.1 hcon)
    linarith
  · apply le_antisymm
    · refine (infDist_le_dist_of_mem hM).trans (le_of_eq ?_)
      rw [dist_eq_norm, add_sub_cancel_left, hν]
    · refine (le_infDist ⟨M, hM⟩).2 fun Y hY => ?_
      have h1 : ⟪Y, ν⟫ ≤ h := hin Y (le_of_eq hY)
      calc (1 : ℝ) ≤ ⟪M + ν - Y, ν⟫ := by rw [inner_sub_left, hval]; linarith
        _ ≤ ‖M + ν - Y‖ * ‖ν‖ := real_inner_le_norm _ _
        _ = dist (M + ν) Y := by rw [hν, mul_one, dist_eq_norm]

/-- The curve is symmetric in both axes. -/
theorem symmetric {x y : ℝ} (h : (!₂[x, y] : Plane) ∈ parallel 2 1 1) {e e' : ℝ}
    (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) : (!₂[e * x, e' * y] : Plane) ∈ parallel 2 1 1 := by
  have hx (t : ℝ) : (e * t) ^ 2 = t ^ 2 := by rw [mul_pow, he, one_mul]
  have hy (t : ℝ) : (e' * t) ^ 2 = t ^ 2 := by rw [mul_pow, he', one_mul]
  -- the reflection does not increase the distance, and it is its own inverse
  have key : ∀ x y : ℝ, infDist (!₂[e * x, e' * y] : Plane) (ellipse 2 1) ≤
      infDist (!₂[x, y] : Plane) (ellipse 2 1) := by
    intro x y
    have hne : (ellipse 2 1).Nonempty := ⟨!₂[0, 1], by simp [ellipse]⟩
    refine (le_infDist hne).2 fun Y hY => ?_
    have hY' : (!₂[e * Y 0, e' * Y 1] : Plane) ∈ ellipse 2 1 := by
      change (e * Y 0) ^ 2 / 2 ^ 2 + (e' * Y 1) ^ 2 / 1 ^ 2 = 1
      rw [hx, hy]; exact hY
    refine (infDist_le_dist_of_mem hY').trans (le_of_eq ?_)
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_comm, dist_sq]
    change (e * x - e * Y 0) ^ 2 + (e' * y - e' * Y 1) ^ 2 = _
    rw [← mul_sub, ← mul_sub, hx, hy]; ring
  obtain ⟨h1, h2⟩ := h
  constructor
  · change 1 < (e * x) ^ 2 / 2 ^ 2 + (e' * y) ^ 2 / 1 ^ 2
    rw [hx, hy]; exact h1
  · refine le_antisymm ((key x y).trans h2.le) ?_
    have := key (e * x) (e' * y)
    rwa [← mul_assoc, ← mul_assoc, ← sq, ← sq, he, he', one_mul, one_mul, h2] at this

/-- The first coordinate `ξ` of the point in (c). -/
noncomputable def xi : ℝ := 4 / √5 + 1 / √2

/-- The second coordinate `η` of the point in (c). -/
noncomputable def eta : ℝ := 1 / √5 + 1 / √2

/-- The points in (a): `M = (2, 0)` and `ν = (1, 0)`. -/
theorem points_a : (!₂[3, 0] : Plane) ∈ parallel 2 1 1 ∧
    (!₂[-3, 0] : Plane) ∈ parallel 2 1 1 := by
  have h : (!₂[3, 0] : Plane) ∈ parallel 2 1 1 := by
    have := half_plane (ν := !₂[1, 0]) (M := !₂[2, 0]) (h := 2)
      (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])
      (fun X hX => by rw [inner_eq]; nlinarith [sq_nonneg (X 1)])
      (by simp [ellipse]) (by rw [inner_eq]; simp)
    convert this using 1
    ext i; fin_cases i <;> norm_num
  exact ⟨h, by simpa using symmetric h (e := -1) (e' := 1) (by norm_num) (by norm_num)⟩

/-- The points in (b): `M = (0, 1)` and `ν = (0, 1)`. -/
theorem points_b : (!₂[0, 2] : Plane) ∈ parallel 2 1 1 ∧
    (!₂[0, -2] : Plane) ∈ parallel 2 1 1 := by
  have h : (!₂[0, 2] : Plane) ∈ parallel 2 1 1 := by
    have := half_plane (ν := !₂[0, 1]) (M := !₂[0, 1]) (h := 1)
      (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])
      (fun X hX => by rw [inner_eq]; nlinarith [sq_nonneg (X 0)])
      (by simp [ellipse]) (by rw [inner_eq]; simp)
    convert this using 1
    ext i; fin_cases i <;> norm_num
  exact ⟨h, by simpa using symmetric h (e := 1) (e' := -1) (by norm_num) (by norm_num)⟩

/-- The points in (c): `M = (4, 1)/√5` and `ν = (1, 1)/√2`, where `(x + y)² ≤ 5` on the
ellipse. The last two points are those that symmetry adds. -/
theorem points_c : (!₂[xi, eta] : Plane) ∈ parallel 2 1 1 ∧
    (!₂[xi, -eta] : Plane) ∈ parallel 2 1 1 ∧ (!₂[-xi, eta] : Plane) ∈ parallel 2 1 1 ∧
    (!₂[-xi, -eta] : Plane) ∈ parallel 2 1 1 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have p5 : 0 < √5 := by positivity
  have p2 : 0 < √2 := by positivity
  have h : (!₂[xi, eta] : Plane) ∈ parallel 2 1 1 := by
    have := half_plane (ν := !₂[1 / √2, 1 / √2]) (M := !₂[4 / √5, 1 / √5]) (h := √5 / √2)
      (by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, h2]; norm_num)
      (fun X hX => by
        have hs : X 0 + X 1 ≤ √5 := by
          apply le_sqrt_of_sq_le
          nlinarith [sq_nonneg (X 0 - 4 * X 1)]
        rw [inner_eq, ← add_mul, mul_one_div]
        gcongr)
      (by
        change (4 / √5) ^ 2 / 2 ^ 2 + (1 / √5) ^ 2 / 1 ^ 2 = 1
        rw [div_pow, div_pow, h5]; norm_num)
      (by
        rw [inner_eq]
        change 4 / √5 * (1 / √2) + 1 / √5 * (1 / √2) = √5 / √2
        field_simp
        linarith)
    convert this using 1
    ext i; fin_cases i <;> simp [xi, eta]
  have flip : ∀ e e' : ℝ, e ^ 2 = 1 → e' ^ 2 = 1 →
      (!₂[e * xi, e' * eta] : Plane) ∈ parallel 2 1 1 := fun e e' he he' => symmetric h he he'
  have f1 := flip 1 (-1) (by norm_num) (by norm_num)
  have f2 := flip (-1) 1 (by norm_num) (by norm_num)
  have f3 := flip (-1) (-1) (by norm_num) (by norm_num)
  rw [one_mul, neg_one_mul] at f1 f2
  rw [neg_one_mul, neg_one_mul] at f3
  exact ⟨h, f1, f2, f3⟩

/-- `ξ²/9 + η²/4 = 211/360 + 25/(18√10) > 1`. -/
theorem fifth_point : xi ^ 2 / 9 + eta ^ 2 / 4 = 211 / 360 + 25 / (18 * √10) ∧
    1 < xi ^ 2 / 9 + eta ^ 2 / 4 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h10 : √10 = √5 * √2 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have p10 : 0 < √10 := by positivity
  have e1 : xi ^ 2 = 37 / 10 + 8 / √10 := by
    rw [xi, add_sq, div_pow, div_pow, h5, h2, h10]; field_simp; ring
  have e2 : eta ^ 2 = 7 / 10 + 2 / √10 := by
    rw [eta, add_sq, div_pow, div_pow, h5, h2, h10]; field_simp; ring
  have e : xi ^ 2 / 9 + eta ^ 2 / 4 = 211 / 360 + 25 / (18 * √10) := by
    rw [e1, e2]; field_simp; ring
  refine ⟨e, ?_⟩
  have hlt : √10 < 500 / 149 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have : 149 / 360 < 25 / (18 * √10) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  rw [e]; linarith

/-- No conic contains the curve: a polynomial of degree at most two that is `0` on it has only
the coefficients `0`. -/
theorem no_conic {α β γ δ ε φ : ℝ}
    (h : ∀ X ∈ parallel 2 1 1, α * X 0 ^ 2 + β * X 1 ^ 2 + γ * (X 0 * X 1) + δ * X 0 +
      ε * X 1 + φ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 ∧ ε = 0 ∧ φ = 0 := by
  have ev : ∀ x y : ℝ, (!₂[x, y] : Plane) ∈ parallel 2 1 1 →
      α * x ^ 2 + β * y ^ 2 + γ * (x * y) + δ * x + ε * y + φ = 0 := by
    intro x y hx
    have e0 : (!₂[x, y] : Plane) 0 = x := rfl
    have e1 : (!₂[x, y] : Plane) 1 = y := rfl
    have := h _ hx
    rwa [e0, e1] at this
  have a1 := ev _ _ points_a.1
  have a2 := ev _ _ points_a.2
  have b1 := ev _ _ points_b.1
  have b2 := ev _ _ points_b.2
  have c1 := ev _ _ points_c.1
  have c2 := ev _ _ points_c.2.1
  have hδ : δ = 0 := by linarith
  have hα : 9 * α = -φ := by linarith
  have hε : ε = 0 := by linarith
  have hβ : 4 * β = -φ := by linarith
  have hpos : 0 < xi * eta := by unfold xi eta; positivity
  have hγ : γ = 0 := by
    have : γ * (xi * eta) = 0 := by rw [hε] at c1 c2; linarith
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hf : -φ * (xi ^ 2 / 9 + eta ^ 2 / 4 - 1) = 0 := by
    rw [hγ, hδ, hε] at c1
    linear_combination c1 - xi ^ 2 / 9 * hα - eta ^ 2 / 4 * hβ
  have hφ : φ = 0 := by
    have := (mul_eq_zero.1 hf).resolve_right (by linarith [fifth_point.2])
    linarith
  exact ⟨by linarith, by linarith, hγ, hδ, hε, hφ⟩

/-- An affine map of the plane in coordinates. -/
theorem affine_coordinates (B : Plane ≃ᵃ[ℝ] Plane) (i : Fin 2) :
    ∃ p q r : ℝ, ∀ X, B X i = p * X 0 + q * X 1 + r := by
  refine ⟨B.linear !₂[1, 0] i, B.linear !₂[0, 1] i, B 0 i, fun X => ?_⟩
  have hX : X = X 0 • (!₂[1, 0] : Plane) + X 1 • (!₂[0, 1] : Plane) := by
    ext j; fin_cases j <;> simp
  have h1 : B X = B.linear X + B 0 := by
    have := B.map_vadd 0 X
    simpa using this
  have h2 : B.linear X = X 0 • B.linear !₂[1, 0] + X 1 • B.linear !₂[0, 1] := by
    conv_lhs => rw [hX]
    rw [map_add, map_smul, map_smul]
  rw [h1, h2]
  simp [mul_comm]

/-- An ellipse is the zero set of a polynomial of degree two, so the curve is not contained in
an ellipse. -/
theorem not_subset {S : Set Plane} (hS : IsEllipse S) : ¬ parallel 2 1 1 ⊆ S := by
  rintro hsub
  obtain ⟨A, rfl⟩ := hS
  obtain ⟨p, q, r, h0⟩ := affine_coordinates A.symm 0
  obtain ⟨p', q', r', h1⟩ := affine_coordinates A.symm 1
  -- the polynomial `|A⁻¹X|² - 1`
  have hpoly : ∀ X : Plane, (A.symm X) 0 ^ 2 + (A.symm X) 1 ^ 2 - 1 =
      (p ^ 2 + p' ^ 2) * X 0 ^ 2 + (q ^ 2 + q' ^ 2) * X 1 ^ 2 +
        2 * (p * q + p' * q') * (X 0 * X 1) + 2 * (p * r + p' * r') * X 0 +
        2 * (q * r + q' * r') * X 1 + (r ^ 2 + r' ^ 2 - 1) := by
    intro X; rw [h0, h1]; ring
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := no_conic (fun X hX => by
    rw [← hpoly X]
    obtain ⟨Y, hY, rfl⟩ := hsub hX
    rw [A.symm_apply_apply, (mem_sphere_iff Y).1 hY, sub_self])
  -- it is `-1` at the centre
  have hc := hpoly (A 0)
  rw [z1, z2, z3, z4, z5, z6, A.symm_apply_apply] at hc
  norm_num at hc

/-- `geo.conics.false-parallel.witness`: the claim is false. -/
theorem false_parallel : ¬ Claim := fun h =>
  not_subset (h 2 1 1 one_pos one_lt_two one_pos) subset_rfl

end Arche.Lessons.Conics.FalseParallel
