import Mathlib
import Arche.Lessons.ComplexAnalysis.Goursat
import Arche.Lessons.ComplexAnalysis.Removable

open Filter Set Metric Topology Complex
noncomputable section
namespace Arche.Lessons.Conformal.SquareCauchy
open ComplexAnalysis.Primitive ComplexAnalysis.Goursat

variable {U : Set ℂ} {f g : ℂ → ℂ} {a z : ℂ} {δ : ℝ}

/-- The closed square with the lower left corner `a` and the side `δ`. -/
def Q (a : ℂ) (δ : ℝ) : Set ℂ := Icc a.re (a.re+δ) ×ℂ Icc a.im (a.im+δ)

/-- Its interior. -/
def O (a : ℂ) (δ : ℝ) : Set ℂ := Ioo a.re (a.re+δ) ×ℂ Ioo a.im (a.im+δ)

/-- The integral along the boundary of the square, anticlockwise. -/
def around (g : ℂ → ℂ) (a : ℂ) (δ : ℝ) : ℂ :=
  seg g a (a+δ) + seg g (a+δ) (a+δ+δ*I) + seg g (a+δ+δ*I) (a+δ*I) + seg g (a+δ*I) a

lemma cvx (a : ℂ) (δ : ℝ) : Convex ℝ (Q a δ) :=
  ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)

lemma corners (hδ : 0 < δ) (a : ℂ) :
    a ∈ Q a δ ∧ a+δ ∈ Q a δ ∧ a+δ+δ*I ∈ Q a δ ∧ a+δ*I ∈ Q a δ := by
  simp [Q, mem_reProdIm, hδ.le]

lemma lineDeriv (x y : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (AffineMap.lineMap x y t : ℂ)) (y-x) t :=
  AffineMap.hasDerivAt_lineMap

lemma lineCont (x y : ℂ) : Continuous fun t : ℝ => (AffineMap.lineMap x y t : ℂ) :=
  continuous_iff_continuousAt.mpr fun t => (lineDeriv x y t).continuousAt

lemma onSegment (x y : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (AffineMap.lineMap x y t : ℂ) ∈ segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  exact mem_image_of_mem _ ht

lemma segCongr {x y : ℂ} (h : ∀ w ∈ segment ℝ x y, f w = g w) : seg f x y = seg g x y := by
  unfold seg
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact h _ (onSegment x y ht)

lemma segInt {x y : ℂ} (h : ContinuousOn f (segment ℝ x y)) :
    IntervalIntegrable (fun t : ℝ => f (AffineMap.lineMap x y t)) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact h.comp (lineCont x y).continuousOn fun t ht => onSegment x y ht

/-- A square consists of two triangles, so Goursat's theorem holds for it. -/
lemma goursatSquare (hδ : 0 < δ) (o : IsOpen U) (d : DifferentiableOn ℂ g U)
    (sub : Q a δ ⊆ U) : around g a δ = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := corners hδ a
  have tri (T : Tri) (hx : T.x ∈ Q a δ) (hy : T.y ∈ Q a δ) (hz : T.z ∈ Q a δ) : T.J g = 0 := by
    refine goursat U o a (sub h1) g d.continuousOn (fun w hw _ => d w hw) T
      ((convexHull_min ?_ (cvx a δ)).trans sub)
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hx, hy, hz⟩
  have A := tri ⟨a, a+δ, a+δ+δ*I⟩ h1 h2 h3
  have B := tri ⟨a, a+δ+δ*I, a+δ*I⟩ h1 h3 h4
  simp only [Tri.J] at A B
  rw [reverseSeg g a] at A
  unfold around
  linear_combination A + B

/-- A side on which `e (w - z)` has a positive real part. -/
lemma halfPlane {x y e : ℂ} (hx : 0 < (e*(x-z)).re) (hy : 0 < (e*(y-z)).re) :
    ∀ w ∈ segment ℝ x y, 0 < (e*(w-z)).re := by
  rintro w ⟨s, t, hs, ht, st, rfl⟩
  have e1 : e*(s • x + t • y - z) = s • (e*(x-z)) + t • (e*(y-z)) := by
    have : (s : ℂ) + t = 1 := by exact_mod_cast st
    simp only [real_smul]
    linear_combination (e*z) * this
  rw [e1, add_re, smul_re, smul_re, smul_eq_mul, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at st
    simpa [st] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hs hx) (mul_nonneg ht hy.le)

/-- Along such a side a logarithm of `w - z` is a primitive of `1/(w-z)`. -/
lemma sideLog {x y e : ℂ} (hx : 0 < (e*(x-z)).re) (hy : 0 < (e*(y-z)).re) :
    seg (fun w => 1/(w-z)) x y = log (e*(y-z)) - log (e*(x-z)) := by
  have half := halfPlane hx hy
  have ne (w : ℂ) (hw : w ∈ segment ℝ x y) : e ≠ 0 ∧ w - z ≠ 0 :=
    mul_ne_zero_iff.mp fun k => by simpa [k] using half w hw
  have D (w : ℂ) (hw : w ∈ segment ℝ x y) :
      HasDerivAt (fun w => log (e*(w-z))) (1/(w-z)) w := by
    have i : HasDerivAt (fun w => e*(w-z)) e w := by
      simpa using ((hasDerivAt_id' w).sub_const z).const_mul e
    convert i.clog (.inl (half w hw)) using 1
    obtain ⟨n1, n2⟩ := ne w hw
    field_simp
  have c : ContinuousOn (fun w => 1/(w-z)) (segment ℝ x y) :=
    continuousOn_const.div (by fun_prop) fun w hw => (ne w hw).2
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => log (e*((AffineMap.lineMap x y t : ℂ)-z)))
    (f' := fun t : ℝ => 1/((AffineMap.lineMap x y t : ℂ)-z) * (y-x))
    (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact ((D _ (onSegment x y ht)).scomp t (lineDeriv x y t)).congr_deriv
        (by rw [smul_eq_mul, mul_comm]))
    ((segInt c).mul_const _)
  rw [intervalIntegral.integral_mul_const] at F
  simpa [seg] using F

/-- A quarter turn adds `π/2` to the angle. -/
lemma quarter {u : ℂ} (h : 0 < u.re) (k : 0 < (I*u).re) :
    log (I*u) = log u + Real.pi/2*I := by
  have im : u.im < 0 := by simpa using k
  have n : u ≠ 0 := by rintro rfl; simp at h
  have a1 := arg_neg_iff.mpr im
  have a2 := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl h))).1
  rw [log_mul I_ne_zero n, log_I, add_comm]
  rw [arg_I]
  constructor <;> linarith [Real.pi_pos]

/-- The integral of `1/(w-z)` around a square is `2πi` if `z` lies inside. -/
lemma winding (hz : z ∈ O a δ) : around (fun w => 1/(w-z)) a δ = 2*Real.pi*I := by
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := hz
  have A1 : 0 < (I*(a-z)).re := by simpa using i1
  have B1 : 0 < (I*(a+δ-z)).re := by simpa using i1
  have B2 : 0 < (1*(a+δ-z)).re := by simpa using r2
  have C2 : 0 < (1*(a+δ+δ*I-z)).re := by simpa using r2
  have C3 : 0 < (-I*(a+δ+δ*I-z)).re := by simpa using i2
  have D3 : 0 < (-I*(a+δ*I-z)).re := by simpa using i2
  have D4 : 0 < (-1*(a+δ*I-z)).re := by simpa using r1
  have A4 : 0 < (-1*(a-z)).re := by simpa using r1
  rw [around, sideLog A1 B1, sideLog B2 C2, sideLog C3 D3, sideLog D4 A4]
  have t (u : ℂ) : I*(I*u) = -1*u := by rw [← mul_assoc, I_mul_I]
  have t' (u : ℂ) : I*(-I*u) = 1*u := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg]
  have t'' (u : ℂ) : I*(-1*u) = -I*u := by ring
  have qA := quarter A1 (by rw [t]; exact A4)
  have qB := quarter B2 (by rw [one_mul]; exact B1)
  have qC := quarter C3 (by rw [t']; exact C2)
  have qD := quarter D4 (by rw [t'']; exact D3)
  rw [t] at qA
  rw [one_mul] at qB
  rw [t'] at qC
  rw [t''] at qD
  rw [qA, qB, qC, qD, one_mul]
  ring

/-- Cauchy's formula for a square and a point inside. -/
lemma own (hδ : 0 < δ) (o : IsOpen U) (d : DifferentiableOn ℂ f U) (sub : Q a δ ⊆ U)
    (hz : z ∈ O a δ) : around (fun w => f w/(w-z)) a δ = 2*Real.pi*I * f z := by
  have zU : z ∈ U := sub ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  -- the quotient of differences has a holomorphic extension `F`
  have dq : DifferentiableOn ℂ (fun w => (f w - f z)/(w-z)) (U \ {z}) :=
    ((d.mono sdiff_subset).sub_const _).div (by fun_prop) fun w hw => sub_ne_zero.mpr hw.2
  have bd : ComplexAnalysis.Removable.BoundedNear (fun w => (f w - f z)/(w-z)) z := by
    have s := hasDerivAt_iff_tendsto_slope.mp (d.differentiableAt (o.mem_nhds zU)).hasDerivAt
    refine ⟨‖deriv f z‖ + 1, ?_⟩
    filter_upwards [s.norm.eventually (gt_mem_nhds (lt_add_one _))] with w hw
    rw [slope_def_field] at hw
    exact hw.le
  obtain ⟨F, dF, eF⟩ := (ComplexAnalysis.Removable.removable o zU dq).1 bd
  have zero := goursatSquare hδ o dF sub
  have W := winding hz
  obtain ⟨h1, h2, h3, h4⟩ := corners hδ a
  have side {x y e : ℂ} (xQ : x ∈ Q a δ) (yQ : y ∈ Q a δ)
      (hx : 0 < (e*(x-z)).re) (hy : 0 < (e*(y-z)).re) :
      seg (fun w => f w/(w-z)) x y = seg F x y + f z * seg (fun w => 1/(w-z)) x y := by
    have inU : segment ℝ x y ⊆ U := ((cvx a δ).segment_subset xQ yQ).trans sub
    have ne (w : ℂ) (hw : w ∈ segment ℝ x y) : w - z ≠ 0 :=
      right_ne_zero_of_mul (a := e) fun k => by simpa [k] using halfPlane hx hy w hw
    have c : ContinuousOn (fun w => 1/(w-z)) (segment ℝ x y) :=
      continuousOn_const.div (by fun_prop) ne
    rw [segCongr (g := fun w => F w + f z * (1/(w-z))) fun w hw => by
      rw [eF ⟨inU hw, sub_ne_zero.mp (ne w hw)⟩]
      have := ne w hw
      field_simp
      ring]
    unfold seg
    rw [intervalIntegral.integral_add (segInt (dF.continuousOn.mono inU))
      ((segInt c).const_mul _), intervalIntegral.integral_const_mul]
    ring
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := hz
  have s1 := side (e := I) h1 h2 (by simpa using i1) (by simpa using i1)
  have s2 := side (e := 1) h2 h3 (by simpa using r2) (by simpa using r2)
  have s3 := side (e := -I) h3 h4 (by simpa using i2) (by simpa using i2)
  have s4 := side (e := -1) h4 h1 (by simpa using r1) (by simpa using r1)
  unfold around at zero W ⊢
  rw [s1, s2, s3, s4]
  linear_combination zero + f z * W

/-- For a point outside the square the integral of `f(w)/(w-z)` is `0`. -/
lemma other (hδ : 0 < δ) (o : IsOpen U) (d : DifferentiableOn ℂ f U) (sub : Q a δ ⊆ U)
    (hz : z ∉ Q a δ) : around (fun w => f w/(w-z)) a δ = 0 :=
  goursatSquare hδ (o.sdiff isClosed_singleton)
    ((d.mono sdiff_subset).div (by fun_prop) fun _ hw => sub_ne_zero.mpr hw.2)
    fun w hw => ⟨sub hw, fun e => hz (e ▸ hw)⟩

end Arche.Lessons.Conformal.SquareCauchy
