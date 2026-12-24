import Arche.Lessons.GeoPlane.Reflect
import Arche.Lessons.Hyperbolic.Triangles

/-! Distances and reflections in the hyperbolic plane as linear algebra. A point `z` of the upper half plane
is written as the vector `(|z|², Re z, 1)/Im z`; lines, distances and reflections are then given by
one bilinear form, as on the sphere. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Form
open Set Metric Topology Real Reflect UpperHalfPlane
open Arche.Lessons.Hyperbolic Arche.Lessons.Hyperbolic.Parallels
open scoped ComplexConjugate

abbrev V := Fin 3 → ℝ

/-- The bilinear form. -/
def L (u v : V) : ℝ := u 1 * v 1 - (u 0 * v 2 + u 2 * v 0)/2

/-- The point as a vector. -/
def vec (z : ℍ) : V := ![(z.re^2 + z.im^2)/z.im, z.re/z.im, 1/z.im]

lemma vec_apply (z : ℍ) : vec z 0 = (z.re^2 + z.im^2)/z.im ∧ vec z 1 = z.re/z.im ∧ vec z 2 = 1/z.im :=
  ⟨rfl, rfl, rfl⟩

lemma extV {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma L_comm (u v : V) : L u v = L v u := by unfold L; ring
lemma L_add (u v w : V) : L u (v + w) = L u v + L u w := by simp [L]; ring
lemma L_sub (u v w : V) : L u (v - w) = L u v - L u w := by simp [L]; ring
lemma L_smul (u v : V) (c : ℝ) : L u (c • v) = c * L u v := by simp [L]; ring
lemma L_zero (u : V) : L u 0 = 0 := by simp [L]
lemma L_cont (u : V) : Continuous (L u) := by unfold L; fun_prop

lemma vec_one (z : ℍ) : L (vec z) (vec z) = -1 := by
  have := z.im_pos
  simp only [L, vec_apply]; field_simp; ring

lemma vec_pos (z : ℍ) : 0 < vec z 2 := by rw [(vec_apply z).2.2]; exact one_div_pos.mpr z.im_pos

lemma vec_dist (z w : ℍ) : L (vec z) (vec w) = -cosh (dist z w) := by
  have := z.im_pos
  have := w.im_pos
  rw [cosh_dist']; simp only [L, vec_apply]; field_simp; ring

lemma vec_law (z w : ℍ) : L (vec z) (vec w) = -cosh (HalfPlane.distance z w) := by
  have := z.im_pos
  have := w.im_pos
  rw [(Geodesics.formula z w).2.2, vec_dist, cosh_dist, Geodesics.rhs, Complex.dist_eq]

lemma vec_inj {z w : ℍ} (h : vec z = vec w) : z = w := by
  have a := congrFun h 2
  have b := congrFun h 1
  rw [(vec_apply z).2.2, (vec_apply w).2.2, one_div, one_div, inv_inj] at a
  rw [(vec_apply z).2.1, (vec_apply w).2.1, a, div_left_inj₀ w.im_pos.ne'] at b
  exact UpperHalfPlane.ext (Complex.ext b a)

/-- The point that belongs to a multiple of its vector. -/
def toPoint (x : V) : ℍ := ofComplex ⟨x 1/x 2, √(-L x x)/x 2⟩

lemma point_coe {x : V} (h2 : 0 < x 2) (hx : L x x < 0) :
    (toPoint x : ℂ) = ⟨x 1/x 2, √(-L x x)/x 2⟩ := by
  rw [toPoint, ofComplex_apply_of_im_pos (div_pos (Real.sqrt_pos.mpr (by linarith)) h2)]

lemma vec_point {x : V} (h2 : 0 < x 2) (hx : L x x < 0) : vec (toPoint x) = (√(-L x x))⁻¹ • x := by
  have e := point_coe h2 hx
  have re : (toPoint x).re = x 1/x 2 := congrArg Complex.re e
  have im : (toPoint x).im = √(-L x x)/x 2 := congrArg Complex.im e
  have p := Real.sqrt_pos.mpr (show 0 < -L x x by linarith)
  have q := Real.sq_sqrt (show 0 ≤ -L x x by linarith)
  refine extV ?_ ?_ ?_
  · rw [(vec_apply _).1, re, im, Pi.smul_apply, smul_eq_mul, div_pow, div_pow, q]
    field_simp; simp only [L]; ring
  · rw [(vec_apply _).2.1, re, im, Pi.smul_apply, smul_eq_mul]; field_simp
  · rw [(vec_apply _).2.2, im, Pi.smul_apply, smul_eq_mul]; field_simp

lemma point_vec (z : ℍ) : toPoint (vec z) = z := vec_inj (by
  rw [vec_point (vec_pos z) (by rw [vec_one]; norm_num), vec_one]; simp)

lemma point_cont : ContinuousOn toPoint {x : V | 0 < x 2 ∧ L x x < 0} := by
  rw [isEmbedding_coe.continuousOn_iff]
  have : ContinuousOn (fun x : V => ((x 1/x 2 : ℝ) : ℂ) + ((√(-L x x)/x 2 : ℝ) : ℂ) * Complex.I)
      {x : V | 0 < x 2 ∧ L x x < 0} := by
    have c2 : ContinuousOn (fun x : V => x 2) {x : V | 0 < x 2 ∧ L x x < 0} := by fun_prop
    have ne : ∀ x ∈ {x : V | 0 < x 2 ∧ L x x < 0}, x 2 ≠ 0 := fun x hx => hx.1.ne'
    have cL : ContinuousOn (fun x : V => √(-L x x)) {x : V | 0 < x 2 ∧ L x x < 0} := by
      unfold L; fun_prop
    refine ContinuousOn.add ?_ (ContinuousOn.mul ?_ continuousOn_const)
    · exact Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) c2 ne)
    · exact Complex.continuous_ofReal.comp_continuousOn (cL.div c2 ne)
  refine this.congr fun x hx => ?_
  change (toPoint x : ℂ) = _
  rw [point_coe hx.1 hx.2]
  exact Complex.ext (by simp) (by simp)

/-- The reflection of the vectors. -/
def flipV (n x : V) : V := x - (2 * L n x) • n

lemma flipV_flipV {n : V} (hn : L n n = 1) (x : V) : flipV n (flipV n x) = x := by
  have : L n (flipV n x) = -L n x := by rw [flipV, L_sub, L_smul, hn]; ring
  rw [flipV, this, flipV]; module

lemma L_flipV {n : V} (hn : L n n = 1) (x y : V) : L (flipV n x) (flipV n y) = L x y := by
  rw [flipV, flipV, L_sub, L_smul, L_comm _ y, L_comm _ n, L_sub, L_sub, L_smul, L_smul, hn, L_comm y n, L_comm y x]
  ring

lemma flipV_pos {n : V} (hn : L n n = 1) (z : ℍ) : 0 < flipV n (vec z) 2 := by
  have y := z.im_pos
  have e : flipV n (vec z) 2 = ((n 2*z.re - n 1)^2 + (n 2*z.im)^2)/z.im := by
    simp only [flipV, L, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec_apply] at hn ⊢
    field_simp; linear_combination -hn
  rw [e]
  refine div_pos (lt_of_le_of_ne (by positivity) fun h => ?_) y
  have a : n 2*z.im = 0 := by nlinarith [sq_nonneg (n 2*z.re - n 1), sq_nonneg (n 2*z.im)]
  have a := (mul_eq_zero.mp a).resolve_right y.ne'
  rw [a] at h
  have b : n 1 = 0 := by nlinarith
  rw [L, a, b] at hn; norm_num at hn

/-- The reflection of the plane in the line with the unit normal `n`. -/
def mirror (n : V) (z : ℍ) : ℍ := toPoint (flipV n (vec z))

lemma vec_mirror {n : V} (hn : L n n = 1) (z : ℍ) : vec (mirror n z) = flipV n (vec z) := by
  have e : L (flipV n (vec z)) (flipV n (vec z)) = -1 := by rw [L_flipV hn, vec_one]
  rw [mirror, vec_point (flipV_pos hn z) (by rw [e]; norm_num), e]; simp

lemma mirror_mirror {n : V} (hn : L n n = 1) (z : ℍ) : mirror n (mirror n z) = z :=
  vec_inj (by rw [vec_mirror hn, vec_mirror hn, flipV_flipV hn])

def mir (n : V) (hn : L n n = 1) : ℍ ≃ᵢ ℍ where
  toFun := mirror n
  invFun := mirror n
  left_inv := mirror_mirror hn
  right_inv := mirror_mirror hn
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    apply cosh_strictMonoOn.injOn (dist_nonneg) (dist_nonneg)
    have := vec_dist (mirror n z) (mirror n w)
    rw [vec_mirror hn, vec_mirror hn, L_flipV hn, vec_dist] at this
    exact (neg_injective this).symm

/-- `s` is the reflection in the line `m`: `z ↦ 2c - z̄` for the vertical line over `c`, and the
inversion `z ↦ c + r²/(z̄ - c)` for the half circle with the centre `c` and the radius `r`. -/
def IsMirror (s : ℍ → ℍ) (m : Set ℍ) : Prop :=
  (∃ c : ℝ, m = vert c ∧ ∀ z : ℍ, (s z : ℂ) = 2*c - conj (z : ℂ)) ∨
  ∃ c r : ℝ, 0 < r ∧ m = circ c r ∧ ∀ z : ℍ, (s z : ℂ) = c + r^2/(conj (z : ℂ) - c)

/-- The reflection in a line has a unit normal. -/
lemma normal {s : ℍ → ℍ} {m : Set ℍ} (h : IsMirror s m) :
    ∃ n : V, L n n = 1 ∧ (∀ z, z ∈ m ↔ L n (vec z) = 0) ∧ ∀ z, s z = mirror n z := by
  have key : ∀ (n : V), L n n = 1 → ∀ (z : ℍ), (mirror n z : ℂ) =
      ⟨flipV n (vec z) 1/flipV n (vec z) 2, 1/flipV n (vec z) 2⟩ := fun n hn z => by
    have e : L (flipV n (vec z)) (flipV n (vec z)) = -1 := by rw [L_flipV hn, vec_one]
    rw [mirror, point_coe (flipV_pos hn z) (by rw [e]; norm_num), e]; simp
  rcases h with ⟨c, rfl, h⟩ | ⟨c, r, hr, rfl, h⟩
  · have hn : L ![2*c, 1, 0] ![2*c, 1, 0] = 1 := by simp [L]
    refine ⟨_, hn, fun z => ?_, fun z => UpperHalfPlane.ext ?_⟩
    · have y := z.im_pos
      change z.re = c ↔ _
      have : L ![2*c, 1, 0] (vec z) = (z.re - c)/z.im := by
        simp [L, vec]; field_simp
      rw [this, div_eq_zero_iff, or_iff_left y.ne', sub_eq_zero]
    · have y := z.im_pos
      rw [h, key _ hn]
      apply Complex.ext
      · simp [flipV, L, vec]; field_simp; ring
      · simp [flipV, L, vec]
  · have hn : L ![(c^2-r^2)/r, c/r, 1/r] ![(c^2-r^2)/r, c/r, 1/r] = 1 := by
      simp [L]; field_simp; ring
    refine ⟨_, hn, fun z => ?_, fun z => UpperHalfPlane.ext ?_⟩
    · have y := z.im_pos
      change (z.re-c)^2+z.im^2 = r^2 ↔ _
      have : L ![(c^2-r^2)/r, c/r, 1/r] (vec z) = (r^2 - ((z.re-c)^2+z.im^2))/(2*r*z.im) := by
        simp [L, vec]; field_simp; ring
      rw [this, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_comm]
    · have y := z.im_pos
      rw [h, key _ hn]
      have f2 : flipV ![(c^2-r^2)/r, c/r, 1/r] (vec z) 2 = ((z.re-c)^2+z.im^2)/(r^2*z.im) := by
        simp [flipV, L, vec]; field_simp; ring
      have f1 : flipV ![(c^2-r^2)/r, c/r, 1/r] (vec z) 1 =
          (c*((z.re-c)^2+z.im^2) + r^2*(z.re-c))/(r^2*z.im) := by
        simp [flipV, L, vec]; field_simp; ring
      have p : (z.re-c)^2+z.im^2 ≠ 0 := by positivity
      have ns : Complex.normSq (conj (z : ℂ) - c) = (z.re-c)^2+z.im^2 := by
        rw [Complex.normSq_apply]; simp; ring
      rw [f1, f2]
      apply Complex.ext
      · rw [Complex.add_re, Complex.div_re, ns]
        simp [← Complex.ofReal_pow]; field_simp
      · rw [Complex.add_im, Complex.div_im, ns]
        simp [← Complex.ofReal_pow]; field_simp

/-- Every line has its reflection, and it is an isometry. -/
theorem exists_mirror {m : Set ℍ} (h : Line m) : ∃ s : ℍ ≃ᵢ ℍ, IsMirror s m := by
  have : ∃ f : ℍ → ℍ, IsMirror f m := by
    rcases h with ⟨c, rfl⟩ | ⟨c, r, hr, rfl⟩
    · exact ⟨fun z => ⟨2*c - conj (z : ℂ), by simp [z.im_pos]⟩, .inl ⟨c, rfl, fun z => rfl⟩⟩
    · refine ⟨fun z => ⟨c + r^2/(conj (z : ℂ) - c), ?_⟩, .inr ⟨c, r, hr, rfl, fun z => rfl⟩⟩
      have y := z.im_pos
      have ns : Complex.normSq (conj (z : ℂ) - c) = (z.re-c)^2+z.im^2 := by
        rw [Complex.normSq_apply]; simp; ring
      have e : (c + r^2/(conj (z : ℂ) - c) : ℂ).im = r^2*z.im/((z.re-c)^2+z.im^2) := by
        rw [Complex.add_im, Complex.div_im, ns]
        simp [← Complex.ofReal_pow]; ring
      rw [e]; positivity
  obtain ⟨f, hf⟩ := this
  obtain ⟨n, hn, -, e⟩ := normal hf
  refine ⟨mir n hn, ?_⟩
  rwa [show (mir n hn : ℍ → ℍ) = f from funext fun z => (e z).symm]

/-- The vector orthogonal to two vectors. -/
def cro (u w : V) : V := ![-2*(u 0*w 1-u 1*w 0), u 2*w 0-u 0*w 2, -2*(u 1*w 2-u 2*w 1)]

lemma cro_apply (u w : V) : cro u w 0 = -2*(u 0*w 1-u 1*w 0) ∧ cro u w 1 = u 2*w 0-u 0*w 2 ∧
    cro u w 2 = -2*(u 1*w 2-u 2*w 1) := ⟨rfl, rfl, rfl⟩

lemma cro_cro (a b c : V) : L (cro c a) (cro a b) = -4 * (L a b * L a c - L b c * L a a) := by
  simp only [L, cro_apply]; ring

end Arche.Lessons.GeoPlane.Form
