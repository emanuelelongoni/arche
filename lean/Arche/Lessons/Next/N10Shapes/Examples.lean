import Arche.Lessons.Triangles.Feuerbach
import Arche.Lessons.Triangles.Simson
import Arche.Lessons.PlaneGeometry.Fermat
import Mathlib.Analysis.Complex.Isometry

/-!
# Two triangles

The examples `geo.shapes.eg-13-14-15` and `geo.shapes.eg-three-roads`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Examples
open Complex ComplexConjugate Triangles.Centres Triangles.Simson Triangles.Feuerbach
open scoped EuclideanGeometry

lemma dist_of {z w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : (z.re - w.re)^2 + (z.im - w.im)^2 = r^2) :
    dist z w = r := by
  rw [← sq_eq_sq₀ dist_nonneg hr, dist_sq, h]

/-! ## The sides thirteen, fourteen and fifteen -/

def A : ℂ := ⟨5, 12⟩
def B : ℂ := ⟨0, 0⟩
def C : ℂ := ⟨14, 0⟩
def G : ℂ := ⟨19/3, 4⟩
def O : ℂ := ⟨7, 33/8⟩
def H : ℂ := ⟨5, 15/4⟩
def N : ℂ := ⟨6, 63/16⟩
def J : ℂ := ⟨6, 4⟩

lemma dAB : dist A B = 13 := dist_of (by norm_num) (by norm_num [A, B])
lemma dBC : dist B C = 14 := dist_of (by norm_num) (by norm_num [C, B])
lemma dCA : dist C A = 15 := dist_of (by norm_num) (by norm_num [A, C])

lemma detABC : det A B C = 168 := by norm_num [det, A, B, C]

lemma tri : Triangle A B C := by rw [triangle_iff, detABC]; norm_num

lemma circum : IsCircumcircle A B C O (65/8) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine dist_of (by norm_num) ?_ <;> norm_num [A, B, C, O]

lemma nine : IsNinePoint A B C N (65/16) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine dist_of (by norm_num) ?_ <;> norm_num [A, B, C, N]

lemma lines : lineDist J B C = 4 ∧ lineDist J C A = 4 ∧ lineDist J A B = 4 := by
  rw [lineDist_eq tri.rot.ne, lineDist_eq tri.rot.rot.ne, lineDist_eq tri.ne, dAB, dBC, dCA]
  norm_num [det, A, B, C, J]

lemma incentre : IsIncentre A B C J 4 := by
  refine ⟨(inside_iff tri J).2 ?_, lines⟩
  rw [detABC]; norm_num [det, A, B, C, J]

lemma dNJ : dist N J = 65/16 - 4 := dist_of (by norm_num) (by norm_num [N, J])

lemma O_ne_H : O ≠ H := by intro h; have := congrArg re h; norm_num [O, H] at this

/-- `geo.shapes.eg-13-14-15`. In this order: the sides and the area; the centroid; the circumcentre;
the orthocentre and the altitude; the nine-point circle; the incentre and the equations of the two
side lines; the Euler line, and the height of the line below the incentre; the touching circles; the
distance of the incentre from the circumcentre. -/
theorem thirteen_fourteen_fifteen :
    (Triangle A B C ∧ dist B C = 14 ∧ dist A B = 13 ∧ dist C A = 15 ∧
      Triangles.Pedal.area A B C = 84) ∧
    G = (A + B + C) / 3 ∧
    (∀ o R, IsCircumcircle A B C o R ↔ o = O ∧ R = 65/8) ∧
    (∀ h, IsOrthocentre A B C h ↔ h = H) ∧
    (IsNinePoint A B C N (65/16) ∧ N = (O + H) / 2) ∧
    ((∀ i r, IsIncentre A B C i r ↔ i = J ∧ r = 4) ∧
      (∀ z, z ∈ line A B ↔ 12 * z.re - 5 * z.im = 0) ∧
      (∀ z, z ∈ line C A ↔ 4 * z.re + 3 * z.im = 56)) ∧
    (O ≠ H ∧ G ∈ line O H ∧ N ∈ line O H ∧ H - O = 3 * (G - O) ∧ J ∉ line O H ∧
      ∀ y : ℝ, (⟨6, y⟩ : ℂ) ∈ line O H ↔ y = 63/16) ∧
    (dist N J = 1/16 ∧ (1/16 : ℝ) = (65/8) / 2 - 4 ∧ TouchInside N (65/16) J 4) ∧
    (dist O J ^ 2 = 65/64 ∧ (65/8 : ℝ) ^ 2 - 2 * (65/8) * 4 = 65/64) := by
  have GO : H - O = 3 * (G - O) := by
    apply Complex.ext <;> norm_num [H, O, G]
  have NOH : N = (O + H) / 2 := by
    apply Complex.ext <;> norm_num [H, O, N]
  refine ⟨⟨tri, dBC, dAB, dCA, ?_⟩, ?_, ?_, ?_, ⟨nine, NOH⟩, ⟨?_, ?_, ?_⟩,
    ⟨O_ne_H, ⟨1/3, ?_⟩, ⟨1/2, ?_⟩, GO, ?_, ?_⟩, ⟨?_, by norm_num, ?_⟩, ?_, by norm_num⟩
  · rw [Triangles.Pedal.area_eq, Triangles.Pedal.signedArea_eq, detABC]; norm_num
  · apply Complex.ext <;> norm_num [A, B, C, G]
  · exact fun o R => ⟨fun h => h.unique tri circum, fun h => by rw [h.1, h.2]; exact circum⟩
  · intro h
    simp only [IsOrthocentre, mul_re, sub_re, sub_im, conj_re, conj_im, A, B, C, H, Complex.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; norm_num
  · exact fun i r => ⟨fun h => h.unique tri incentre, fun h => by rw [h.1, h.2]; exact incentre⟩
  · intro z
    rw [mem_line tri.ne]
    simp only [det, A, B, sub_re, sub_im]
    constructor <;> intro h <;> linarith
  · intro z
    rw [mem_line tri.rot.rot.ne]
    simp only [det, A, C, sub_re, sub_im]
    constructor <;> intro h <;> linarith
  · push_cast; linear_combination -GO / 3
  · rw [NOH]; push_cast; ring
  · rw [mem_line O_ne_H]; norm_num [det, O, H, J]
  · intro y
    rw [mem_line O_ne_H]
    simp only [det, O, H, sub_re, sub_im]
    constructor <;> intro h <;> linarith
  · rw [dNJ]; norm_num
  · exact inside (by norm_num) (by norm_num) dNJ
  · rw [dist_sq]; norm_num [O, J]

/-! ## A well that stays where it is -/

/-- `ω = e^{2πi/3}`. -/
def ω : ℂ := exp (2 * Real.pi * I / 3)

lemma root3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma ω_eq : ω = ⟨-1/2, √3/2⟩ := by
  have e : ω = exp ((2 * Real.pi / 3 : ℝ) * I) := by rw [ω]; congr 1; push_cast; ring
  have k : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext
  · rw [e, exp_ofReal_mul_I_re, k, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [e, exp_ofReal_mul_I_im, k, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma ω_sq : ω ^ 2 = ⟨-1/2, -(√3/2)⟩ := by
  rw [ω_eq, pow_two]
  apply Complex.ext
  · simp only [mul_re]; linear_combination -root3 / 4
  · simp only [mul_im]; ring

lemma ω_cube : ω ^ 3 = 1 := by
  rw [pow_succ, ω_sq, ω_eq]
  apply Complex.ext
  · simp only [mul_re, one_re]; linear_combination root3 / 4
  · simp only [mul_im, one_im]; ring

lemma ω_sum : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq, ω_eq]
  apply Complex.ext
  · simp only [add_re, one_re, zero_re]; norm_num
  · simp only [add_im, one_im, zero_im]; ring

lemma norm_ω : ‖ω‖ = 1 := by
  rw [ω, show (2 * Real.pi * I / 3 : ℂ) = (2 * Real.pi / 3 : ℝ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- The sum of the distances from `p` to the towns `1`, `2ω` and `t ω²`. -/
def S (t : ℝ) (p : ℂ) : ℝ := dist p 1 + dist p (2 * ω) + dist p (t * ω ^ 2)

/-- The centroid of the towns. -/
def g (t : ℝ) : ℂ := (1 + 2 * ω + t * ω ^ 2) / 3

/-- `|s - t ω|² = s² + s t + t²`. -/
lemma law (s t : ℝ) : ‖(s - t * ω : ℂ)‖ ^ 2 = s ^ 2 + s * t + t ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, ω_eq]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
  linear_combination t ^ 2 / 4 * root3

/-- The point `0` has the smallest sum of distances, by step 1 of `geo.plane.fermat.proof`: the three
unit vectors towards the towns are `1`, `ω`, `ω²` for every `t`, with the sum `0`. -/
lemma best {t : ℝ} (ht : 0 < t) {p : ℂ} (hp : p ≠ 0) : S t 0 < S t p := by
  let φ := Complex.orthonormalBasisOneI.repr
  have nω2 : ‖ω ^ 2‖ = 1 := by rw [norm_pow, norm_ω, one_pow]
  have nt : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have trans : ∀ q : ℂ, PlaneGeometry.Fermat.S (φ 1) (φ (2 * ω)) (φ (t * ω ^ 2)) (φ q) = S t q := by
    intro q
    simp only [PlaneGeometry.Fermat.S, S, ← map_sub, LinearIsometryEquiv.norm_map, dist_comm q,
      dist_eq]
  have rad : ∀ (s : ℝ) (z u : ℂ), 0 < s → ‖u‖ = 1 → z = s * u → ‖φ z - φ 0‖ • φ u = φ z - φ 0 := by
    intro s z u hs hu hz
    rw [map_zero, sub_zero, LinearIsometryEquiv.norm_map, hz, norm_mul, hu, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hs, ← real_smul, map_smul]
  -- the towns are not on one line
  have T : PlaneGeometry.Fermat.triangle (φ 1) (φ (2 * ω)) (φ (t * ω ^ 2)) := by
    rintro f d ⟨r, hr⟩ ⟨s, hs⟩ ⟨k, hk⟩
    have back : ∀ (z : ℂ) (r : ℝ), φ z - f = r • d → z - φ.symm f = r * φ.symm d := by
      intro z r h
      have := congrArg φ.symm h
      rwa [map_sub, LinearIsometryEquiv.symm_apply_apply, map_smul, real_smul] at this
    have hr := back _ _ hr
    have hs := back _ _ hs
    have hk := back _ _ hk
    generalize φ.symm f = f at *
    generalize φ.symm d = d at *
    have h1 : 2 * ω - 1 = ((s - r : ℝ) : ℂ) * d := by push_cast; linear_combination hs - hr
    have h2 : t * ω ^ 2 - 1 = ((k - r : ℝ) : ℂ) * d := by push_cast; linear_combination hk - hr
    rw [ω_eq] at h1
    rw [ω_sq] at h2
    have a1 := congrArg re h1
    have a2 := congrArg im h1
    have b1 := congrArg re h2
    have b2 := congrArg im h2
    simp at a1 a2 b1 b2
    have h3 : 0 < √3 := by positivity
    have cross : (2 * (-1 / 2) - 1) * -(t * (√3 / 2)) = 2 * (√3 / 2) * (t * (-1 / 2) - 1) := by
      rw [a1, a2, b1, b2]; ring
    have : √3 * (3 * t + 2) = 0 := by linear_combination 2 * cross
    have : 0 < √3 * (3 * t + 2) := by positivity
    linarith
  have M := PlaneGeometry.Fermat.strict T (φ 0) (φ 1) (φ ω) (φ (ω ^ 2))
    (by rw [LinearIsometryEquiv.norm_map, norm_one])
    (by rw [LinearIsometryEquiv.norm_map, norm_ω])
    (by rw [LinearIsometryEquiv.norm_map, nω2])
    (rad 1 _ _ one_pos norm_one (by simp)) (rad 2 _ _ two_pos norm_ω (by simp))
    (rad t _ _ ht nω2 rfl) (by rw [← map_add, ← map_add, ω_sum, map_zero]) (φ p)
    (fun h => hp (φ.injective h))
  rwa [trans, trans] at M

/-- The sum of the distances from `0`. -/
lemma S_zero {t : ℝ} (ht : 0 < t) : S t 0 = 3 + t := by
  have : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_eq_abs, abs_of_pos ht]
  simp only [S, dist_zero_left, norm_mul, norm_pow, norm_ω, this]
  norm_num

lemma g_eq (t : ℝ) : g t = ⟨-t/6, √3 * (2 - t) / 6⟩ := by
  have : (3 : ℂ) * g t = 3 * ⟨-t/6, √3 * (2 - t) / 6⟩ := by
    rw [g, mul_div_cancel₀ _ three_ne_zero, ω_sq, ω_eq]
    apply Complex.ext
    · simp; ring
    · simp; ring
  exact mul_left_cancel₀ three_ne_zero this

/-- The squares of the distances of the centroid from the towns. -/
lemma centroid_dist (t : ℝ) :
    dist (g t) 1 ^ 2 = (t/6 + 1)^2 + (2 - t)^2/12 ∧
    dist (g t) (2 * ω) ^ 2 = (1 - t/6)^2 + (t + 4)^2/12 ∧
    dist (g t) (t * ω ^ 2) ^ 2 = t^2/9 + (t + 1)^2/3 := by
  rw [dist_sq, dist_sq, dist_sq, g_eq, ω_sq, ω_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp; linear_combination (2 - t)^2/36 * root3
  · simp; linear_combination (t + 4)^2/36 * root3
  · simp; linear_combination (t + 1)^2/9 * root3

lemma near {x m M n : ℝ} (h : x ^ 2 = n) (hx : 0 ≤ x) (hm : m ^ 2 < n) (hM : n < M ^ 2)
    (hM0 : 0 ≤ M) : m < x ∧ x < M :=
  ⟨lt_of_pow_lt_pow_left₀ 2 hx (by rwa [h]), lt_of_pow_lt_pow_left₀ 2 hM0 (by rwa [h])⟩

/-- Two unit vectors with the inner product `-1/2` make an angle of `120°`. -/
lemma angle_third {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : (conj x * y).re = -1/2) :
    ∠ x 0 y = 2 * Real.pi / 3 := by
  have hπ := Real.pi_pos
  have k : Real.cos (2 * Real.pi / 3) = -1/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
    InnerProductGeometry.angle, hx, hy, Complex.inner, mul_comm y, h, mul_one, div_one, ← k,
    Real.arccos_cos (by positivity) (by linarith)]

/-- The centroid has the smallest sum of the squares of the distances. -/
lemma squares (x y z p : ℂ) (h : p ≠ (x + y + z) / 3) :
    dist ((x + y + z) / 3) x ^ 2 + dist ((x + y + z) / 3) y ^ 2 + dist ((x + y + z) / 3) z ^ 2 <
      dist p x ^ 2 + dist p y ^ 2 + dist p z ^ 2 := by
  have k : dist p x ^ 2 + dist p y ^ 2 + dist p z ^ 2 = dist ((x + y + z) / 3) x ^ 2 +
      dist ((x + y + z) / 3) y ^ 2 + dist ((x + y + z) / 3) z ^ 2 +
      3 * dist p ((x + y + z) / 3) ^ 2 := by
    simp only [dist_sq, div_ofNat_re, div_ofNat_im, add_re, add_im]; ring
  have := dist_pos.2 h
  rw [k]
  linarith [show 0 < 3 * dist p ((x + y + z) / 3) ^ 2 by positivity]

/-- `geo.shapes.eg-three-roads`. In this order: the angles between the roads, and the unit vectors
have the sum `0`; the distances between the towns; the point `0` is the only point with the smallest
sum of distances, for the third town at `3` and at `30` kilometres, and in fact at every place on its
road; the sums `6` and `33`; the centroid, how far it moves, and its sums of distances; the centroid
of any three points has the smallest sum of squares. -/
theorem three_roads :
    ((∠ 1 0 ω = 2 * Real.pi / 3 ∧ ∠ ω 0 (ω ^ 2) = 2 * Real.pi / 3 ∧
      ∠ (ω ^ 2) 0 1 = 2 * Real.pi / 3) ∧ 1 + ω + ω ^ 2 = 0) ∧
    (dist 1 (2 * ω) = √7 ∧ dist (2 * ω) (3 * ω ^ 2) = √19 ∧ dist (3 * ω ^ 2) 1 = √13) ∧
    (∀ t : ℝ, 0 < t → ∀ p : ℂ, p ≠ 0 → S t 0 < S t p) ∧ (S 3 0 = 6 ∧ S 30 0 = 33) ∧
    (g 3 = ⟨-1/2, -(√3/6)⟩ ∧ g 30 - g 3 = 9 * ω ^ 2) ∧
    (6 < S 3 (g 3) ∧ |S 3 (g 3) - 6.13| < 0.005 ∧ |S 30 (g 30) - 41.2| < 0.05) ∧
    (∀ x y z p : ℂ, p ≠ (x + y + z) / 3 →
      dist ((x + y + z) / 3) x ^ 2 + dist ((x + y + z) / 3) y ^ 2 + dist ((x + y + z) / 3) z ^ 2 <
        dist p x ^ 2 + dist p y ^ 2 + dist p z ^ 2) := by
  have nω2 : ‖ω ^ 2‖ = 1 := by rw [norm_pow, norm_ω, one_pow]
  have unit : ∀ {x : ℂ}, ‖x‖ = 1 → ∀ s t : ℝ, ‖(s * x - t * (x * ω) : ℂ)‖ = √(s^2 + s*t + t^2) := by
    intro x hx s t
    rw [show (s * x - t * (x * ω) : ℂ) = x * (s - t * ω) by ring, norm_mul, hx, one_mul, ← law,
      Real.sqrt_sq (norm_nonneg _)]
  have s3 : 6 < S 3 (g 3) ∧ |S 3 (g 3) - 6.13| < 0.005 := by
    obtain ⟨h1, h2, h3⟩ := centroid_dist 3
    obtain ⟨a1, a2⟩ := near h1 dist_nonneg (m := 1.5275) (M := 1.5276) (by norm_num) (by norm_num)
      (by norm_num)
    obtain ⟨b1, b2⟩ := near h2 dist_nonneg (m := 2.0816) (M := 2.0817) (by norm_num) (by norm_num)
      (by norm_num)
    obtain ⟨c1, c2⟩ := near h3 dist_nonneg (m := 2.5166) (M := 2.5167) (by norm_num) (by norm_num)
      (by norm_num)
    unfold S
    constructor
    · linarith
    · rw [abs_lt]; constructor <;> linarith
  have s30 : |S 30 (g 30) - 41.2| < 0.05 := by
    obtain ⟨h1, h2, h3⟩ := centroid_dist 30
    obtain ⟨a1, a2⟩ := near h1 dist_nonneg (m := 10.066) (M := 10.067) (by norm_num) (by norm_num)
      (by norm_num)
    obtain ⟨b1, b2⟩ := near h2 dist_nonneg (m := 10.598) (M := 10.599) (by norm_num) (by norm_num)
      (by norm_num)
    obtain ⟨c1, c2⟩ := near h3 dist_nonneg (m := 20.502) (M := 20.503) (by norm_num) (by norm_num)
      (by norm_num)
    unfold S
    rw [abs_lt]; constructor <;> linarith
  refine ⟨⟨⟨?_, ?_, ?_⟩, ω_sum⟩, ⟨?_, ?_, ?_⟩, fun t ht p hp => best ht hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨s3.1, s3.2, s30⟩, squares⟩
  · exact angle_third norm_one norm_ω (by rw [ω_eq]; simp)
  · refine angle_third norm_ω nω2 ?_
    have : conj ω * ω ^ 2 = ω := by
      have h : conj ω * ω = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_ω]; simp
      linear_combination ω * h
    rw [this, ω_eq]
  · exact angle_third nω2 norm_one (by rw [ω_sq]; simp)
  · have := unit norm_one 1 2
    rw [dist_eq]; convert this using 2 <;> push_cast <;> ring
  · have := unit norm_ω 2 3
    rw [dist_eq]; convert this using 2 <;> push_cast <;> ring
  · have := unit nω2 3 1
    rw [dist_eq]; convert this using 2
    · push_cast; linear_combination ω_cube
    · norm_num
  · rw [S_zero (by norm_num)]; norm_num
  · rw [S_zero (by norm_num)]; norm_num
  · rw [g_eq]; apply Complex.ext
    · norm_num
    · simp only; ring
  · rw [g, g]; push_cast; ring

end Arche.Lessons.Next.N10Shapes.Examples
