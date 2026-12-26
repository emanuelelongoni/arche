import Arche.Lessons.Triangles.TriangleArea
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# Every triangle is the sum of two equilateral ones

Certificate for `geo.shapes.parts.proof`. The three numbers `g`, `P`, `Q` of a triangle, the signed
area, and the two inequalities. Other files of the folder use the definitions.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Parts
open Complex ComplexConjugate

/-- `ω = e^{2πi/3}`. -/
def ω : ℂ := exp (2 * Real.pi * I / 3)

/-- The centre of gravity. -/
def g (a b c : ℂ) : ℂ := (a + b + c) / 3
/-- The clockwise part. -/
def P (a b c : ℂ) : ℂ := (a + ω * b + ω ^ 2 * c) / 3
/-- The counterclockwise part. -/
def Q (a b c : ℂ) : ℂ := (a + ω ^ 2 * b + ω * c) / 3

/-- The signed area. It is positive if `a, b, c` are in counterclockwise order. -/
def F (a b c : ℂ) : ℝ := (conj a * b + conj b * c + conj c * a).im / 2

/-- Three different points with equal distances. -/
def Equilateral (a b c : ℂ) : Prop := a ≠ b ∧ ‖b - c‖ = ‖c - a‖ ∧ ‖c - a‖ = ‖a - b‖

/-! ### The number `ω` -/

lemma ω_eq : ω = ⟨-1/2, √3/2⟩ := by
  have h : (2 * Real.pi * I / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [ω, h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp; norm_num
  · simp

lemma ω_re : ω.re = -1/2 := by rw [ω_eq]
lemma ω_im : ω.im = √3/2 := by rw [ω_eq]
lemma sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sq3C : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) sq3

lemma ω_add : ω = -1/2 + √3/2 * I := by
  apply Complex.ext <;> simp [ω_re, ω_im]

/-- `1 + ω + ω² = 0`. -/
lemma sum_ω : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_add]; linear_combination (√3:ℂ)^2/4 * I_sq - sq3C / 4

/-- `ω³ = 1`. -/
lemma cube_ω : ω ^ 3 = 1 := by linear_combination (ω - 1) * sum_ω

lemma conj_ω : conj ω = ω ^ 2 := by
  have : conj ω = -1/2 - √3/2 * I := by
    apply Complex.ext <;> simp [ω_re, ω_im]
  rw [this]; linear_combination -sum_ω + ω_add

lemma norm_ω : ‖ω‖ = 1 := by
  rw [ω, show (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma ω_ne : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_ω]; norm_num)

/-- `ω - ω² = i√3`. -/
lemma ω_sub : ω - ω ^ 2 = I * √3 := by
  linear_combination 2 * ω_add - sum_ω

/-- The real parts of `z`, `ω²z`, `ωz` have the sum `0`. -/
lemma re_sum (z : ℂ) : z.re + (ω ^ 2 * z).re + (ω * z).re = 0 := by
  rw [← add_re, ← add_re, show z + ω ^ 2 * z + ω * z = (1 + ω + ω ^ 2) * z by ring, sum_ω]; simp

variable (a b c : ℂ)

/-! ### Step 1 -/

/-- The equation for `a`. -/
lemma eq_a : a = g a b c + Q a b c + P a b c := by
  unfold g P Q; linear_combination -(b + c) / 3 * sum_ω

lemma g_next : g b c a = g a b c := by unfold g; ring
/-- For `(b, c, a)` the part `Q` becomes `ωQ`. -/
lemma Q_next : Q b c a = ω * Q a b c := by unfold Q; linear_combination -b/3 * cube_ω
/-- For `(b, c, a)` the part `P` becomes `ω²P`. -/
lemma P_next : P b c a = ω ^ 2 * P a b c := by
  unfold P; linear_combination -(b + ω * c)/3 * cube_ω

lemma eq_b : b = g a b c + ω * Q a b c + ω ^ 2 * P a b c := by
  rw [← g_next, ← Q_next, ← P_next]; exact eq_a b c a

lemma eq_c : c = g a b c + ω ^ 2 * Q a b c + ω * P a b c := by
  have h := eq_b b c a
  rw [g_next, Q_next, P_next] at h
  linear_combination h + ω * P a b c * cube_ω

/-- Inserting the three equations gives the numbers back. -/
lemma back (g' P' Q' : ℂ) :
    g (g' + Q' + P') (g' + ω * Q' + ω ^ 2 * P') (g' + ω ^ 2 * Q' + ω * P') = g' ∧
    P (g' + Q' + P') (g' + ω * Q' + ω ^ 2 * P') (g' + ω ^ 2 * Q' + ω * P') = P' ∧
    Q (g' + Q' + P') (g' + ω * Q' + ω ^ 2 * P') (g' + ω ^ 2 * Q' + ω * P') = Q' := by
  refine ⟨?_, ?_, ?_⟩
  · unfold g; linear_combination (Q' + P') / 3 * sum_ω
  · unfold P
    linear_combination (g' + Q') / 3 * sum_ω + (Q' * ω + 2 * P') / 3 * cube_ω
  · unfold Q
    linear_combination (g' + P') / 3 * sum_ω + (2 * Q' + P' * ω) / 3 * cube_ω

/-! ### Step 2 -/

lemma b_sub_c : b - c = I * √3 * (Q a b c - P a b c) := by
  rw [← ω_sub]; linear_combination eq_b a b c - eq_c a b c
lemma c_sub_a : c - a = I * √3 * (ω * Q a b c - ω ^ 2 * P a b c) := by
  rw [← Q_next, ← P_next]; exact b_sub_c b c a
lemma a_sub_b : a - b = I * √3 * (ω ^ 2 * Q a b c - ω * P a b c) := by
  have h := b_sub_c c a b
  rw [Q_next, P_next, Q_next, P_next] at h
  linear_combination h - I * √3 * ω * P a b c * cube_ω

/-- The square of a side for the two parts `x` and `y`. -/
lemma sq_side (x y : ℂ) :
    ‖I * √3 * (x - y)‖ ^ 2 = 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * conj y).re) := by
  rw [norm_mul, norm_mul, norm_I, one_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, sq3]
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring

lemma sq_bc : ‖b - c‖ ^ 2 = 3 * (‖Q a b c‖ ^ 2 + ‖P a b c‖ ^ 2
    - 2 * (Q a b c * conj (P a b c)).re) := by
  rw [b_sub_c a b c, sq_side]

lemma sq_ca : ‖c - a‖ ^ 2 = 3 * (‖Q a b c‖ ^ 2 + ‖P a b c‖ ^ 2
    - 2 * (ω ^ 2 * (Q a b c * conj (P a b c))).re) := by
  rw [c_sub_a a b c, sq_side, norm_mul, norm_mul, norm_pow, norm_ω, map_mul, map_pow, conj_ω,
    show ω * Q a b c * ((ω ^ 2) ^ 2 * conj (P a b c)) = ω ^ 2 * (Q a b c * conj (P a b c)) by
      linear_combination ω ^ 2 * Q a b c * conj (P a b c) * cube_ω]
  simp

lemma sq_ab : ‖a - b‖ ^ 2 = 3 * (‖Q a b c‖ ^ 2 + ‖P a b c‖ ^ 2
    - 2 * (ω * (Q a b c * conj (P a b c))).re) := by
  rw [a_sub_b a b c, sq_side, norm_mul, norm_mul, norm_pow, norm_ω, map_mul, conj_ω,
    show ω ^ 2 * Q a b c * (ω ^ 2 * conj (P a b c)) = ω * (Q a b c * conj (P a b c)) by
      linear_combination ω * Q a b c * conj (P a b c) * cube_ω]
  simp

/-- Part (b). In the sum the mixed terms cancel. -/
lemma sum_sq : ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 =
    9 * (‖Q a b c‖ ^ 2 + ‖P a b c‖ ^ 2) := by
  rw [sq_bc a b c, sq_ca a b c, sq_ab a b c]
  linear_combination -6 * re_sum (Q a b c * conj (P a b c))

/-! ### Step 3 -/

/-- A shift does not change the area. -/
lemma F_shift (t : ℂ) : F (t + a) (t + b) (t + c) = F a b c := by
  simp only [F, add_im, mul_im, add_re, conj_re, conj_im]; ring

/-- The product `āb` for the two parts. -/
lemma prod_ab (q p : ℂ) : conj (q + p) * (ω * q + ω ^ 2 * p) =
    ω * (‖q‖ ^ 2 : ℝ) + ω ^ 2 * (‖p‖ ^ 2 : ℝ) + ω ^ 2 * (conj q * p) + ω * (conj p * q) := by
  have hq : ((‖q‖ ^ 2 : ℝ) : ℂ) = conj q * q := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  have hp : ((‖p‖ ^ 2 : ℝ) : ℂ) = conj p * p := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  rw [hq, hp, map_add]; ring

lemma sum_prod (q p : ℂ) : conj (q + p) * (ω * q + ω ^ 2 * p)
    + conj (ω * q + ω ^ 2 * p) * (ω ^ 2 * q + ω * p) + conj (ω ^ 2 * q + ω * p) * (q + p)
    = 3 * ω * (‖q‖ ^ 2 : ℝ) + 3 * ω ^ 2 * (‖p‖ ^ 2 : ℝ) := by
  have h1 := prod_ab q p
  have h2 := prod_ab (ω * q) (ω ^ 2 * p)
  have h3 := prod_ab (ω ^ 2 * q) (ω * p)
  rw [show ω * (ω * q) + ω ^ 2 * (ω ^ 2 * p) = ω ^ 2 * q + ω * p by
    linear_combination ω * p * cube_ω] at h2
  rw [show ω * (ω ^ 2 * q) + ω ^ 2 * (ω * p) = q + p by
    linear_combination (q + p) * cube_ω] at h3
  simp only [norm_mul, norm_pow, norm_ω, one_pow, one_mul] at h2 h3
  -- the mixed terms get the factors `1, ω, ω²` and `1, ω², ω`
  have m2 : conj (ω * q) * (ω ^ 2 * p) = ω * (conj q * p) := by
    rw [map_mul, conj_ω]; linear_combination ω * conj q * p * cube_ω
  have m2' : conj (ω ^ 2 * p) * (ω * q) = ω ^ 2 * (conj p * q) := by
    rw [map_mul, map_pow, conj_ω]; linear_combination ω ^ 2 * conj p * q * cube_ω
  have m3 : conj (ω ^ 2 * q) * (ω * p) = ω ^ 2 * (conj q * p) := by
    rw [map_mul, map_pow, conj_ω]; linear_combination ω ^ 2 * conj q * p * cube_ω
  have m3' : conj (ω * p) * (ω ^ 2 * q) = ω * (conj p * q) := by
    rw [map_mul, conj_ω]; linear_combination ω * conj p * q * cube_ω
  rw [m2, m2'] at h2
  rw [m3, m3'] at h3
  rw [h1, h2, h3]
  linear_combination (ω ^ 2 * (conj q * p) + ω * (conj p * q)) * sum_ω

/-- Part (c). -/
lemma F_eq : F a b c = 3 * √3 / 4 * (‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2) := by
  have h : F a b c = F (Q a b c + P a b c) (ω * Q a b c + ω ^ 2 * P a b c)
      (ω ^ 2 * Q a b c + ω * P a b c) := by
    rw [← F_shift (Q a b c + P a b c) _ _ (g a b c), ← add_assoc, ← add_assoc, ← add_assoc,
      ← eq_a, ← eq_b, ← eq_c]
  have i2 : (ω ^ 2).im = -(√3 / 2) := by rw [← conj_ω, conj_im, ω_im]
  rw [h, F, sum_prod, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, add_im, mul_assoc, mul_assoc,
    im_ofReal_mul, im_ofReal_mul, im_mul_ofReal, im_mul_ofReal, ω_im, i2]
  ring

/-! ### What the sign and the size of `F` mean -/

lemma F_cross : F a b c = (conj (b - a) * (c - a)).im / 2 := by
  simp only [F, add_im, mul_im, sub_re, sub_im, conj_re, conj_im, map_sub]; ring

/-- `|F|` is the area of the triangle, the Lebesgue measure of the convex hull. -/
lemma abs_F : |F a b c| = (MeasureTheory.volume (convexHull ℝ {a, b, c})).toReal := by
  have h := Triangles.TriangleArea.area_eq a b c
  rw [Triangles.TriangleArea.area] at h
  rw [h, F_cross, abs_div, abs_two]
  congr 2
  simp only [Triangles.Centres.det, mul_im, sub_re, sub_im, conj_re, conj_im, map_sub]; ring

/-- `F = 0` exactly for three points on one line. -/
lemma F_zero : F a b c = 0 ↔ Collinear ℝ {a, b, c} := by
  rw [F_cross, collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · intro h
    by_cases hb : b - a = 0
    · refine ⟨c - a, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simpa using sub_eq_zero.1 hb⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b - a, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(conj (b - a) * (p - a)).re / normSq (b - a), ?_⟩
        have n : ((normSq (b - a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast normSq_eq_zero.not.2 hb
        have r : (((conj (b - a) * (p - a)).re : ℝ) : ℂ) = conj (b - a) * (p - a) := by
          apply Complex.ext
          · simp
          · rw [ofReal_im]; linarith
        rw [vadd_eq_add, real_smul, ofReal_div, r]
        field_simp
        linear_combination -(p - a) * (mul_conj (b - a))
  · rintro ⟨v, h⟩
    obtain ⟨r, hr⟩ := h b (by simp)
    obtain ⟨s, hs⟩ := h c (by simp)
    rw [hr, hs]
    simp; ring

/-! ### Step 4 -/

lemma all_eq (hP : P a b c = 0) (hQ : Q a b c = 0) : a = b ∧ b = c := by
  have h1 := eq_a a b c
  have h2 := eq_b a b c
  have h3 := eq_c a b c
  simp only [hP, hQ, mul_zero, add_zero] at h1 h2 h3
  exact ⟨h1.trans h2.symm, h2.trans h3.symm⟩

/-- `Q, ωQ, ω²Q` is an equilateral triangle in counterclockwise order around `0`. -/
lemma turn_ccw {q : ℂ} (h : q ≠ 0) : Equilateral q (ω * q) (ω ^ 2 * q) ∧
    0 < F q (ω * q) (ω ^ 2 * q) ∧ g q (ω * q) (ω ^ 2 * q) = 0 := by
  obtain ⟨h1, h2, h3⟩ := back 0 0 q
  simp only [mul_zero, add_zero, zero_add] at h1 h2 h3
  have n : 0 < ‖q‖ := norm_pos_iff.2 h
  have s1 := sq_bc q (ω * q) (ω ^ 2 * q)
  have s2 := sq_ca q (ω * q) (ω ^ 2 * q)
  have s3 := sq_ab q (ω * q) (ω ^ 2 * q)
  rw [h2, h3] at s1 s2 s3
  simp only [map_zero, mul_zero, zero_re, norm_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at s1 s2 s3
  refine ⟨⟨fun e => ?_, ?_, ?_⟩, ?_, h1⟩
  · rw [← e, sub_self, norm_zero] at s3; nlinarith
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (s1.trans s2.symm)
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (s2.trans s3.symm)
  · rw [F_eq, h2, h3]; simp; positivity

/-- `P, ω²P, ωP` is an equilateral triangle in clockwise order around `0`. -/
lemma turn_cw {p : ℂ} (h : p ≠ 0) : Equilateral p (ω ^ 2 * p) (ω * p) ∧
    F p (ω ^ 2 * p) (ω * p) < 0 ∧ g p (ω ^ 2 * p) (ω * p) = 0 := by
  obtain ⟨h1, h2, h3⟩ := back 0 p 0
  simp only [mul_zero, zero_add] at h1 h2 h3
  have n : 0 < ‖p‖ := norm_pos_iff.2 h
  have s1 := sq_bc p (ω ^ 2 * p) (ω * p)
  have s2 := sq_ca p (ω ^ 2 * p) (ω * p)
  have s3 := sq_ab p (ω ^ 2 * p) (ω * p)
  rw [h2, h3] at s1 s2 s3
  simp only [zero_mul, mul_zero, zero_re, norm_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at s1 s2 s3
  refine ⟨⟨fun e => ?_, ?_, ?_⟩, ?_, h1⟩
  · rw [← e, sub_self, norm_zero] at s3; nlinarith
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (s1.trans s2.symm)
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (s2.trans s3.symm)
  · rw [F_eq, h2, h3]
    have : 0 < √3 * ‖p‖ ^ 2 := by positivity
    simp; nlinarith

lemma equilateral_shift (t x y z : ℂ) :
    Equilateral (t + x) (t + y) (t + z) ↔ Equilateral x y z := by
  simp [Equilateral]

/-- Equal sides force `P = 0` or `Q = 0`. -/
lemma of_equal (h1 : ‖b - c‖ = ‖c - a‖) (h2 : ‖c - a‖ = ‖a - b‖) :
    P a b c = 0 ∨ Q a b c = 0 := by
  have s1 := sq_bc a b c
  have s2 := sq_ca a b c
  have s3 := sq_ab a b c
  rw [h1, h2] at s1
  rw [h2] at s2
  set z := Q a b c * conj (P a b c) with hz
  have r := re_sum z
  have r0 : z.re = 0 := by linarith
  have r1 : (ω * z).re = 0 := by linarith
  rw [mul_re, r0, ω_re, ω_im] at r1
  have i0 : z.im = 0 := by
    have : √3 ≠ 0 := by positivity
    have : √3 * z.im = 0 := by linarith
    simpa using this
  have : z = 0 := Complex.ext r0 i0
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inr h
  · exact Or.inl (by simpa using h)

/-- `P = 0` means: equilateral in counterclockwise order, or all equal. -/
lemma P_zero : P a b c = 0 ↔ (Equilateral a b c ∧ 0 < F a b c) ∨ (a = b ∧ b = c) := by
  constructor
  · intro h
    by_cases hQ : Q a b c = 0
    · exact Or.inr (all_eq a b c h hQ)
    · left
      have t := turn_ccw hQ
      have ea := eq_a a b c
      have eb := eq_b a b c
      have ec := eq_c a b c
      rw [h] at ea eb ec
      simp only [mul_zero, add_zero] at ea eb ec
      rw [← equilateral_shift (g a b c), ← F_shift _ _ _ (g a b c), ← ea, ← eb, ← ec] at t
      exact ⟨t.1, t.2.1⟩
  · rintro (⟨⟨-, h1, h2⟩, h3⟩ | ⟨rfl, rfl⟩)
    · refine (of_equal a b c h1 h2).resolve_right fun hQ => ?_
      rw [F_eq, hQ] at h3
      have : 0 ≤ √3 * ‖P a b c‖ ^ 2 := by positivity
      simp at h3; nlinarith
    · unfold P; linear_combination a / 3 * sum_ω

/-- `Q = 0` means: equilateral in clockwise order, or all equal. -/
lemma Q_zero : Q a b c = 0 ↔ (Equilateral a b c ∧ F a b c < 0) ∨ (a = b ∧ b = c) := by
  constructor
  · intro h
    by_cases hP : P a b c = 0
    · exact Or.inr (all_eq a b c hP h)
    · left
      have t := turn_cw hP
      have ea := eq_a a b c
      have eb := eq_b a b c
      have ec := eq_c a b c
      rw [h] at ea eb ec
      simp only [mul_zero, add_zero] at ea eb ec
      rw [← equilateral_shift (g a b c), ← F_shift _ _ _ (g a b c), ← ea, ← eb, ← ec] at t
      exact ⟨t.1, t.2.1⟩
  · rintro (⟨⟨-, h1, h2⟩, h3⟩ | ⟨rfl, rfl⟩)
    · refine (of_equal a b c h1 h2).resolve_left fun hP => ?_
      rw [F_eq, hP] at h3
      have : 0 ≤ √3 * ‖Q a b c‖ ^ 2 := by positivity
      simp at h3; nlinarith
    · unfold Q; linear_combination a / 3 * sum_ω

lemma abs_F_eq : 4 * √3 * |F a b c| = 9 * |‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2| := by
  rw [F_eq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 * √3 / 4)]
  linear_combination 3 * |‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2| * sq3

/-- `|x - y| ≤ x + y` for `x, y ≥ 0`, with equality exactly if one of them is `0`. -/
lemma abs_sub_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ≤ x + y ∧ (|x - y| = x + y ↔ y = 0 ∨ x = 0) := by
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ?_, ?_⟩
  · rcases abs_cases (x - y) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · simpa using hx
    · simpa using hy

/-- `geo.shapes.parts.proof`. Parts (a), (b), (c), (d) for any three complex numbers. -/
theorem parts :
    -- (a) the three equations, their uniqueness and the two equilateral triangles
    (a = g a b c + Q a b c + P a b c ∧ b = g a b c + ω * Q a b c + ω ^ 2 * P a b c ∧
      c = g a b c + ω ^ 2 * Q a b c + ω * P a b c) ∧
    (∀ g' P' Q' : ℂ, a = g' + Q' + P' → b = g' + ω * Q' + ω ^ 2 * P' →
      c = g' + ω ^ 2 * Q' + ω * P' → g' = g a b c ∧ P' = P a b c ∧ Q' = Q a b c) ∧
    (∀ q : ℂ, q ≠ 0 → Equilateral q (ω * q) (ω ^ 2 * q) ∧ 0 < F q (ω * q) (ω ^ 2 * q) ∧
      g q (ω * q) (ω ^ 2 * q) = 0) ∧
    (∀ p : ℂ, p ≠ 0 → Equilateral p (ω ^ 2 * p) (ω * p) ∧ F p (ω ^ 2 * p) (ω * p) < 0 ∧
      g p (ω ^ 2 * p) (ω * p) = 0) ∧
    -- (b)
    ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 = 9 * (‖Q a b c‖ ^ 2 + ‖P a b c‖ ^ 2) ∧
    -- (c) `F` is the area with its sign
    |F a b c| = (MeasureTheory.volume (convexHull ℝ {a, b, c})).toReal ∧
    (F a b c = 0 ↔ Collinear ℝ {a, b, c}) ∧
    F a b c = 3 * √3 / 4 * (‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2) ∧
    -- (d) the inequality and the case of equality
    4 * √3 * |F a b c| ≤ ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 ∧
    (‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2 = 4 * √3 * |F a b c| ↔
      P a b c = 0 ∨ Q a b c = 0) ∧
    (P a b c = 0 ↔ (Equilateral a b c ∧ 0 < F a b c) ∨ (a = b ∧ b = c)) ∧
    (Q a b c = 0 ↔ (Equilateral a b c ∧ F a b c < 0) ∨ (a = b ∧ b = c)) := by
  have d := abs_sub_le_add (sq_nonneg ‖Q a b c‖) (sq_nonneg ‖P a b c‖)
  refine ⟨⟨eq_a a b c, eq_b a b c, eq_c a b c⟩, ?_, fun q => turn_ccw, fun p => turn_cw,
    sum_sq a b c, abs_F a b c, F_zero a b c, F_eq a b c, ?_, ?_, P_zero a b c, Q_zero a b c⟩
  · rintro g' P' Q' rfl rfl rfl
    obtain ⟨h1, h2, h3⟩ := back g' P' Q'
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rw [abs_F_eq, sum_sq]; linarith [d.1]
  · rw [abs_F_eq, sum_sq, eq_comm, mul_right_inj' (by norm_num), d.2]; simp

/-- The remark on Napoleon's construction: the centres outside are `g - Q, g - ωQ, g - ω²Q`,
those inside are `g - P, g - ω²P, g - ωP`, and the two areas differ by `|F|`, for `F > 0`. -/
theorem napoleon :
    let r (u v : ℂ) := ((1 - ω ^ 2) * u + (1 - ω) * v) / 3
    let s (u v : ℂ) := ((1 - ω) * u + (1 - ω ^ 2) * v) / 3
    (r b c = g a b c - Q a b c ∧ r c a = g a b c - ω * Q a b c ∧
      r a b = g a b c - ω ^ 2 * Q a b c) ∧
    (s b c = g a b c - P a b c ∧ s c a = g a b c - ω ^ 2 * P a b c ∧
      s a b = g a b c - ω * P a b c) ∧
    F (r b c) (r c a) (r a b) + F (s b c) (s c a) (s a b) = F a b c := by
  intro r s
  have h (x y z : ℂ) : r y z = g x y z - Q x y z := by simp only [r, g, Q]; ring
  have k (x y z : ℂ) : s y z = g x y z - P x y z := by simp only [s, g, P]; ring
  have r1 := h a b c
  have r2 := h b c a
  have r3 := h c a b
  have s1 := k a b c
  have s2 := k b c a
  have s3 := k c a b
  rw [g_next, Q_next] at r2
  rw [g_next, g_next, Q_next, Q_next, ← mul_assoc, ← pow_two] at r3
  rw [g_next, P_next] at s2
  rw [g_next, g_next, P_next, P_next,
    show ω ^ 2 * (ω ^ 2 * P a b c) = ω * P a b c by
      linear_combination ω * P a b c * cube_ω] at s3
  refine ⟨⟨r1, r2, r3⟩, ⟨s1, s2, s3⟩, ?_⟩
  obtain ⟨-, p1, q1⟩ := back (g a b c) 0 (-Q a b c)
  obtain ⟨-, p2, q2⟩ := back (g a b c) (-P a b c) 0
  simp only [mul_neg, mul_zero, add_zero, ← sub_eq_add_neg] at p1 q1 p2 q2
  rw [r1, r2, r3, s1, s2, s3, F_eq, F_eq, p1, q1, p2, q2, F_eq]
  simp; ring

end Arche.Lessons.Next.N10Shapes.Parts
