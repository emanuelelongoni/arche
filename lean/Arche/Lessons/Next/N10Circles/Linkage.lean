import Arche.Lessons.CircleInversion.Circles

/-! x.geo.circles.linkage.solution: six rods that calculate an inversion. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Linkage

open Complex OnePoint
open Arche.Lessons.CircleInversion.Shared
open Arche.Lessons.CircleInversion.Circles (fin inv_fin circles)
open scoped ComplexConjugate

variable {O A B P Q O' : ℂ} {a b : ℝ}

/-- A position of the figure: the rods `OA`, `OB` of the length `a`, and the rhombus `APBQ` with
the side `b`. -/
structure Figure (a b : ℝ) (O A B P Q : ℂ) : Prop where
  OA : ‖A - O‖ = a
  OB : ‖B - O‖ = a
  AP : ‖P - A‖ = b
  PB : ‖P - B‖ = b
  BQ : ‖Q - B‖ = b
  QA : ‖Q - A‖ = b
  hAB : A ≠ B
  hPQ : P ≠ Q

/-! ### Step 1 -/

/-- The direction of the line `ℓ`, a number of absolute value `1` perpendicular to `AB`. -/
def dir (A B : ℂ) : ℂ := ((1 / ‖B - A‖ : ℝ) : ℂ) * (I * (B - A))

lemma norm_dir (h : A ≠ B) : ‖dir A B‖ = 1 := by
  have : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [dir, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- A point with the same distance from `A` and `B` lies on the line through the midpoint `M` with
the direction `dir`, and the theorem of Pythagoras holds with `h = |AM| = |AB| / 2`. -/
lemma on_line (h : A ≠ B) {X : ℂ} (e : ‖X - A‖ = ‖X - B‖) :
    ∃ x : ℝ, X = (A + B) / 2 + x * dir A B ∧ ‖X - A‖ ^ 2 = x ^ 2 + (‖B - A‖ / 2) ^ 2 := by
  set u := ‖B - A‖ with hu
  have u0 : 0 < u := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  have u2 : (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 = u ^ 2 := by
    rw [hu, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im]; ring
  have e2 := congrArg (· ^ 2) e
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im] at e2
  -- `x` is the coordinate of `X`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x * u = (X.im - (A.im + B.im) / 2) * (B.re - A.re) -
      (X.re - (A.re + B.re) / 2) * (B.im - A.im) := ⟨_, div_mul_cancel₀ _ u0.ne'⟩
  have perp : (X.re - (A.re + B.re) / 2) * (B.re - A.re) +
      (X.im - (A.im + B.im) / 2) * (B.im - A.im) = 0 := by linarith
  have xu : x / u * u ^ 2 = x * u := by field_simp
  have r : X.re - (A.re + B.re) / 2 = -(x / u) * (B.im - A.im) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 u0.ne')
    linear_combination (B.im - A.im) * hx + (B.re - A.re) * perp -
      (X.re - (A.re + B.re) / 2) * u2 + (B.im - A.im) * xu
  have i : X.im - (A.im + B.im) / 2 = (x / u) * (B.re - A.re) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 u0.ne')
    linear_combination -(B.re - A.re) * hx + (B.im - A.im) * perp -
      (X.im - (A.im + B.im) / 2) * u2 - (B.re - A.re) * xu
  refine ⟨x, Complex.ext ?_ ?_, ?_⟩
  · have : ((A + B) / 2 + x * dir A B : ℂ).re = (A.re + B.re) / 2 - x / u * (B.im - A.im) := by
      rw [dir, ← hu, add_re, re_ofReal_mul, re_ofReal_mul, I_mul_re, sub_im, div_ofNat_re, add_re]
      ring
    rw [this]; linarith
  · have : ((A + B) / 2 + x * dir A B : ℂ).im = (A.im + B.im) / 2 + x / u * (B.re - A.re) := by
      rw [dir, ← hu, add_im, im_ofReal_mul, im_ofReal_mul, I_mul_im, sub_re, div_ofNat_im, add_im]
      ring
    rw [this]; linarith
  · rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im,
      show X.re - A.re = -(x / u) * (B.im - A.im) + (B.re - A.re) / 2 by linarith,
      show X.im - A.im = x / u * (B.re - A.re) + (B.im - A.im) / 2 by linarith]
    have : (x / u) ^ 2 * u ^ 2 = x ^ 2 := by field_simp
    linear_combination ((x / u) ^ 2 + 1 / 4) * u2 + this

/-- Step 1: `O`, `P`, `Q` have the coordinates `o`, `p`, `-p` on the line, and
`(p - o) (-p - o) = a ^ 2 - b ^ 2`. -/
lemma step_one (hb : 0 < b) (hab : b < a) (F : Figure a b O A B P Q) :
    P ≠ O ∧ ∃ k : ℝ, 0 < k ∧ Q - O = k * (P - O) ∧ ‖P - O‖ * ‖Q - O‖ = a ^ 2 - b ^ 2 := by
  obtain ⟨o, eO, nO⟩ := on_line F.hAB (X := O)
    (by rw [norm_sub_rev, F.OA, norm_sub_rev, F.OB])
  obtain ⟨p, eP, nP⟩ := on_line F.hAB (X := P) (by rw [F.AP, F.PB])
  obtain ⟨q, eQ, nQ⟩ := on_line F.hAB (X := Q) (by rw [F.QA, F.BQ])
  rw [norm_sub_rev, F.OA] at nO
  rw [F.AP] at nP
  rw [F.QA] at nQ
  -- `M` is the midpoint of `P` and `Q`
  have hq : q = -p := by
    have : (q - p) * (q + p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by rw [eP, eQ, sub_eq_zero.mp h]) F.hPQ
    · linarith
  subst hq
  have prod : (p - o) * (-p - o) = a ^ 2 - b ^ 2 := by linarith
  have pos : 0 < (p - o) * (-p - o) := by rw [prod]; nlinarith
  have h1 : P - O = ((p - o : ℝ) : ℂ) * dir A B := by
    nth_rw 1 [eP, eO]; push_cast; ring
  have h2 : Q - O = ((-p - o : ℝ) : ℂ) * dir A B := by
    nth_rw 1 [eQ, eO]; push_cast; ring
  have p0 : p - o ≠ 0 := left_ne_zero_of_mul pos.ne'
  have d0 : dir A B ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_dir F.hAB]; exact one_ne_zero)
  refine ⟨?_, (-p - o) / (p - o), ?_, ?_, ?_⟩
  · rw [← sub_ne_zero, h1]; exact mul_ne_zero (ofReal_ne_zero.mpr p0) d0
  · rw [← mul_div_mul_left _ _ p0]; exact div_pos pos (mul_self_pos.mpr p0)
  · rw [h1, h2, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ p0]
  · rw [h1, h2, norm_mul, norm_mul, norm_dir F.hAB, mul_one, mul_one, norm_real, norm_real,
      ← norm_mul, Real.norm_of_nonneg pos.le, prod]

/-- `Q` is the image of `P` under the inversion around `O` with the radius `√(a² - b²)`. -/
lemma is_inversion (hb : 0 < b) (hab : b < a) (F : Figure a b O A B P Q) :
    inv O (√(a ^ 2 - b ^ 2)) P = Q := by
  obtain ⟨hP, k, hk, e, n⟩ := step_one hb hab F
  have c : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
  have hN : normSq (P - O) ≠ 0 := (normSq_pos.mpr (sub_ne_zero.mpr hP)).ne'
  have kn : a ^ 2 - b ^ 2 = k * normSq (P - O) := by
    rw [← n, e, norm_mul, norm_real, Real.norm_of_nonneg hk.le, normSq_eq_norm_sq]; ring
  rw [inv_coe _ hP, OnePoint.coe_eq_coe, ← ofReal_pow, Real.sq_sqrt c,
    CircleInversion.Touching.div_conj, kn, mul_div_cancel_right₀ _ hN, ← e]
  ring

/-! ### Step 2 -/

/-- The reflection in the line through `O` with the direction `d`. -/
def flip (O d x : ℂ) : ℂ := O + d / conj d * conj (x - O)

lemma flip_flip {d : ℂ} (hd : d ≠ 0) (x : ℂ) : flip O d (flip O d x) = x := by
  have : conj d ≠ 0 := (map_ne_zero _).mpr hd
  simp only [flip, add_sub_cancel_left, map_mul, map_div₀, conj_conj]
  field_simp; ring

/-- The circle around `O'` is symmetric in the line `OO'`. -/
lemma flip_circle (h : O' ≠ O) (x : ℂ) : ‖flip O (O' - O) x - O'‖ = ‖x - O'‖ := by
  have hd := sub_ne_zero.mpr h
  have hd' : conj (O' - O) ≠ 0 := (map_ne_zero _).mpr hd
  have : flip O (O' - O) x - O' = (O' - O) / conj (O' - O) * conj (x - O') := by
    rw [flip, show conj (x - O') = conj (x - O) - conj (O' - O) by simp]
    rw [mul_sub, div_mul_cancel₀ _ hd']; ring
  rw [this, norm_mul, norm_div, norm_conj, norm_conj, div_self (norm_ne_zero_iff.mpr hd), one_mul]

/-- The inversion commutes with the reflection. -/
lemma flip_fin {d : ℂ} (hd : d ≠ 0) (r : ℝ) {x : ℂ} (hx : x ≠ O) :
    flip O d x ≠ O ∧ fin O r (flip O d x) = flip O d (fin O r x) := by
  have hd' : conj d ≠ 0 := (map_ne_zero _).mpr hd
  have hx' := sub_ne_zero.mpr hx
  have hx2 : conj (x - O) ≠ 0 := (map_ne_zero _).mpr hx'
  constructor
  · rw [flip, Ne, add_eq_left]; exact mul_ne_zero (div_ne_zero hd hd') hx2
  · simp only [flip, fin, add_sub_cancel_left, map_mul, map_div₀, conj_conj, map_pow, conj_ofReal]
    field_simp

/-- The circle around `O'` through `O` goes to a line perpendicular to `OO'` that misses `O`. -/
lemma image_line (h : O' ≠ O) {r : ℝ} (hr : 0 < r) :
    inv O r '' circle O' ‖O' - O‖ =
      line (O' - O) ((conj (O' - O) * O).re + r ^ 2 / 2) := by
  set d := O' - O with hd'
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  have dn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have cd : conj d ≠ 0 := (map_ne_zero _).mpr hd
  have hC : IsCircle (circle O' ‖d‖) := ⟨O', _, dn, rfl⟩
  have hO : (O : Plane) ∈ circle O' ‖d‖ := by rw [mem_circle_coe, hd', norm_sub_rev]
  obtain ⟨⟨w, t, hw, e⟩, miss⟩ := (circles O hr).2.1.2.2.2.1 _ hC hO
  have inj := inv_involutive O hr
  rw [e, mem_line_coe] at miss
  -- the image is symmetric in the line `OO'`
  have sym {y : ℂ} (hy : (y : Plane) ∈ line w t) : (flip O d y : Plane) ∈ line w t := by
    rw [← e] at hy ⊢
    obtain ⟨x, hx, ex⟩ := hy
    induction x using OnePoint.rec with
    | infty => exact absurd hx (infty_notMem_circle _ _)
    | coe x =>
      have hxO : x ≠ O := by
        rintro rfl; rw [inv_centre] at ex; exact OnePoint.coe_ne_infty y ex.symm
      rw [inv_fin r hxO, OnePoint.coe_eq_coe] at ex
      obtain ⟨f1, f2⟩ := flip_fin hd r hxO
      refine ⟨(flip O d x : ℂ), ?_, ?_⟩
      · rw [mem_circle_coe] at hx ⊢; rw [hd', flip_circle h, ← hd', hx]
      · rw [inv_fin r f1, f2, ex]
  -- the image of the point opposite to `O` lies on the line `OO'`
  set X : ℂ := O + ((r ^ 2 / (2 * normSq d) : ℝ) : ℂ) * d with hX
  have nd : normSq d ≠ 0 := (normSq_pos.mpr hd).ne'
  have mX : (X : Plane) ∈ line w t := by
    rw [← e]
    refine ⟨((O + 2 * d : ℂ) : Plane), ?_, ?_⟩
    · rw [mem_circle_coe, show O + 2 * d - O' = d by rw [hd']; ring]
    · have h2 : O + 2 * d ≠ O := by rw [Ne, add_eq_left]; exact mul_ne_zero two_ne_zero hd
      rw [inv_coe r h2, OnePoint.coe_eq_coe, add_sub_cancel_left, ← ofReal_pow,
        CircleInversion.Touching.div_conj, hX, normSq_mul]
      have : normSq (2 : ℂ) = 4 := by simp; norm_num
      rw [this, ← mul_assoc]
      congr 2
      push_cast
      have : (normSq d : ℂ) ≠ 0 := ofReal_ne_zero.mpr nd
      field_simp; norm_num
  have mX' := mX
  rw [mem_line_coe] at mX
  -- a second point of the line, and its mirror image
  have mY : ((X + I * w : ℂ) : Plane) ∈ line w t := by
    rw [mem_line_coe, mul_add, add_re, mX, show conj w * (I * w) = (normSq w : ℂ) * I by
      rw [normSq_eq_conj_mul_self]; ring]
    simp
  have mY' := sym mY
  have fY : flip O d (X + I * w) = X - I * (d / conj d * conj w) := by
    simp only [flip, hX, map_add, map_sub, map_mul, conj_ofReal, conj_I]
    field_simp; ring
  rw [fY, mem_line_coe, mul_sub, sub_re, mX] at mY'
  have z : (conj w * (I * (d / conj d * conj w))).re = 0 := by linarith
  -- so `conj w * d` is real or imaginary
  set m := conj w * d with hm
  have sq : conj w * (I * (d / conj d * conj w)) = ((1 / normSq d : ℝ) : ℂ) * (I * (m * m)) := by
    have : (normSq d : ℂ) ≠ 0 := ofReal_ne_zero.mpr nd
    push_cast
    rw [normSq_eq_conj_mul_self, hm]
    field_simp
  rw [sq, re_ofReal_mul, mul_eq_zero, or_iff_right (by positivity), I_mul_re, mul_im,
    neg_eq_zero] at z
  have z' : m.re * m.im = 0 := by linarith
  have vX : (conj w * X).re = (conj w * O).re + r ^ 2 / (2 * normSq d) * m.re := by
    rw [hX, mul_add, add_re, mul_left_comm, re_ofReal_mul]
  have mre : m.re ≠ 0 := by
    -- otherwise the image contains `O`
    intro h0; rw [h0, mul_zero, add_zero] at vX; exact miss (vX ▸ mX)
  have mim : m.im = 0 := (mul_eq_zero.mp z').resolve_left mre
  -- `w` is a real multiple of `d`
  have cw : conj w = ((m.re / normSq d : ℝ) : ℂ) * conj d := by
    have : (normSq d : ℂ) ≠ 0 := ofReal_ne_zero.mpr nd
    have hm' : (m.re : ℂ) = conj w * d := by
      rw [← hm]; exact Complex.ext rfl (by simp [mim])
    push_cast
    rw [hm', normSq_eq_conj_mul_self]
    field_simp
  rw [e]
  ext q
  induction q using OnePoint.rec with
  | infty => simp
  | coe y =>
    have l : m.re / normSq d ≠ 0 := div_ne_zero mre nd
    have wt (y : ℂ) : (conj w * y).re = m.re / normSq d * (conj d * y).re := by
      rw [cw, mul_assoc, re_ofReal_mul]
    rw [mem_line_coe, mem_line_coe, ← mX, vX, wt y, wt O,
      show m.re / normSq d * (conj d * O).re + r ^ 2 / (2 * normSq d) * m.re =
        m.re / normSq d * ((conj d * O).re + r ^ 2 / 2) by field_simp]
    exact mul_right_inj' l

/-- x.geo.circles.linkage.solution. -/
theorem linkage (O : ℂ) {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    -- (a)
    (∀ A B P Q, Figure a b O A B P Q → P ≠ O ∧
      (∃ k : ℝ, 0 < k ∧ Q - O = k * (P - O)) ∧ ‖P - O‖ * ‖Q - O‖ = a ^ 2 - b ^ 2 ∧
      inv O (√(a ^ 2 - b ^ 2)) P = Q) ∧
    -- (b) the line `Re (conj (O' - O) * x) = τ` is perpendicular to `OO'`
    ∀ O' : ℂ, O' ≠ O → ∃ τ : ℝ, (O : Plane) ∉ line (O' - O) τ ∧
      inv O (√(a ^ 2 - b ^ 2)) '' circle O' ‖O' - O‖ = line (O' - O) τ ∧
      ∀ A B P Q, Figure a b O A B P Q → ‖P - O'‖ = ‖O' - O‖ →
        (Q : Plane) ∈ line (O' - O) τ ∧ ‖Q - O‖ ≤ a + b := by
  have c : 0 < a ^ 2 - b ^ 2 := by nlinarith
  refine ⟨fun A B P Q F => ?_, fun O' h => ⟨_, ?_, image_line h (Real.sqrt_pos.mpr c),
    fun A B P Q F hP => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨h1, k, h2, h3, h4⟩ := step_one hb hab F
    exact ⟨h1, ⟨k, h2, h3⟩, h4, is_inversion hb hab F⟩
  · rw [mem_line_coe, Real.sq_sqrt c.le]; intro e; linarith
  · rw [← image_line h (Real.sqrt_pos.mpr c), ← is_inversion hb hab F]
    exact ⟨_, (mem_circle_coe _ _ _).mpr hP, rfl⟩
  · have := norm_add_le (Q - A) (A - O)
    rw [sub_add_sub_cancel, F.QA, F.OA] at this
    linarith

end Arche.Lessons.Next.N10Circles.Linkage
end
