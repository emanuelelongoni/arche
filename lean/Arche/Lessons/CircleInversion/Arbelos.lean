import Arche.Lessons.CircleInversion.Steiner

/-! x.geo.inversion.arbelos.solution: the chain in the shoemaker's knife. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Arbelos

open Complex OnePoint Shared Touching Coaxal Steiner

/-- The circles with the diameters `[0, 1]`, `[0, c]` and `[c, 1]` on the real axis. -/
def bigK : Circ := (1 / 2, 1 / 2)
def smallL (c : ℝ) : Circ := ((c / 2 : ℝ), c / 2)
def first (c : ℝ) : Circ := (((1 + c) / 2 : ℝ), (1 - c) / 2)

/-- The hypotheses of the problem. -/
structure Knife (c : ℝ) (P : ℕ → Circ) : Prop where
  zero : P 0 = first c
  radius : ∀ n ≥ 1, 0 < (P n).2
  touchK : ∀ n ≥ 1, Touch (P n).set bigK.set
  touchL : ∀ n ≥ 1, Touch (P n).set (smallL c).set
  touchP : ∀ n ≥ 1, Touch (P n).set (P (n - 1)).set
  insideK : ∀ n ≥ 1, (P n).disc ⊆ bigK.disc
  outsideL : ∀ n ≥ 1, Disjoint (P n).disc (smallL c).disc
  outsideP : ∀ n ≥ 1, Disjoint (P n).disc (P (n - 1)).disc
  up : 0 < (P 1).1.im
  new : ∀ n ≥ 1, P (n + 1) ≠ P (n - 1)

variable {c : ℝ} {P : ℕ → Circ}

/-- All circles of the chain, also the first one, touch `K` from the inside and `L` from the
outside. -/
lemma dists (h0 : 0 < c) (h1 : c < 1) (h : Knife c P) (n : ℕ) :
    0 < (P n).2 ∧ ‖(P n).1 - bigK.1‖ = bigK.2 - (P n).2 ∧
      ‖(P n).1 - (smallL c).1‖ = (P n).2 + (smallL c).2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.zero]
    have a : (first c).1 - bigK.1 = ((c / 2 : ℝ) : ℂ) := by simp [first, bigK]; ring
    have b : (first c).1 - (smallL c).1 = ((1 / 2 : ℝ) : ℂ) := by simp [first, smallL]; ring
    rw [a, b, norm_real, norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by norm_num)]
    simp only [first, bigK, smallL]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · exact ⟨h.radius n hn,
      ((inside_iff _ _ (h.radius n hn) (by norm_num [bigK])).mp ⟨h.touchK n hn, h.insideK n hn⟩).2,
      (outside_iff _ _ (h.radius n hn) (half_pos h0)).mp ⟨h.touchL n hn, h.outsideL n hn⟩⟩

/-- `0` lies outside every circle of the chain. -/
lemma zero_outside (h0 : 0 < c) (h1 : c < 1) (h : Knife c P) (n : ℕ) :
    (P n).2 < ‖0 - (P n).1‖ := by
  obtain ⟨hs, d1, d2⟩ := dists h0 h1 h n
  have e1 := congrArg (· ^ 2) d1
  have e2 := congrArg (· ^ 2) d2
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, bigK, smallL, ofReal_re,
    ofReal_im] at e1 e2
  norm_num at e1
  set x := (P n).1
  set s := (P n).2
  -- the power of `0` with respect to the circle, in two ways
  have p1 : x.re ^ 2 + x.im ^ 2 - s ^ 2 = x.re - s := by linarith
  have p2 : x.re ^ 2 + x.im ^ 2 - s ^ 2 = c * (x.re + s) := by linarith
  have hx : 0 < x.re - s := by
    by_contra hn
    push Not at hn
    have : x.re + s ≤ 0 := by nlinarith
    nlinarith
  rw [zero_sub, norm_neg, ← pow_lt_pow_iff_left₀ hs.le (norm_nonneg _) two_ne_zero,
    ← normSq_eq_norm_sq, normSq_apply]
  linarith

/-- The formula for the image of a circle in the unit circle around `0`. -/
lemma move_zero (b : Circ) (hb : 0 < b.2) : move 0 b =
    ((1 / (‖b.1‖ ^ 2 - b.2 ^ 2) : ℝ) • b.1, 1 / (‖b.1‖ ^ 2 - b.2 ^ 2) * b.2) := by
  have e : sigma (unitAt 0) (cv b) = ((normSq b.1 - b.2 ^ 2) / b.2, (1 / b.2 : ℝ) • b.1, 1 / b.2) := by
    apply E_ext <;> simp [sigma, form_eq, unitAt, cv, vec] <;> ring
  rw [move, e, uv, normSq_eq_norm_sq]
  refine Prod.ext ?_ ?_
  · simp only [smul_smul]; congr 1; field_simp
  · simp only; field_simp

/-- The circles `K` and `L` go to parallel lines. -/
lemma image_KL (h0 : 0 < c) :
    inv 0 1 '' bigK.set = line 1 1 ∧ inv 0 1 '' (smallL c).set = line 1 (1 / c) := by
  have key (r : ℝ) (hr : 0 < r) : inv 0 1 '' circle ((r / 2 : ℝ) : ℂ) (r / 2) = line 1 (1 / r) := by
    have e : sigma (unitAt 0) (vec ((r / 2 : ℝ) : ℂ) (r / 2)) = (0, 1, 2 / r) := by
      apply E_ext <;> simp [sigma, form_eq, unitAt, vec, normSq_apply]
      all_goals first | exact hr.ne' | (field_simp; norm_num)
    rw [← K_vec _ (half_pos hr), ← invVec_unitAt, image_K (unitAt_oriented 0), e, K_line rfl]
    congr 1; field_simp
  refine ⟨?_, key c h0⟩
  have := key 1 one_pos
  simpa [bigK, Circ.set] using this

/-- The common radius of the images. -/
def rho (c : ℝ) : ℝ := 1 / 2 * (1 / c - 1)

/-- The image is a circle between the two lines: its radius, and the real part of its centre. -/
lemma image_between (h0 : 0 < c) (h1 : c < 1) (h : Knife c P) (n : ℕ) :
    (move 0 (P n)).2 = rho c ∧ (move 0 (P n)).1.re = 1 / 2 * (1 / c + 1) := by
  obtain ⟨hs, d1, d2⟩ := dists h0 h1 h n
  have hn := unitAt_oriented 0
  obtain ⟨e, pos, -⟩ := move_spec hs (zero_outside h0 h1 h n)
  -- inner products with the two circles, and then with the two lines
  have f1 : form (cv (P n)) (cv bigK) = 1 :=
    (form_cv hs (by norm_num [bigK])).2.mpr (by rw [d1])
  have f2 : form (cv (P n)) (cv (smallL c)) = -1 := (form_cv hs (half_pos h0)).1.mpr d2
  have l1 : sigma (unitAt 0) (cv bigK) = (0, 1, 2) := by
    apply E_ext <;> simp [sigma, form_eq, unitAt, cv, bigK, vec, normSq_apply] <;> norm_num
  have l2 : sigma (unitAt 0) (cv (smallL c)) = (0, 1, 2 / c) := by
    apply E_ext <;> simp [sigma, form_eq, unitAt, cv, smallL, vec, normSq_apply]
    all_goals first | exact h0.ne' | (field_simp; norm_num)
  rw [← form_sigma hn, ← e, l1, form_eq] at f1
  rw [← form_sigma hn, ← e, l2, form_eq] at f2
  set a := (move 0 (P n)).1 with ha
  set r := (move 0 (P n)).2 with hr
  simp only [cv, vec, real_smul, re_ofReal_mul, im_ofReal_mul, one_re, one_im, ← ha, ← hr] at f1 f2
  field_simp at f1 f2
  have a1 : a.re = 1 + r := by linarith
  rw [a1] at f2
  have a2 : r = rho c := by rw [rho]; field_simp; linarith
  refine ⟨a2, ?_⟩
  rw [a1, a2, rho]; ring

lemma rho_pos (h0 : 0 < c) (h1 : c < 1) : 0 < rho c := by
  have : 1 < 1 / c := by rw [lt_div_iff₀ h0]; linarith
  rw [rho]; linarith

/-- Step 1: the imaginary parts of the centres. All steps go up by `2 ρ`. -/
lemma heights (h0 : 0 < c) (h1 : c < 1) (h : Knife c P) (n : ℕ) :
    (move 0 (P n)).1.im = 2 * n * rho c := by
  have hn := unitAt_oriented 0
  have rp := rho_pos h0 h1
  have spec := fun n => move_spec (dists h0 h1 h n).1 (zero_outside h0 h1 h n)
  -- circles that follow each other
  have step (n : ℕ) : (move 0 (P (n + 1))).1.im = (move 0 (P n)).1.im + 2 * rho c ∨
      (move 0 (P (n + 1))).1.im = (move 0 (P n)).1.im - 2 * rho c := by
    have f : form (cv (P (n + 1))) (cv (P n)) = -1 :=
      (form_cv (dists h0 h1 h _).1 (dists h0 h1 h _).1).1.mpr
        ((outside_iff _ _ (dists h0 h1 h _).1 (dists h0 h1 h _).1).mp
          ⟨h.touchP (n + 1) (by omega), h.outsideP (n + 1) (by omega)⟩)
    rw [← form_sigma hn, ← (spec _).1, ← (spec _).1, (form_cv (spec _).2.1 (spec _).2.1).1,
      (image_between h0 h1 h _).1, (image_between h0 h1 h _).1,
      ← pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero, ← normSq_eq_norm_sq, normSq_apply,
      sub_re, sub_im, (image_between h0 h1 h _).2, (image_between h0 h1 h _).2] at f
    have : ((move 0 (P (n + 1))).1.im - (move 0 (P n)).1.im) ^ 2 = (2 * rho c) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with g | g
    · left; linarith
    · right; linarith
  -- the centre of `P n` is a positive multiple of the centre of its image, and conversely
  have mult (n : ℕ) : (move 0 (P n)).1.im = 1 / (‖(P n).1‖ ^ 2 - (P n).2 ^ 2) * (P n).1.im := by
    rw [move_zero _ (dists h0 h1 h n).1]; simp only [real_smul, im_ofReal_mul]
  have start : (move 0 (P 0)).1.im = 0 := by rw [mult, h.zero]; simp [first]
  have one : (move 0 (P 1)).1.im = 2 * rho c := by
    have pos : 0 < (move 0 (P 1)).1.im := by
      rw [mult]
      refine mul_pos (one_div_pos.mpr ?_) h.up
      have := zero_outside h0 h1 h 1
      rw [zero_sub, norm_neg] at this
      exact sub_pos.mpr (pow_lt_pow_left₀ this (dists h0 h1 h 1).1.le two_ne_zero)
    rcases step 0 with g | g <;> rw [start] at g
    · linarith
    · linarith
  suffices H : ∀ n : ℕ, (move 0 (P n)).1.im = 2 * n * rho c ∧
      (move 0 (P (n + 1))).1.im = 2 * (n + 1 : ℕ) * rho c from (H n).1
  intro n
  induction n with
  | zero => exact ⟨by rw [start]; simp, by rw [one]; simp⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rcases step (n + 1) with g | g
    · rw [g, ih.2]; push_cast; ring
    · -- a step down leads back to the circle before
      exfalso
      refine h.new (n + 1) (by omega) ?_
      rw [Nat.add_sub_cancel, ← (spec (n + 1 + 1)).2.2.2.1, ← (spec n).2.2.2.1]
      congr 1
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · rw [(image_between h0 h1 h _).2, (image_between h0 h1 h _).2]
      · rw [g, ih.2, ih.1]; push_cast; ring
      · rw [(image_between h0 h1 h _).1, (image_between h0 h1 h _).1]

/-- Step 2: `P n` is the image of its image. -/
lemma return_formula (h0 : 0 < c) (h1 : c < 1) (h : Knife c P) (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ (P n).1 = (t : ℂ) * (move 0 (P n)).1 ∧ (P n).2 = t * rho c ∧
      t = 1 / (‖(move 0 (P n)).1‖ ^ 2 - rho c ^ 2) := by
  obtain ⟨-, r0, out, back, -⟩ := move_spec (dists h0 h1 h n).1 (zero_outside h0 h1 h n)
  have rad := (image_between h0 h1 h n).1
  rw [zero_sub, norm_neg] at out
  have e := move_zero _ r0
  rw [back, rad] at e
  rw [rad] at out
  refine ⟨_, one_div_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ out (rho_pos h0 h1).le two_ne_zero)),
    ?_, congrArg Prod.snd e, rfl⟩
  rw [← real_smul]; exact congrArg Prod.fst e

/-- x.geo.inversion.arbelos.solution. The first part is the picture after the inversion, the second
part is the answer, and the third part is the numerical check. -/
theorem arbelos (h0 : 0 < c) (h1 : c < 1) (h : Knife c P) :
    (inv 0 1 '' bigK.set = line 1 1 ∧ inv 0 1 '' (smallL c).set = line 1 (1 / c) ∧
      ∀ n : ℕ, inv 0 1 '' (P n).set =
        circle ((1 / 2 * (1 / c + 1) : ℝ) + (2 * n * rho c : ℝ) * I) (rho c)) ∧
    (∀ n : ℕ, (P n).1.im = 2 * n * (P n).2) ∧
    (c = 1 / 2 → (P 1).1 = 1 / 2 + 1 / 3 * I ∧ (P 1).2 = 1 / 6) := by
  have centre (n : ℕ) : (move 0 (P n)).1 =
      (1 / 2 * (1 / c + 1) : ℝ) + (2 * n * rho c : ℝ) * I := by
    apply Complex.ext
    · rw [(image_between h0 h1 h n).2]; simp only [add_re, re_ofReal_mul, ofReal_re, I_re]; ring
    · rw [heights h0 h1 h n]; simp only [add_im, im_ofReal_mul, ofReal_im, I_im]; ring
  refine ⟨⟨(image_KL h0).1, (image_KL h0).2, fun n => ?_⟩, fun n => ?_, ?_⟩
  · have := (move_spec (dists h0 h1 h n).1 (zero_outside h0 h1 h n)).2.2.2.2.1
    rw [← invVec_unitAt, this, Circ.set, centre, (image_between h0 h1 h n).1]
  · obtain ⟨t, -, e1, e2, -⟩ := return_formula h0 h1 h n
    rw [e2]
    have := congrArg im e1
    rw [im_ofReal_mul, heights h0 h1 h n] at this
    linarith
  · rintro rfl
    obtain ⟨t, -, e1, e2, e3⟩ := return_formula h0 h1 h 1
    have hr : rho (1 / 2) = 1 / 2 := by norm_num [rho]
    rw [hr] at e2 e3
    have hc : (move 0 (P 1)).1 = 3 / 2 + I := by rw [centre, hr]; push_cast; ring
    rw [hc] at e1 e3
    have hN : ‖(3 / 2 + I : ℂ)‖ ^ 2 = 13 / 4 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp; norm_num
    have ht : t = 1 / 3 := by rw [e3, hN]; norm_num
    rw [ht] at e1 e2
    exact ⟨by rw [e1]; push_cast; ring, by rw [e2]; norm_num⟩

end Arche.Lessons.CircleInversion.Arbelos
end
