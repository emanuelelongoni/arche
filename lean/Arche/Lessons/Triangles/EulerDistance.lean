import Arche.Lessons.Triangles.SquareRoots

/-! `geo.triangles.euler-distance.proof`: scale the circumcircle to the unit circle. -/

noncomputable section
namespace Arche.Lessons.Triangles.EulerDistance
open Complex Centres SquareRoots

variable {a b c o : ℂ} {R : ℝ}

/-- Step 1: both formulas, by the change of scale. -/
lemma step1 (T : Triangle a b c) (C : IsCircumcircle a b c o R) {i ia : ℂ} {r ra : ℝ}
    (hi : IsIncentre a b c i r) (ha : IsExcentre a b c ia ra) :
    dist o i ^ 2 = R^2 - 2*R*r ∧ dist o ia ^ 2 = R^2 + 2*R*ra := by
  have hR := C.pos T
  obtain ⟨k, m, hk, hkR, ho, h1, h2, h3⟩ := normalise T C
  have T' := T.sim m hk
  obtain ⟨-, -, -, H⟩ := square_roots _ _ _ h1 h2 h3 T'.ne T'.rot.ne T'.rot.rot.ne
  obtain ⟨-, -, ib, ic, -, -, rb, rc, -, -, hb, hc, -⟩ := four_centres T
  obtain ⟨u, v, w, -, -, -, -, ⟨-, e1⟩, ⟨-, e2⟩, -⟩ := H _ _ _ _ _ _ _ _ (hi.sim m hk T)
    (ha.sim m hk T) (((hb _ _).2 ⟨rfl, rfl⟩).sim m hk T.rot)
    (((hc _ _).2 ⟨rfl, rfl⟩).sim m hk T.rot.rot)
  have d : ∀ z, ‖k * z + m‖ = 1 / R * dist o z := by
    intro z
    rw [← hkR, ← dist_sim k m o z, ho, dist_zero_left]
  rw [d, hkR] at e1 e2
  constructor
  · field_simp at e1; linear_combination e1
  · field_simp at e2; linear_combination e2

/-- Step 2: a chord at the distance `r` from the centre has the length `2√(R² - r²)`. -/
lemma chord {x y o : ℂ} {R r : ℝ} (h : x ≠ y) (hx : dist x o = R) (hy : dist y o = R)
    (hr : lineDist o x y = r) : dist x y = 2 * Real.sqrt (R^2 - r^2) := by
  have hd := dist_pos.2 h
  rw [lineDist_eq h, div_eq_iff hd.ne'] at hr
  have h2 : det x y o ^ 2 = (r * dist x y)^2 := by rw [← hr, sq_abs]
  have e := dist_sq x y
  have e1 := dist_sq x o; rw [hx] at e1
  have e2 := dist_sq y o; rw [hy] at e2
  have k : R^2 - r^2 = (dist x y / 2)^2 := by
    have hd2 : dist x y ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hd2
    -- `2 (o - x)·(y - x) = |y - x|²`, since `o` has equal distances from `x` and `y`
    have p : 2*((o.re-x.re)*(y.re-x.re) + (o.im-x.im)*(y.im-x.im)) = dist x y ^ 2 := by
      rw [e]; linear_combination e2 - e1
    have q : R^2 * dist x y ^ 2 = det x y o ^ 2 +
        ((o.re-x.re)*(y.re-x.re) + (o.im-x.im)*(y.im-x.im))^2 := by
      rw [e1, e]; simp only [det, sub_re, sub_im]; ring
    rw [show (o.re-x.re)*(y.re-x.re) + (o.im-x.im)*(y.im-x.im) = dist x y ^ 2 / 2 by linarith,
      h2] at q
    linear_combination q
  rw [k, Real.sqrt_sq (by positivity)]; ring

/-- Step 2: for an equilateral triangle there is a rotation, not the identity, that carries `a` to
`b`, `b` to `c` and `c` to `a`. -/
lemma rotation (T : Triangle a b c) (E : Equilateral a b c) :
    ∃ ω m : ℂ, ‖ω‖ = 1 ∧ ω ≠ 1 ∧ ω^2 + ω + 1 = 0 ∧ ω * a + m = b ∧ ω * b + m = c ∧
      ω * c + m = a := by
  have hab : b - a ≠ 0 := sub_ne_zero.2 T.ne.symm
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 hab
  obtain ⟨E1, E2⟩ := E
  rw [dist_comm a b, dist_comm b c, dist_eq, dist_eq] at E1
  rw [dist_comm b c, dist_eq, dist_eq] at E2
  set ω := (c - b) / (b - a) with hω
  have h : ω * (b - a) = c - b := div_mul_cancel₀ _ hab
  have n1 : ‖ω‖ = 1 := by rw [hω, norm_div, ← E1, div_self hn]
  have n2 : ‖1 + ω‖ = 1 := by
    have : (1 + ω) * (b - a) = c - a := by linear_combination h
    have := congrArg norm this
    rw [norm_mul, ← E2, ← E1] at this
    exact mul_right_cancel₀ hn (by rw [this, one_mul])
  have s1 := Complex.sq_norm ω
  have s2 := Complex.sq_norm (1 + ω)
  rw [n1, normSq_apply] at s1
  rw [n2, normSq_apply] at s2
  simp only [add_re, add_im, one_re, one_im] at s2
  have hre : ω.re = -1/2 := by linarith
  have q : ω^2 + ω + 1 = 0 := by
    rw [hre] at s1
    apply Complex.ext
    · simp [pow_two, hre]; linarith
    · simp [pow_two, hre]; ring
  refine ⟨ω, b - ω * a, n1, ?_, q, by ring, by linear_combination h, ?_⟩
  · intro h1; rw [h1] at hre; norm_num at hre
  · linear_combination (b - a) * q - ω * h

/-- Step 2: `O = I` holds exactly for the equilateral triangles. -/
lemma centres_agree (T : Triangle a b c) (C : IsCircumcircle a b c o R) {i : ℂ} {r : ℝ}
    (hi : IsIncentre a b c i r) : o = i ↔ Equilateral a b c := by
  constructor
  · rintro rfl
    have h1 := chord T.ne C.1 C.2.1 hi.2.2.2
    have h2 := chord T.rot.ne C.2.1 C.2.2 hi.2.1
    have h3 := chord T.rot.rot.ne C.2.2 C.1 hi.2.2.1
    exact ⟨h1.trans h2.symm, h2.trans h3.symm⟩
  · intro E
    obtain ⟨ω, m, n, hne, -, e1, e2, e3⟩ := rotation T E
    have h0 : ω ≠ 0 := by rintro rfl; simp at n
    -- the rotation fixes both centres
    have C' := C.sim (k := ω) m
    have I' := hi.sim m h0 T
    rw [e1, e2, e3] at C' I'
    have fo := (C'.unique T.rot C.rot).1
    have fi := (I'.unique T.rot hi.rot).1
    -- it has only one fixed point
    have : (ω - 1) * (o - i) = 0 := by linear_combination fo - fi
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))

/-- `geo.triangles.euler-distance.proof`: (a), (b) and (c), for every triangle. -/
theorem euler_distance (a b c o i ia : ℂ) (R r ra : ℝ) (T : Triangle a b c)
    (C : IsCircumcircle a b c o R) (hi : IsIncentre a b c i r) (ha : IsExcentre a b c ia ra) :
    dist o i ^ 2 = R^2 - 2*R*r ∧ dist o ia ^ 2 = R^2 + 2*R*ra ∧
      2*r ≤ R ∧ (R = 2*r ↔ Equilateral a b c) := by
  have hR := C.pos T
  obtain ⟨e1, e2⟩ := step1 T C hi ha
  refine ⟨e1, e2, ?_, ?_⟩
  · have : 0 ≤ R * (R - 2*r) := by nlinarith [sq_nonneg (dist o i)]
    linarith [nonneg_of_mul_nonneg_right this hR]
  · rw [← centres_agree T C hi, ← dist_eq_zero (x := o), ← sq_eq_zero_iff, e1,
      show R^2 - 2*R*r = R * (R - 2*r) by ring, mul_eq_zero, or_iff_right hR.ne', sub_eq_zero]

end Arche.Lessons.Triangles.EulerDistance
