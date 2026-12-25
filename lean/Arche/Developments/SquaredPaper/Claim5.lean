import Arche.Lessons.PlaneGeometry.LatticeTriangle

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.motions.right-angle.squared-paper`, the problem "Why no
crystal is a pentagon". The plane is the plane `ℂ` of the complex numbers. The corners of a regular
polygon are numbered by all integers, and the numbers go round: the corner `j + n` is the corner `j`.
-/

namespace Arche.Developments.SquaredPaper.Claim5

open Complex
open Arche.Lessons.PlaneGeometry

/-- The places of the crystal of `p` and `q`: all `k p + l q` with integers `k` and `l`. -/
def crystal (p q : ℂ) : Set ℂ := {z | ∃ k l : ℤ, z = k * p + l * q}

/-- The corner `M + r e^{i (φ + 2 π j / n)}` of a regular polygon with `n` corners, the centre `M`
and the radius `r`. -/
noncomputable def corner (M : ℂ) (r φ : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  M + r * exp ((φ + j * (2 * Real.pi / n) : ℝ) * I)

/-- Some regular polygon with `n` corners has all its corners in `S`. -/
def HasPolygon (S : Set ℂ) (n : ℕ) : Prop :=
  ∃ (M : ℂ) (r φ : ℝ), 0 < r ∧ ∀ j : ℤ, corner M r φ n j ∈ S

/-- The factor `2 cos (2 π / n) - 1`. -/
noncomputable def factor (n : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi / n) - 1

/-- The step from a corner to the next one is a multiplication by `e^{2 π i / n}`. -/
theorem corner_succ (M : ℂ) (r φ : ℝ) (n : ℕ) (j : ℤ) :
    corner M r φ n (j + 1) - M = (corner M r φ n j - M) * exp ((2 * Real.pi / n : ℝ) * I) := by
  simp only [corner, add_sub_cancel_left]
  rw [mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

theorem corner_period (M : ℂ) (r φ : ℝ) {n : ℕ} (hn : n ≠ 0) (j : ℤ) :
    corner M r φ n (j + n) = corner M r φ n j := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : ((φ + ((j + n : ℤ) : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I =
      ((φ + (j : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I + 2 * Real.pi * I := by
    push_cast; field_simp; ring
  unfold corner
  rw [e, exp_add, exp_two_pi_mul_I, mul_one]

/-- Part 1. The parts of the two neighbours at right angles to `P_j` cancel. -/
theorem part_one (M : ℂ) (r φ : ℝ) (n : ℕ) (j : ℤ) :
    corner M r φ n (j - 1) + corner M r φ n (j + 1) - corner M r φ n j - M =
      (factor n : ℂ) * (corner M r φ n j - M) := by
  have h1 := corner_succ M r φ n j
  have h2 := corner_succ M r φ n (j - 1)
  rw [sub_add_cancel] at h2
  have h3 : corner M r φ n (j - 1) - M =
      (corner M r φ n j - M) * exp (-(2 * Real.pi / n : ℝ) * I) := by
    rw [h2, mul_assoc, ← exp_add]; simp
  have h4 := two_cos ((2 * Real.pi / n : ℝ) : ℂ)
  have h5 : (factor n : ℂ) = 2 * cos ((2 * Real.pi / n : ℝ) : ℂ) - 1 := by
    unfold factor; push_cast; rfl
  rw [h5, h4]
  linear_combination h1 + h3

theorem step_bounds {n : ℕ} (h : n = 5 ∨ 7 ≤ n) :
    0 < Real.cos (2 * Real.pi / n) ∧ Real.cos (2 * Real.pi / n) < 1 ∧
      Real.cos (2 * Real.pi / n) ≠ 1 / 2 := by
  have hpi := Real.pi_pos
  have hn : (5 : ℝ) ≤ n := by
    exact_mod_cast (show 5 ≤ n by omega)
  have h0 : 0 < 2 * Real.pi / n := by positivity
  have h1 : 2 * Real.pi / n < Real.pi / 2 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩, ?_, ?_⟩
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  · rw [← Real.cos_pi_div_three]
    rcases h with rfl | h
    · refine (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_).ne
      push_cast; linarith
    · have h7 : (7 : ℝ) ≤ n := by exact_mod_cast h
      refine (Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) ?_).ne'
      rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem factor_bounds {n : ℕ} (h : n = 5 ∨ 7 ≤ n) : 0 < |factor n| ∧ |factor n| < 1 := by
  obtain ⟨h1, h2, h3⟩ := step_bounds h
  unfold factor
  refine ⟨abs_pos.2 fun e => h3 (by linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- A regular polygon that is shrunk or enlarged from its centre, by a positive or a negative factor,
is a regular polygon. -/
theorem scaled (M : ℂ) (r φ : ℝ) (n : ℕ) {f : ℝ} :
    ∃ φ' : ℝ, ∀ j : ℤ, M + (f : ℂ) * (corner M r φ n j - M) = corner M (|f| * r) φ' n j := by
  rcases le_or_gt 0 f with hf | hf
  · exact ⟨φ, fun j => by simp only [corner, abs_of_nonneg hf]; push_cast; ring⟩
  · refine ⟨φ + Real.pi, fun j => ?_⟩
    have e : ((φ + Real.pi + (j : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I =
        ((φ + (j : ℝ) * (2 * Real.pi / n) : ℝ) : ℂ) * I + Real.pi * I := by push_cast; ring
    simp only [corner, abs_of_neg hf]
    rw [e, exp_add_pi_mul_I]
    push_cast
    ring

theorem part_two (M : ℂ) (r φ : ℝ) (n : ℕ) : ∃ φ' : ℝ, ∀ j : ℤ,
    corner M r φ n (j - 1) + corner M r φ n (j + 1) - corner M r φ n j =
      corner M (|factor n| * r) φ' n j := by
  obtain ⟨φ', h⟩ := scaled M r φ n (f := factor n)
  exact ⟨φ', fun j => by rw [← h j]; linear_combination part_one M r φ n j⟩

section Crystal
variable {p q : ℂ}

theorem crystal_add {x y : ℂ} (hx : x ∈ crystal p q) (hy : y ∈ crystal p q) :
    x + y ∈ crystal p q := by
  obtain ⟨k, l, rfl⟩ := hx
  obtain ⟨k', l', rfl⟩ := hy
  exact ⟨k + k', l + l', by push_cast; ring⟩

theorem crystal_sub {x y : ℂ} (hx : x ∈ crystal p q) (hy : y ∈ crystal p q) :
    x - y ∈ crystal p q := by
  obtain ⟨k, l, rfl⟩ := hx
  obtain ⟨k', l', rfl⟩ := hy
  exact ⟨k - k', l - l', by push_cast; ring⟩

/-- The distance `h` of `p` from the line through 0 and `q`. -/
noncomputable def height (p q : ℂ) : ℝ := Metric.infDist p (Submodule.span ℝ {q} : Set ℂ)

theorem height_pos (hpq : LinearIndependent ℝ ![p, q]) : 0 < height p q := by
  have hc : IsClosed (Submodule.span ℝ {q} : Set ℂ) := Submodule.isClosed_of_finiteDimensional _
  refine (hc.notMem_iff_infDist_pos ⟨0, Submodule.zero_mem _⟩).1 fun h => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have := LinearIndependent.pair_iff.1 hpq (-1) c (by rw [hc]; simp)
  norm_num at this

theorem ne_zero_right (hpq : LinearIndependent ℝ ![p, q]) : q ≠ 0 := hpq.ne_zero 1

/-- `k p + l q` has at least the distance `|k| h` from 0. -/
theorem height_le (k l : ℤ) : |(k : ℝ)| * height p q ≤ ‖(k : ℂ) * p + l * q‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Int.cast_zero, abs_zero, zero_mul]; exact norm_nonneg _
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hm : (-(l / k : ℝ)) • q ∈ (Submodule.span ℝ {q} : Set ℂ) :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q)
  have h := Metric.infDist_le_dist_of_mem (x := p) hm
  have e : (k : ℂ) * p + l * q = k * (p - (-(l / k : ℝ)) • q) := by
    rw [real_smul]; push_cast; field_simp; ring
  rw [e, norm_mul, norm_intCast, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- A place other than 0 has at least the distance `min h |q|` from 0. -/
theorem least_distance {z : ℂ} (hz : z ∈ crystal p q) (h0 : z ≠ 0) :
    min (height p q) ‖q‖ ≤ ‖z‖ := by
  obtain ⟨k, l, rfl⟩ := hz
  have one : ∀ m : ℤ, m ≠ 0 → (1 : ℝ) ≤ |(m : ℝ)| := fun m hm => by
    exact_mod_cast Int.one_le_abs hm
  rcases eq_or_ne k 0 with rfl | hk
  · have hl : l ≠ 0 := by rintro rfl; simp at h0
    refine (min_le_right _ _).trans ?_
    rw [Int.cast_zero, zero_mul, zero_add, norm_mul, norm_intCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (one l hl)
  · exact (min_le_left _ _).trans
      ((le_mul_of_one_le_left Metric.infDist_nonneg (one k hk)).trans (height_le k l))

/-- Part 3. From one polygon come smaller and smaller ones, and the distances between neighbouring
corners become smaller than the least distance of the crystal. -/
theorem part_three (hpq : LinearIndependent ℝ ![p, q]) {n : ℕ} (hn : n = 5 ∨ 7 ≤ n) :
    ¬ HasPolygon (crystal p q) n := by
  rintro ⟨M, r, φ, hr, hP⟩
  obtain ⟨f0, f1⟩ := factor_bounds hn
  have descent : ∀ m : ℕ, ∃ φ' : ℝ, ∀ j : ℤ, corner M (|factor n| ^ m * r) φ' n j ∈ crystal p q := by
    intro m
    induction m with
    | zero => exact ⟨φ, by simpa using hP⟩
    | succ m ih =>
      obtain ⟨φ₁, h1⟩ := ih
      obtain ⟨φ₂, h2⟩ := part_two M (|factor n| ^ m * r) φ₁ n
      refine ⟨φ₂, fun j => ?_⟩
      rw [pow_succ', mul_assoc, ← h2 j]
      exact crystal_sub (crystal_add (h1 _) (h1 _)) (h1 _)
  have hδ : 0 < min (height p q) ‖q‖ := lt_min (height_pos hpq) (norm_pos_iff.2 (ne_zero_right hpq))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < min (height p q) ‖q‖ / (2 * r) by positivity) f1
  rw [lt_div_iff₀ (by positivity)] at hm
  obtain ⟨φ', h⟩ := descent m
  have hs : 0 < |factor n| ^ m * r := by positivity
  have nrm : ∀ j, ‖corner M (|factor n| ^ m * r) φ' n j - M‖ = |factor n| ^ m * r := fun j => by
    rw [corner, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hs.le]
  -- neighbouring corners are different
  have hne : corner M (|factor n| ^ m * r) φ' n (0 + 1) - corner M (|factor n| ^ m * r) φ' n 0 ≠ 0 :=
    fun e => by
      have h1 := corner_succ M (|factor n| ^ m * r) φ' n 0
      rw [sub_eq_zero.1 e] at h1
      have h2 : corner M (|factor n| ^ m * r) φ' n 0 - M ≠ 0 := by
        rw [← norm_pos_iff, nrm]; exact hs
      have h3 := congrArg re (mul_left_cancel₀ h2 ((mul_one _).trans h1))
      rw [one_re, exp_ofReal_mul_I_re] at h3
      exact (step_bounds hn).2.1.ne h3.symm
  have h4 := least_distance (crystal_sub (h (0 + 1)) (h 0)) hne
  have h5 := norm_sub_le (corner M (|factor n| ^ m * r) φ' n (0 + 1) - M)
    (corner M (|factor n| ^ m * r) φ' n 0 - M)
  rw [sub_sub_sub_cancel_right, nrm, nrm] at h5
  linarith

end Crystal

theorem factor_three : factor 3 = -2 := by
  have : 2 * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 := by push_cast; ring
  rw [factor, this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

theorem factor_four : factor 4 = -1 := by
  have : 2 * Real.pi / (4 : ℕ) = Real.pi / 2 := by push_cast; ring
  rw [factor, this, Real.cos_pi_div_two]; norm_num

theorem factor_six : factor 6 = 0 := by
  have : 2 * Real.pi / (6 : ℕ) = Real.pi / 3 := by push_cast; ring
  rw [factor, this, Real.cos_pi_div_three]; norm_num

/-- `e^{i π / 3}`, and its inverse, solve `w ^ 2 = w - 1`. -/
theorem sixth {e : ℝ} (he : e = 1 ∨ e = -1) :
    exp ((e * (Real.pi / 3) : ℝ) * I) ^ 2 = exp ((e * (Real.pi / 3) : ℝ) * I) - 1 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h : exp ((e * (Real.pi / 3) : ℝ) * I) = ((1 / 2 : ℝ) : ℂ) + ((e * (√3 / 2) : ℝ) : ℂ) * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rcases he with rfl | rfl <;>
      simp only [one_mul, neg_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [h]
  apply Complex.ext
  · simp [pow_two]; nlinarith
  · simp [pow_two]; ring

/-- Part 4, the hexagon. The corners go round in one of the two directions. -/
theorem hexagon {p q : ℂ} (hn : ‖p‖ = ‖q‖) (ha : InnerProductGeometry.angle p q = Real.pi / 3) :
    0 < ‖p‖ ∧ LinearIndependent ℝ ![p, q] ∧ ∃ (φ : ℝ) (e : ℤ), (e = 1 ∨ e = -1) ∧
      ∀ j : Fin 6, corner 0 ‖p‖ φ 6 (e * (j : ℕ)) = ![p, q, q - p, -p, -q, p - q] j := by
  have hpi := Real.pi_pos
  have hp : p ≠ 0 := by
    rintro rfl
    rw [InnerProductGeometry.angle_zero_left] at ha; linarith
  have hq : q ≠ 0 := by
    rintro rfl
    rw [InnerProductGeometry.angle_zero_right] at ha; linarith
  have hli : LinearIndependent ℝ ![p, q] := by
    rw [LinearIndependent.pair_iff' hp]
    rintro c rfl
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hc,
        InnerProductGeometry.angle_self_neg_of_ne_zero hp] at ha; linarith
    · simp at hq
    · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hc,
        InnerProductGeometry.angle_self hp] at ha; linarith
  refine ⟨norm_pos_iff.2 hp, hli, arg p, ?_⟩
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hq hp] at ha
  obtain ⟨e, he, harg⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ arg (q / p) = e * (Real.pi / 3) := by
    rcases (abs_eq (by positivity)).1 ha with h | h
    · exact ⟨1, .inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, .inr rfl, by rw [h]; simp⟩
  refine ⟨e, he, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = exp (((e : ℝ) * (Real.pi / 3) : ℝ) * I) := ⟨_, rfl⟩
  have hw2 : w ^ 2 = w - 1 := by
    rw [hw]; exact sixth (by rcases he with rfl | rfl <;> simp)
  have hqp : q = p * w := by
    have h1 := norm_mul_exp_arg_mul_I (q / p)
    rw [norm_div, ← hn, div_self (norm_ne_zero_iff.2 hp), ofReal_one, one_mul, harg, ← hw] at h1
    rw [h1]; field_simp
  have key : ∀ j : ℕ, corner 0 ‖p‖ (arg p) 6 (e * j) = p * w ^ j := fun j => by
    have e1 : ((arg p + ((e * j : ℤ) : ℝ) * (2 * Real.pi / (6 : ℕ)) : ℝ) : ℂ) * I =
        arg p * I + j * ((((e : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * I) := by push_cast; ring
    rw [corner, e1, exp_add, exp_natCast_mul, ← hw, zero_add, ← mul_assoc, norm_mul_exp_arg_mul_I]
  have w3 : w ^ 3 = -1 := by linear_combination (w + 1) * hw2
  intro j
  rw [key]
  fin_cases j <;> simp [hqp]
  · rw [hw2]; ring
  · rw [w3]; ring
  · rw [show w ^ 4 = w ^ 3 * w by ring, w3]; ring
  · rw [show w ^ 5 = w ^ 3 * w ^ 2 by ring, w3, hw2]; ring

/-- Every second corner of a regular hexagon is a corner of a triangle with three equal sides. -/
theorem hexagon_triangle {S : Set ℂ} (h : HasPolygon S 6) : HasPolygon S 3 := by
  obtain ⟨M, r, φ, hr, h⟩ := h
  refine ⟨M, r, φ, hr, fun j => ?_⟩
  have : corner M r φ 3 j = corner M r φ 6 (2 * j) := by
    unfold corner; congr 4; push_cast; ring
  rw [this]; exact h _

/-- The points of the plane with integer coordinates. -/
def squaredPaper : Set ℂ := {z | ∃ a b : ℤ, z.re = a ∧ z.im = b}

theorem squaredPaper_eq : squaredPaper = crystal 1 I := by
  ext z
  refine exists₂_congr fun a b => ?_
  rw [Complex.ext_iff]; simp

theorem independent_one_I : LinearIndependent ℝ ![(1 : ℂ), I] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- No triangle with three equal sides on squared paper, from the certificate of the atom. -/
theorem no_triangle : ¬ HasPolygon squaredPaper 3 := by
  rintro ⟨M, r, φ, hr, h⟩
  obtain ⟨w, hw⟩ : ∃ w, w = exp ((2 * Real.pi / (3 : ℕ) : ℝ) * I) := ⟨_, rfl⟩
  have w1 : ‖w‖ = 1 := by rw [hw, norm_exp_ofReal_mul_I]
  have w3 : w ^ 3 = 1 := by
    rw [hw, ← exp_natCast_mul, ← exp_two_pi_mul_I]; congr 1; push_cast; ring
  have hne : w ≠ 1 := fun e => by
    have h1 := congrArg re e
    rw [hw, exp_ofReal_mul_I_re, one_re] at h1
    have := factor_three
    unfold factor at this
    linarith
  have s1 := corner_succ M r φ 3 0
  have s2 := corner_succ M r φ 3 1
  rw [← hw] at s1 s2
  norm_num at s1 s2
  have hs : ‖corner M r φ 3 0 - M‖ = r := by
    rw [corner, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hr.le]
  obtain ⟨a₀, b₀, h0⟩ := h 0
  obtain ⟨a₁, b₁, h1⟩ := h 1
  obtain ⟨a₂, b₂, h2⟩ := h 2
  clear h hw
  generalize corner M r φ 3 0 = A at *
  generalize corner M r φ 3 1 = B at *
  generalize corner M r φ 3 2 = C at *
  have d1 : ‖B - A‖ = r * ‖w - 1‖ := by
    rw [← hs, ← norm_mul]; congr 1; linear_combination s1
  have d2 : ‖C - A‖ = r * ‖w - 1‖ := by
    rw [show C - A =
        (A - M) * (w - 1) * -(w ^ 2) by
          linear_combination s2 + w * s1 + (A - M) * (w3)]
    rw [norm_mul, norm_mul, hs, norm_neg, norm_pow, w1, one_pow, mul_one]
  have d3 : ‖B - C‖ = r * ‖w - 1‖ := by
    rw [show B - C =
        (A - M) * (w - 1) * -w by linear_combination (1 - w) * s1 - s2]
    rw [norm_mul, norm_mul, hs, norm_neg, w1, mul_one]
  have key : ∀ {x y : ℂ} {a b a' b' : ℤ}, x.re = a ∧ x.im = b → y.re = a' ∧ y.im = b' →
      ((LatticeTriangle.sq (a, b) (a', b') : ℤ) : ℝ) = ‖x - y‖ ^ 2 := fun {x y a b a' b'} hx hy => by
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, hx.1, hx.2, hy.1, hy.2,
      LatticeTriangle.sq]
    push_cast; ring
  have e1 := key h1 h0
  have e2 := key h2 h0
  have e3 := key h1 h2
  rw [d1] at e1
  rw [d2] at e2
  rw [d3] at e3
  have pos : 0 < (r * ‖w - 1‖) ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  exact LatticeTriangle.impossible (a₀, b₀) (a₁, b₁) (a₂, b₂) (by exact_mod_cast e1 ▸ pos)
    (by exact_mod_cast e2.trans e1.symm) (by exact_mod_cast e3.trans e1.symm)

theorem square : HasPolygon squaredPaper 4 := by
  refine ⟨0, 1, 0, one_pos, fun j => ?_⟩
  have e : corner 0 1 0 4 j = I ^ j := by
    have e1 : ((0 + (j : ℝ) * (2 * Real.pi / (4 : ℕ)) : ℝ) : ℂ) * I = j * (Real.pi / 2 * I) := by
      push_cast; ring
    rw [corner, zero_add, ofReal_one, one_mul, e1, exp_intCast_mul, exp_pi_div_two_mul_I]
  rw [e, squaredPaper_eq]
  have h1 : (1 : ℂ) ∈ crystal 1 I := ⟨1, 0, by simp⟩
  have hI : I ∈ crystal 1 I := ⟨0, 1, by simp⟩
  have h0 : (0 : ℂ) ∈ crystal 1 I := ⟨0, 0, by simp⟩
  rw [← Int.emod_add_mul_ediv j 4, zpow_add₀ I_ne_zero, zpow_mul,
    show I ^ (4 : ℤ) = 1 by exact_mod_cast I_pow_four, one_zpow, mul_one]
  have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hj with h | h | h | h <;> rw [h]
  · simpa using h1
  · simpa using hI
  · rw [show I ^ (2 : ℤ) = 0 - 1 by simp [zpow_ofNat]]; exact crystal_sub h0 h1
  · rw [show I ^ (3 : ℤ) = 0 - I by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, I_pow_three, zero_sub]]
    exact crystal_sub h0 hI

/-! ### Turns that keep the crystal -/

/-- The turn of the plane about `M` by the angle `α`. -/
noncomputable def turn (M : ℂ) (α : ℝ) (z : ℂ) : ℂ := M + (z - M) * exp (α * I)

/-- The turn by `α`, done `j` times, is the turn by `j α`. -/
theorem turn_iterate (M : ℂ) (α : ℝ) (j : ℕ) (z : ℂ) :
    (turn M α)^[j] z = turn M (j * α) z := by
  induction j with
  | zero => simp [turn]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [turn, add_sub_cancel_left]
    rw [mul_assoc, ← exp_add]
    congr 3
    push_cast; ring

/-- The images of a point other than `M` are the corners of a regular polygon around `M`. -/
theorem orbit (M : ℂ) {P : ℂ} (hP : P ≠ M) : ∃ r φ : ℝ, 0 < r ∧ ∀ n j : ℕ,
    (turn M (2 * Real.pi / n))^[j] P = corner M r φ n j := by
  refine ⟨‖P - M‖, arg (P - M), norm_pos_iff.2 (sub_ne_zero.2 hP), fun n j => ?_⟩
  rw [turn_iterate, turn, corner]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I (P - M)]
  rw [mul_assoc, ← exp_add]
  congr 3
  push_cast; ring

/-- If the turn by `360°/n` sends a set with a point other than `M` into itself, then the set
contains the corners of a regular polygon. -/
theorem polygon_of_turn {S : Set ℂ} {M P : ℂ} {n : ℕ} (hn : n ≠ 0) (hS : P ∈ S) (hP : P ≠ M)
    (h : Set.MapsTo (turn M (2 * Real.pi / n)) S S) : HasPolygon S n := by
  obtain ⟨r, φ, hr, e⟩ := orbit M hP
  refine ⟨M, r, φ, hr, fun j => ?_⟩
  -- the corner `j` is a corner with a number that is not negative
  have shift : ∀ m : ℕ, corner M r φ n (j + m * n) = corner M r φ n j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih, ← corner_period M r φ hn (j + m * n)]
      congr 1; push_cast; ring
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have pos : 0 ≤ j + (j.natAbs : ℤ) * n := by
    have : (j.natAbs : ℤ) ≤ j.natAbs * n := le_mul_of_one_le_right (by positivity) hn'
    omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le pos
  rw [← shift j.natAbs, hk, ← e]
  exact h.iterate k hS

/-- The turn by `360°/n` in the other direction, done `n - 1` times, is the turn by `360°/n`. -/
theorem turn_back (M : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (turn M (-(2 * Real.pi / n)))^[n - 1] = turn M (2 * Real.pi / n) := by
  funext z
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : (((n - 1 : ℕ) * -(2 * Real.pi / n) : ℝ) : ℂ) * I + 2 * Real.pi * I =
      ((2 * Real.pi / n : ℝ) : ℂ) * I := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn)]
    push_cast; field_simp; ring
  rw [turn_iterate, turn, turn, ← e, exp_add, exp_two_pi_mul_I, mul_one]

/-- The places `M₀ + k p + l q` of a crystal that is put anywhere in the plane. -/
def crystalAt (M₀ p q : ℂ) : Set ℂ := {z | ∃ k l : ℤ, z = M₀ + k * p + l * q}

/-- No turn by `360°/n` with `n = 5` or `n ≥ 7` sends a crystal into itself, wherever its centre
is. -/
theorem no_turn {p q : ℂ} (hpq : LinearIndependent ℝ ![p, q]) (M₀ M : ℂ) {n : ℕ}
    (hn : n = 5 ∨ 7 ≤ n) :
    ¬ Set.MapsTo (turn M (2 * Real.pi / n)) (crystalAt M₀ p q) (crystalAt M₀ p q) := by
  intro h
  -- of the two places `M₀` and `M₀ + q` one is not the centre
  obtain ⟨P, hS, hP⟩ : ∃ P ∈ crystalAt M₀ p q, P ≠ M := by
    by_cases h0 : M₀ = M
    · exact ⟨M₀ + q, ⟨0, 1, by simp⟩, by simpa [h0] using ne_zero_right hpq⟩
    · exact ⟨M₀, ⟨0, 0, by simp⟩, h0⟩
  obtain ⟨C, r, φ, hr, hc⟩ := polygon_of_turn (by omega) hS hP h
  refine part_three hpq hn ⟨C - M₀, r, φ, hr, fun j => ?_⟩
  obtain ⟨k, l, e⟩ := hc j
  refine ⟨k, l, ?_⟩
  unfold corner at e ⊢
  linear_combination e

/-- The claim `m5`. -/
theorem certificate :
    -- the numbers of the corners go round
    (∀ (M : ℂ) (r φ : ℝ) (n : ℕ) (j : ℤ), 3 ≤ n → corner M r φ n (j + n) = corner M r φ n j) ∧
    -- (1)
    (∀ (M : ℂ) (r φ : ℝ) (n : ℕ) (j : ℤ), 3 ≤ n → 0 < r →
      corner M r φ n (j - 1) + corner M r φ n (j + 1) - corner M r φ n j - M =
        ((2 * Real.cos (2 * Real.pi / n) - 1 : ℝ) : ℂ) * (corner M r φ n j - M)) ∧
    -- (2)
    (∀ n : ℕ, n = 5 ∨ 7 ≤ n →
      (0 < |2 * Real.cos (2 * Real.pi / n) - 1| ∧ |2 * Real.cos (2 * Real.pi / n) - 1| < 1) ∧
      ∀ (M : ℂ) (r φ : ℝ), 0 < r →
        (∃ r' φ' : ℝ, 0 < r' ∧ r' < r ∧ ∀ j : ℤ,
          corner M r φ n (j - 1) + corner M r φ n (j + 1) - corner M r φ n j =
            corner M r' φ' n j) ∧
        ∀ p q : ℂ, LinearIndependent ℝ ![p, q] → (∀ j : ℤ, corner M r φ n j ∈ crystal p q) →
          ∀ j : ℤ, corner M r φ n (j - 1) + corner M r φ n (j + 1) - corner M r φ n j ∈
            crystal p q) ∧
    -- (3), with `h` the distance of `p` from the line of `q`
    (∀ p q : ℂ, LinearIndependent ℝ ![p, q] →
      (∀ n : ℕ, n = 5 ∨ 7 ≤ n → ¬ HasPolygon (crystal p q) n) ∧
      0 < min (Metric.infDist p (Submodule.span ℝ {q} : Set ℂ)) ‖q‖ ∧
      (∀ z ∈ crystal p q, z ≠ 0 →
        min (Metric.infDist p (Submodule.span ℝ {q} : Set ℂ)) ‖q‖ ≤ ‖z‖) ∧
      ∀ x ∈ crystal p q, ∀ y ∈ crystal p q, x - y ∈ crystal p q) ∧
    -- (4), the factors
    (2 * Real.cos (2 * Real.pi / 3) - 1 = -2 ∧ 2 * Real.cos (2 * Real.pi / 4) - 1 = -1 ∧
      2 * Real.cos (2 * Real.pi / 6) - 1 = 0) ∧
    -- (4), the hexagon: `p` and `q` are linearly independent, and the six places are the corners in
    -- this order, going round in one of the two directions
    (∀ p q : ℂ, ‖p‖ = ‖q‖ → InnerProductGeometry.angle p q = Real.pi / 3 →
      LinearIndependent ℝ ![p, q] ∧
      (∀ j : Fin 6, (![p, q, q - p, -p, -q, p - q] : Fin 6 → ℂ) j ∈ crystal p q) ∧
      ∃ (r φ : ℝ) (e : ℤ), 0 < r ∧ (e = 1 ∨ e = -1) ∧
        ∀ j : Fin 6, corner 0 r φ 6 (e * (j : ℕ)) = ![p, q, q - p, -p, -q, p - q] j) ∧
    -- (4), there are such `p` and `q`
    (∃ p q : ℂ, ‖p‖ = ‖q‖ ∧ InnerProductGeometry.angle p q = Real.pi / 3) ∧
    -- (5)
    (∀ n : ℕ, 3 ≤ n → (HasPolygon {z : ℂ | ∃ a b : ℤ, z.re = a ∧ z.im = b} n ↔ n = 4)) ∧
    -- (6) turns: the images of a point other than the centre are the corners of a regular polygon,
    (∀ M P : ℂ, P ≠ M → ∃ r φ : ℝ, 0 < r ∧ ∀ n j : ℕ,
      (fun z => M + (z - M) * exp ((2 * Real.pi / n : ℝ) * I))^[j] P = corner M r φ n j) ∧
    -- and for `n = 5` and `n ≥ 7` no turn by `360°/n`, in either direction and about any point `M`,
    -- a place or not, sends the crystal of all `M₀ + k p + l q` into itself
    ∀ p q : ℂ, LinearIndependent ℝ ![p, q] → ∀ (M₀ M : ℂ) (n : ℕ), n = 5 ∨ 7 ≤ n →
      ∀ e : ℝ, e = 1 ∨ e = -1 →
        ¬ Set.MapsTo (fun z => M + (z - M) * exp ((e * (2 * Real.pi / n) : ℝ) * I))
          {z | ∃ k l : ℤ, z = M₀ + k * p + l * q} {z | ∃ k l : ℤ, z = M₀ + k * p + l * q} := by
  refine ⟨fun M r φ n j hn => corner_period M r φ (by omega) j,
    fun M r φ n j _ _ => part_one M r φ n j, fun n hn => ⟨factor_bounds hn, fun M r φ hr => ⟨?_, ?_⟩⟩,
    fun p q hpq => ⟨fun n hn => part_three hpq hn, ?_, fun z hz h0 => least_distance hz h0,
      fun x hx y hy => crystal_sub hx hy⟩,
    ⟨factor_three, factor_four, factor_six⟩, fun p q hn ha => ?_, ?_, fun n hn => ⟨fun h => ?_, ?_⟩,
    fun M P hP => orbit M hP, fun p q hpq M₀ M n hn e he h => ?_⟩
  · obtain ⟨f0, f1⟩ := factor_bounds hn
    obtain ⟨φ', h⟩ := part_two M r φ n
    exact ⟨|factor n| * r, φ', by positivity, mul_lt_of_lt_one_left hr f1, h⟩
  · exact fun p q _ h j => crystal_sub (crystal_add (h _) (h _)) (h _)
  · exact lt_min (height_pos hpq) (norm_pos_iff.2 (ne_zero_right hpq))
  · obtain ⟨h1, h2, φ, e, he, h3⟩ := hexagon hn ha
    refine ⟨h2, fun j => ?_, ‖p‖, φ, e, h1, he, h3⟩
    have hp : p ∈ crystal p q := ⟨1, 0, by simp⟩
    have hq : q ∈ crystal p q := ⟨0, 1, by simp⟩
    have h0 : (0 : ℂ) ∈ crystal p q := ⟨0, 0, by simp⟩
    fin_cases j
    · exact hp
    · exact hq
    · exact crystal_sub hq hp
    · simpa using crystal_sub h0 hp
    · simpa using crystal_sub h0 hq
    · exact crystal_sub hp hq
  · refine ⟨1, exp ((Real.pi / 3 : ℝ) * I), by rw [norm_exp_ofReal_mul_I, norm_one], ?_⟩
    have hpi := Real.pi_pos
    rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg (exp_ne_zero _) one_ne_zero,
      div_one, arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩,
      abs_of_pos (by positivity)]
  · by_contra h4
    have hn' : n = 3 ∨ n = 6 ∨ (n = 5 ∨ 7 ≤ n) := by omega
    rcases hn' with rfl | rfl | h5
    · exact no_triangle h
    · exact no_triangle (hexagon_triangle h)
    · exact part_three independent_one_I h5 (squaredPaper_eq ▸ h)
  · rintro rfl
    exact square
  · rcases he with rfl | rfl
    · rw [one_mul] at h
      exact no_turn hpq M₀ M hn h
    · rw [neg_one_mul] at h
      refine no_turn hpq M₀ M hn ?_
      rw [← turn_back M (show n ≠ 0 by omega)]
      exact Set.MapsTo.iterate h (n - 1)

end Arche.Developments.SquaredPaper.Claim5
