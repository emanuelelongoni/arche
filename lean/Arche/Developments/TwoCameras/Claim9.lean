import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the problem "Which moment?".
-/

/-- `f` has a slope at every `x > 0`, and `m` is the only `x > 0` at which this slope is the average
slope of `f` from `a` to `b`. -/
def OnlyPoint (f : ℝ → ℝ) (a b m : ℝ) : Prop :=
  0 < m ∧ ∀ x > 0, ∃ c, HasDerivAt f c x ∧ (c = (f b - f a) / (b - a) ↔ x = m)

/-- By the mean value theorem the only point lies between `a` and `b`. -/
theorem between {f : ℝ → ℝ} {a b m : ℝ} (ha : 0 < a) (ab : a < b) (h : OnlyPoint f a b m) :
    m ∈ Ioo a b := by
  have d : ∀ x > 0, DifferentiableAt ℝ f x := fun x hx =>
    let ⟨_, hc, _⟩ := h.2 x hx; hc.differentiableAt
  obtain ⟨t, ht, e⟩ := Arche.Lessons.Derivatives.MeanValue.one ab
    (fun x hx => (d x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => d x (ha.trans hx.1))
  obtain ⟨c, hc, iff⟩ := h.2 t (ha.trans ht.1)
  rw [hc.deriv] at e
  exact iff.1 ((eq_div_iff (sub_pos.2 ab).ne').2 e.symm) ▸ ht

/-- The claim `m9`. -/
theorem certificate :
    (∀ a b : ℝ, 0 < a → a < b →
      OnlyPoint (fun x => x ^ 2) a b ((a + b) / 2) ∧
      OnlyPoint (fun x => 1 / x) a b √(a * b) ∧
      OnlyPoint (fun x => x ^ 3) a b √((a ^ 2 + a * b + b ^ 2) / 3) ∧
      OnlyPoint (fun x => √x) a b (((√a + √b) / 2) ^ 2) ∧
      -- all four lie between `a` and `b`, the first two without the mean value theorem
      (a + b) / 2 ∈ Ioo a b ∧ √(a * b) ∈ Ioo a b ∧
      √((a ^ 2 + a * b + b ^ 2) / 3) ∈ Ioo a b ∧ ((√a + √b) / 2) ^ 2 ∈ Ioo a b) ∧
    -- the four means of 1 and 4, and their order
    (((1 : ℝ) + 4) / 2 = 2.5 ∧ √(1 * 4) = 2 ∧ √((1 ^ 2 + 1 * 4 + 4 ^ 2) / 3) = √7 ∧
      ((√1 + √4) / 2) ^ 2 = 2.25) ∧
    ((2 : ℝ) < 2.25 ∧ (2.25 : ℝ) < 2.5 ∧ 2.5 < √7 ∧ 2.64 < √7 ∧ √7 < 2.65) := by
  have s4 : √4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨fun a b ha ab => ?_, ⟨by norm_num, by rw [one_mul, s4], by norm_num,
    by rw [s4, Real.sqrt_one]; norm_num⟩, by norm_num, by norm_num,
    Real.lt_sqrt_of_sq_lt (by norm_num), Real.lt_sqrt_of_sq_lt (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  have hb : 0 < b := ha.trans ab
  have hab : b - a ≠ 0 := (sub_pos.2 ab).ne'
  have p1 : OnlyPoint (fun x => x ^ 2) a b ((a + b) / 2) := by
    refine ⟨by positivity, fun x _ => ⟨2 * x, by simpa using hasDerivAt_pow 2 x, ?_⟩⟩
    rw [show (b ^ 2 - a ^ 2) / (b - a) = a + b by field_simp; ring]
    constructor <;> intro h <;> linarith
  have p2 : OnlyPoint (fun x => 1 / x) a b √(a * b) := by
    refine ⟨by positivity, fun x hx => ⟨-(1 / x ^ 2), ?_, ?_⟩⟩
    · simpa using hasDerivAt_inv hx.ne'
    · rw [show (1 / b - 1 / a) / (b - a) = -(1 / (a * b)) by field_simp; ring, neg_inj,
        one_div, one_div, inv_inj, eq_comm (a := x), Real.sqrt_eq_iff_mul_self_eq (by positivity)
        hx.le, ← sq, eq_comm]
  have p3 : OnlyPoint (fun x => x ^ 3) a b √((a ^ 2 + a * b + b ^ 2) / 3) := by
    refine ⟨by positivity, fun x hx => ⟨3 * x ^ 2, by simpa using hasDerivAt_pow 3 x, ?_⟩⟩
    rw [show (b ^ 3 - a ^ 3) / (b - a) = a ^ 2 + a * b + b ^ 2 by field_simp; ring,
      eq_comm (a := x), Real.sqrt_eq_iff_mul_self_eq (by positivity) hx.le]
    constructor <;> intro h <;> linarith
  have p4 : OnlyPoint (fun x => √x) a b (((√a + √b) / 2) ^ 2) := by
    have sa := Real.sqrt_pos.2 ha
    have sb := Real.sqrt_pos.2 hb
    refine ⟨by positivity, fun x hx => ⟨1 / (2 * √x), Real.hasDerivAt_sqrt hx.ne', ?_⟩⟩
    have sx := Real.sqrt_pos.2 hx
    have ne : √b - √a ≠ 0 := (sub_pos.2 (Real.sqrt_lt_sqrt ha.le ab)).ne'
    have e : (√b - √a) / (b - a) = 1 / (√a + √b) := by
      rw [div_eq_div_iff hab (by positivity)]
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    rw [e, one_div, one_div, inv_inj]
    constructor
    · intro h
      rw [← h, mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hx.le]
    · intro h
      rw [h, Real.sqrt_sq (by positivity)]
      ring
  exact ⟨p1, p2, p3, p4, ⟨by linarith, by linarith⟩,
    ⟨Real.lt_sqrt_of_sq_lt (by nlinarith), (Real.sqrt_lt' hb).2 (by nlinarith)⟩,
    between ha ab p3, between ha ab p4⟩

end Arche.Developments.TwoCameras.Claim9
