import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! geo.incidence.turns-are-lines: the turns that carry `p` to `q` are a line in space. -/

noncomputable section
open Complex
namespace Arche.Lessons.Next.N10Incidence.TurnsLines

/-- The turn about `c` by the angle `θ` to the left. -/
def turn (c : ℂ) (θ : ℝ) (z : ℂ) : ℂ := c + exp (θ * I) * (z - c)

/-- The point of `ℂ × ℝ` that describes the turn about `c` by `θ`. -/
def pt (c : ℂ) (θ : ℝ) : ℂ × ℝ := (c, Real.cot (θ / 2))

/-- The angles strictly between `0` and a full turn. -/
abbrev Angles : Set ℝ := Set.Ioo 0 (2 * Real.pi)

/-- The point of `ℓ_{p,q}` with the height `t`. -/
def linePt (p q : ℂ) (t : ℝ) : ℂ × ℝ := ((p + q) / 2 + I * (q - p) / 2 * t, t)

/-- The line `ℓ_{p,q}`. -/
def ell (p q : ℂ) : Set (ℂ × ℝ) := Set.range (linePt p q)

/-- Two sets are parallel if one is a translate of the other. For lines this includes equal ones. -/
def Parallel (ℓ m : Set (ℂ × ℝ)) : Prop := ∃ v : ℂ × ℝ, m = (fun x => v + x) '' ℓ

/-! ### Step 1 -/

lemma sin_pos {θ : ℝ} (h : θ ∈ Angles) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

/-- `e^{iθ/2} = sin (θ/2) (t + i)` with `t = cot (θ/2)`. -/
lemma half {θ : ℝ} (h : θ ∈ Angles) :
    exp ((θ / 2 : ℝ) * I) = Real.sin (θ / 2) * ((Real.cot (θ / 2) : ℝ) + I) := by
  have hs : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast (sin_pos h).ne'
  rw [Real.cot_eq_cos_div_sin, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ofReal_div]
  field_simp

/-- `e^{-iθ/2} = sin (θ/2) (t - i)`. -/
lemma half' {θ : ℝ} (h : θ ∈ Angles) :
    exp (-((θ / 2 : ℝ) * I)) = Real.sin (θ / 2) * ((Real.cot (θ / 2) : ℝ) - I) := by
  have hs : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast (sin_pos h).ne'
  rw [Real.cot_eq_cos_div_sin, ← neg_mul, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin,
    ofReal_div]
  field_simp
  ring

lemma double (θ : ℝ) : exp (θ * I) = exp ((θ / 2 : ℝ) * I) * exp ((θ / 2 : ℝ) * I) := by
  rw [← exp_add]; congr 1; push_cast; ring

/-- The factor `i e^{-iθ/2} / (2 sin (θ/2))` of the prose. -/
def factor (θ : ℝ) : ℂ := I * exp (-((θ / 2 : ℝ) * I)) / (2 * Real.sin (θ / 2))

/-- `1 - e^{iθ} = -2i e^{iθ/2} sin (θ/2)`, so the factor times `1 - e^{iθ}` is `1`. -/
lemma factor_mul {θ : ℝ} (h : θ ∈ Angles) : factor θ * (1 - exp (θ * I)) = 1 := by
  have hs : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast (sin_pos h).ne'
  have e : exp (-((θ / 2 : ℝ) * I)) * exp ((θ / 2 : ℝ) * I) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have chord : 1 - exp (θ * I) = -2 * I * exp ((θ / 2 : ℝ) * I) * Real.sin (θ / 2) := by
    rw [double]
    have d : exp ((θ / 2 : ℝ) * I) - exp (-((θ / 2 : ℝ) * I)) = 2 * I * Real.sin (θ / 2) := by
      rw [half h, half' h]; ring
    linear_combination -e - exp ((θ / 2 : ℝ) * I) * d
  rw [chord, factor]
  generalize exp (-((θ / 2 : ℝ) * I)) = u at e ⊢
  generalize exp ((θ / 2 : ℝ) * I) = w at e ⊢
  field_simp
  linear_combination (-I ^ 2) * e - I_sq

/-- The right side after the multiplication. -/
lemma factor_right {θ : ℝ} (h : θ ∈ Angles) (p q : ℂ) :
    factor θ * (q - exp (θ * I) * p) =
      (p + q) / 2 + I * (q - p) / 2 * (Real.cot (θ / 2) : ℝ) := by
  have hs : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast (sin_pos h).ne'
  have e : exp (-((θ / 2 : ℝ) * I)) * exp ((θ / 2 : ℝ) * I) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have a : factor θ * (q - exp (θ * I) * p) =
      I * (exp (-((θ / 2 : ℝ) * I)) * q - exp ((θ / 2 : ℝ) * I) * p) /
        (2 * Real.sin (θ / 2)) := by
    rw [double, factor, div_mul_eq_mul_div]
    congr 1
    linear_combination (-I * exp ((θ / 2 : ℝ) * I) * p) * e
  rw [a, half h, half' h]
  field_simp
  linear_combination (-(p + q)) * I_sq

/-- The turn carries `p` to `q` exactly if its point lies on `ℓ_{p,q}`. -/
lemma turn_iff {θ : ℝ} (h : θ ∈ Angles) (c p q : ℂ) : turn c θ p = q ↔ pt c θ ∈ ell p q := by
  have hf : factor θ ≠ 0 := left_ne_zero_of_mul_eq_one (factor_mul h)
  have a : turn c θ p = q ↔ (1 - exp (θ * I)) * c = q - exp (θ * I) * p := by
    unfold turn
    constructor <;> intro h <;> linear_combination h
  have b : (1 - exp (θ * I)) * c = q - exp (θ * I) * p ↔
      c = (p + q) / 2 + I * (q - p) / 2 * (Real.cot (θ / 2) : ℝ) := by
    rw [← factor_right h, ← mul_right_inj' hf, ← mul_assoc, factor_mul h, one_mul]
  rw [a, b]
  constructor
  · intro e; exact ⟨_, Prod.ext e.symm rfl⟩
  · rintro ⟨t, e⟩
    have e2 : t = Real.cot (θ / 2) := congrArg Prod.snd e
    have e1 := congrArg Prod.fst e
    rw [e2] at e1
    exact e1.symm

/-- As `θ` runs through the angles, `t = cot (θ/2)` takes each real value once. -/
lemma cot_bij : Set.BijOn (fun θ : ℝ => Real.cot (θ / 2)) Angles Set.univ := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro a ha b hb e
    have e : Real.cot (a / 2) = Real.cot (b / 2) := e
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      div_eq_div_iff (sin_pos ha).ne' (sin_pos hb).ne'] at e
    have s : Real.sin (a / 2 - b / 2) = 0 := by rw [Real.sin_sub]; linarith
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ha.1, hb.2])
      (by linarith [ha.2, hb.1])).mp s
    linarith
  · intro t _
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    refine ⟨2 * (Real.pi / 2 - Real.arctan t), ⟨by linarith, by linarith⟩, ?_⟩
    simp only
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- The turns correspond to the points of `ℂ × ℝ`. -/
lemma pt_bij : Set.BijOn (fun x : ℂ × ℝ => pt x.1 x.2) (Set.univ ×ˢ Angles) Set.univ := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro x hx y hy e
    have e : pt x.1 x.2 = pt y.1 y.2 := e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (cot_bij.2.1 hx.2 hy.2 e2)
  · intro z _
    obtain ⟨θ, h, e⟩ := cot_bij.2.2 (Set.mem_univ z.2)
    exact ⟨(z.1, θ), ⟨trivial, h⟩, Prod.ext rfl e⟩

lemma exp_ne_one {θ : ℝ} (h : θ ∈ Angles) : exp (θ * I) ≠ 1 := by
  intro e
  have := factor_mul h
  rw [e, sub_self, mul_zero] at this
  exact zero_ne_one this

/-- The only point that a turn fixes is its centre. -/
lemma fixed {c z : ℂ} {θ : ℝ} (h : θ ∈ Angles) (e : turn c θ z = z) : z = c := by
  have : (exp (θ * I) - 1) * (z - c) = 0 := by unfold turn at e; linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (exp_ne_one h)))

/-- A turn is not the identity. -/
lemma turn_ne_id {c : ℂ} {θ : ℝ} (h : θ ∈ Angles) : turn c θ ≠ id := by
  intro e
  have := fixed h (congrFun e (c + 1))
  simp at this

/-- Different centres or angles give different maps. -/
lemma turn_inj : Set.InjOn (fun x : ℂ × ℝ => turn x.1 x.2) (Set.univ ×ˢ Angles) := by
  rintro ⟨c, a⟩ ⟨-, ha⟩ ⟨d, b⟩ ⟨-, hb⟩ e
  have e : turn c a = turn d b := e
  have hc : c = d := by
    refine fixed hb ?_
    rw [← e]; simp [turn]
  subst hc
  have h1 := (turn_iff ha c (c + 1) _).mp rfl
  have h2 := (turn_iff hb c (c + 1) (turn c a (c + 1))).mp (by rw [e])
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  -- the two points lie on one line and have the same first coordinate
  have hq : turn c a (c + 1) - (c + 1) ≠ 0 := fun h => by
    have := fixed ha (sub_eq_zero.mp h)
    simp at this
  have k : I * (turn c a (c + 1) - (c + 1)) / 2 * ((s : ℂ) - t) = 0 := by
    have f1 := congrArg Prod.fst hs
    have f2 := congrArg Prod.fst ht
    simp only [linePt, pt] at f1 f2
    linear_combination f1 - f2
  have st : s = t := by
    have := (mul_eq_zero.mp k).resolve_left
      (div_ne_zero (mul_ne_zero I_ne_zero hq) two_ne_zero)
    exact_mod_cast sub_eq_zero.mp this
  have : Real.cot (a / 2) = Real.cot (b / 2) :=
    (congrArg Prod.snd hs).symm.trans (st.trans (congrArg Prod.snd ht))
  exact Prod.ext rfl (cot_bij.2.1 ha hb this)

/-! ### Step 2 -/

/-- One line is a translate of the other exactly if the directions agree. -/
lemma parallel_iff (p q r s : ℂ) : Parallel (ell p q) (ell r s) ↔ q - p = s - r := by
  constructor
  · rintro ⟨v, e⟩
    -- the points of `ℓ_{p,q}` with the heights `0` and `1`, moved by `v`
    have a : v + linePt p q 0 ∈ ell r s := e ▸ ⟨_, ⟨0, rfl⟩, rfl⟩
    have b : v + linePt p q 1 ∈ ell r s := e ▸ ⟨_, ⟨1, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := a
    obtain ⟨u, hu⟩ := b
    have t1 := congrArg Prod.fst ht
    have t2 := congrArg Prod.snd ht
    have u1 := congrArg Prod.fst hu
    have u2 := congrArg Prod.snd hu
    simp only [linePt, Prod.fst_add, Prod.snd_add, ofReal_zero, ofReal_one] at t1 t2 u1 u2
    have ut : (u : ℂ) = t + 1 := by
      have : u = t + 1 := by linarith
      exact_mod_cast this
    rw [ut] at u1
    apply mul_left_cancel₀ (div_ne_zero I_ne_zero two_ne_zero : (I / 2 : ℂ) ≠ 0)
    linear_combination t1 - u1
  · intro h
    refine ⟨((r + s) / 2 - (p + q) / 2, 0), ?_⟩
    rw [ell, ell, ← Set.range_comp]
    congr 1
    funext t
    refine Prod.ext ?_ (by simp [linePt])
    simp only [linePt, Function.comp, Prod.fst_add]
    rw [h]; ring

/-- The lines of different pairs are different. -/
lemma ell_inj {p q r s : ℂ} (h : ell p q = ell r s) : (p, q) = (r, s) := by
  have d := (parallel_iff p q r s).mp ⟨0, by simp [h]⟩
  -- the points with `t = 0`
  obtain ⟨t, ht⟩ : linePt p q 0 ∈ ell r s := h ▸ ⟨0, rfl⟩
  have t2 : t = 0 := congrArg Prod.snd ht
  have t1 := congrArg Prod.fst ht
  rw [t2] at t1
  simp only [linePt, ofReal_zero, mul_zero, add_zero] at t1
  exact Prod.ext (by linear_combination -d / 2 - t1) (by linear_combination d / 2 - t1)

/-! ### Step 3 -/

/-- A turn keeps distances. -/
lemma turn_dist (c : ℂ) (θ : ℝ) (p r : ℂ) : ‖turn c θ p - turn c θ r‖ = ‖p - r‖ := by
  have : turn c θ p - turn c θ r = exp (θ * I) * (p - r) := by unfold turn; ring
  rw [this, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- A number of absolute value `1` other than `1` is `e^{iθ}` for one of the angles. -/
lemma exists_angle {a : ℂ} (h : ‖a‖ = 1) (h1 : a ≠ 1) : ∃ θ ∈ Angles, exp (θ * I) = a := by
  have e : exp (arg a * I) = a := by
    have := norm_mul_exp_arg_mul_I a
    rwa [h, ofReal_one, one_mul] at this
  have h0 : arg a ≠ 0 := fun h => h1 (by rw [← e, h]; simp)
  rcases lt_or_gt_of_ne h0 with n | n
  · refine ⟨arg a + 2 * Real.pi, ⟨by linarith [neg_pi_lt_arg a], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, e]
  · exact ⟨arg a, ⟨n, by linarith [arg_le_pi a, Real.pi_pos]⟩, e⟩

lemma meet_or_parallel {p q r s : ℂ} (hne : (p, q) ≠ (r, s)) :
    ((ell p q ∩ ell r s).Nonempty ∨ Parallel (ell p q) (ell r s)) ↔ ‖p - r‖ = ‖q - s‖ := by
  constructor
  · rintro (⟨x, h1, h2⟩ | h)
    · -- one turn carries `p` to `q` and `r` to `s`
      obtain ⟨⟨c, θ⟩, ⟨-, h⟩, rfl⟩ := pt_bij.2.2 (Set.mem_univ x)
      rw [← (turn_iff h c p q).mpr h1, ← (turn_iff h c r s).mpr h2, turn_dist]
    · rw [show p - r = q - s by linear_combination -(parallel_iff p q r s).mp h]
  · intro h
    have h0 : p - r ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h
      exact hne (Prod.ext (sub_eq_zero.mp h0) (sub_eq_zero.mp (norm_eq_zero.mp h.symm)))
    set a := (q - s) / (p - r) with ha
    have a1 : ‖a‖ = 1 := by rw [ha, norm_div, h, div_self (by rw [← h]; exact norm_ne_zero_iff.mpr h0)]
    -- the map `z ↦ q + a (z - p)` carries `r` to `s`
    have ar : q + a * (r - p) = s := by
      have : a * (p - r) = q - s := div_mul_cancel₀ _ h0
      linear_combination -this
    by_cases one : a = 1
    · right
      rw [parallel_iff]
      rw [one] at ar
      linear_combination ar
    · left
      obtain ⟨θ, hθ, e⟩ := exists_angle a1 one
      have d : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm one)
      set c := (q - a * p) / (1 - a)
      have hc : c = q + a * (c - p) := by
        have : c * (1 - a) = q - a * p := div_mul_cancel₀ _ d
        linear_combination this
      have same : ∀ z, turn c θ z = q + a * (z - p) := fun z => by
        unfold turn; rw [e]; linear_combination hc
      exact ⟨pt c θ, (turn_iff hθ c p q).mp (by rw [same]; ring),
        (turn_iff hθ c r s).mp (by rw [same, ar])⟩

/-- geo.incidence.turns-are-lines.proof. The turns `z ↦ c + e^{iθ} (z - c)` with `0 < θ < 2π` are
maps other than the identity, different for different `(c, θ)`, and `(c, cot (θ/2))` takes each value
in `ℂ × ℝ` exactly once. (a) The points of the turns that carry `p` to `q` are exactly those of
`ℓ_{p,q}`. (b) For `(p, q) ≠ (r, s)` the lines are different, and they have a common point or are
parallel exactly if `|p - r| = |q - s|`. -/
theorem turns_are_lines :
    ((∀ c, ∀ θ ∈ Angles, turn c θ ≠ id) ∧
      Set.InjOn (fun x : ℂ × ℝ => turn x.1 x.2) (Set.univ ×ˢ Angles) ∧
      Set.BijOn (fun x : ℂ × ℝ => (x.1, Real.cot (x.2 / 2))) (Set.univ ×ˢ Angles) Set.univ) ∧
    (∀ p q : ℂ, Set.BijOn (fun x : ℂ × ℝ => (x.1, Real.cot (x.2 / 2)))
      {x | x.2 ∈ Angles ∧ turn x.1 x.2 p = q}
      (Set.range fun t : ℝ => ((p + q) / 2 + I * (q - p) / 2 * t, t))) ∧
    ∀ p q r s : ℂ, (p, q) ≠ (r, s) → ell p q ≠ ell r s ∧
      (((ell p q ∩ ell r s).Nonempty ∨ Parallel (ell p q) (ell r s)) ↔ ‖p - r‖ = ‖q - s‖) := by
  refine ⟨⟨fun c θ h => turn_ne_id h, turn_inj, pt_bij⟩, fun p q => ⟨?_, ?_, ?_⟩,
    fun p q r s h => ⟨fun e => h (ell_inj e), meet_or_parallel h⟩⟩
  · rintro ⟨c, θ⟩ ⟨h, e⟩
    exact (turn_iff h c p q).mp e
  · exact pt_bij.2.1.mono
      (show {x : ℂ × ℝ | x.2 ∈ Angles ∧ turn x.1 x.2 p = q} ⊆ Set.univ ×ˢ Angles from
        fun x hx => ⟨trivial, hx.1⟩)
  · intro x hx
    obtain ⟨⟨c, θ⟩, ⟨-, h⟩, rfl⟩ := pt_bij.2.2 (Set.mem_univ x)
    exact ⟨(c, θ), ⟨h, (turn_iff h c p q).mpr hx⟩, rfl⟩

end Arche.Lessons.Next.N10Incidence.TurnsLines
