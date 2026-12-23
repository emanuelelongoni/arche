import Arche.Lessons.CircleInversion.Coaxal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! geo.inversion.steiner.proof: Steiner's porism by making the two circles concentric. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Steiner

open Complex OnePoint Shared Touching Coaxal
open scoped ComplexConjugate

/-- A circle given by its centre and its radius. -/
abbrev Circ := ℂ × ℝ
/-- Its set of points. -/
abbrev Circ.set (b : Circ) : Set Plane := circle b.1 b.2
/-- Its open disc. -/
abbrev Circ.disc (b : Circ) : Set ℂ := Metric.ball b.1 b.2

/-- The closed disc of `L` lies in the open disc of `K`. -/
def Nested (K L : Circ) : Prop := 0 < K.2 ∧ 0 < L.2 ∧ Metric.closedBall L.1 L.2 ⊆ K.disc

def Bead (K L b : Circ) : Prop :=
  0 < b.2 ∧ Touch b.set K.set ∧ Touch b.set L.set ∧ b.disc ⊆ K.disc ∧ Disjoint b.disc L.disc

def Neighbours (K L b b' : Circ) : Prop :=
  Bead K L b ∧ Bead K L b' ∧ Touch b.set b'.set ∧ Disjoint b.disc b'.disc

def Chain (K L : Circ) (B : ℕ → Circ) : Prop :=
  (∀ j, Neighbours K L (B j) (B (j + 1))) ∧ ∀ j ≥ 1, B (j + 1) ≠ B (j - 1)

/-! ### Step 1: the same centre -/

lemma bead_iff_dist {K L : Circ} (hK : 0 < K.2) (hL : 0 < L.2) (b : Circ) :
    Bead K L b ↔ 0 < b.2 ∧ b.2 < K.2 ∧ ‖b.1 - K.1‖ = K.2 - b.2 ∧ ‖b.1 - L.1‖ = b.2 + L.2 := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    obtain ⟨a, c⟩ := (inside_iff b.1 K.1 h0 hK).mp ⟨h1, h3⟩
    exact ⟨h0, a, c, (outside_iff b.1 L.1 h0 hL).mp ⟨h2, h4⟩⟩
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨a, c⟩ := (inside_iff b.1 K.1 h0 hK).mpr ⟨h1, h2⟩
    obtain ⟨d, e⟩ := (outside_iff b.1 L.1 h0 hL).mpr h3
    exact ⟨h0, a, d, c, e⟩

section Concentric
variable {a : ℂ} {R r : ℝ}

/-- The bead with the angle `θ`. -/
def bd (a : ℂ) (R r θ : ℝ) : Circ := (a + ((R + r) / 2 : ℝ) * exp (θ * I), (R - r) / 2)

lemma bead_concentric (hr : 0 < r) (hR : r < R) (b : Circ) :
    Bead (a, R) (a, r) b ↔ ∃ θ, b = bd a R r θ := by
  rw [bead_iff_dist (hr.trans hR) hr]
  constructor
  · rintro ⟨-, -, h2, h3⟩
    have hs : b.2 = (R - r) / 2 := by dsimp only at h2 h3; linarith
    have hn : ‖b.1 - a‖ = (R + r) / 2 := by dsimp only at h2 h3; linarith
    refine ⟨arg (b.1 - a), Prod.ext ?_ hs⟩
    have := norm_mul_exp_arg_mul_I (b.1 - a)
    rw [hn] at this
    simp only [bd]
    rw [this]; ring
  · rintro ⟨θ, rfl⟩
    have : ‖(bd a R r θ).1 - a‖ = (R + r) / 2 := by
      simp only [bd, add_sub_cancel_left]
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    dsimp only
    rw [this]
    simp only [bd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The distance of the centres of two beads. -/
lemma dist_beads (hr : 0 < r) (hR : r < R) (θ φ : ℝ) :
    ‖(bd a R r θ).1 - (bd a R r φ).1‖ = (R + r) * |Real.sin ((φ - θ) / 2)| := by
  have e : (bd a R r θ).1 - (bd a R r φ).1 =
      -(((R + r) / 2 : ℝ) * (exp (θ * I) * (exp (I * (φ - θ : ℝ)) - 1))) := by
    have : exp (φ * I) = exp (θ * I) * exp (I * (φ - θ : ℝ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    simp only [bd]; rw [this]; ring
  rw [e, norm_neg, norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul,
    norm_exp_I_mul_ofReal_sub_one, norm_real, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs,
    abs_mul, abs_two]
  ring

/-- The angle `α` with `sin α = (R - r) / (R + r)`. -/
def alpha (R r : ℝ) : ℝ := Real.arcsin ((R - r) / (R + r))

lemma alpha_spec (hr : 0 < r) (hR : r < R) :
    0 < alpha R r ∧ alpha R r < Real.pi / 2 ∧ Real.sin (alpha R r) = (R - r) / (R + r) := by
  have p : 0 < (R - r) / (R + r) := div_pos (by linarith) (by linarith)
  have q : (R - r) / (R + r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨Real.arcsin_pos.mpr p, Real.arcsin_lt_pi_div_two.mpr q,
    Real.sin_arcsin (by linarith) q.le⟩

lemma bd_eq_iff (hr : 0 < r) (hR : r < R) (θ φ : ℝ) :
    bd a R r θ = bd a R r φ ↔ ∃ k : ℤ, θ = φ + k * (2 * Real.pi) := by
  have h0 : (((R + r) / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  rw [bd, bd, Prod.mk.injEq, and_iff_left rfl, add_right_inj, mul_right_inj' h0,
    exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have := congrArg im h
    simpa using this
  · intro h; rw [h]; push_cast; ring

/-- Two beads are neighbours if and only if the angles differ by `2 α` or `- 2 α`. -/
lemma neighbours_concentric (hr : 0 < r) (hR : r < R) (θ : ℝ) (b' : Circ) :
    Neighbours (a, R) (a, r) (bd a R r θ) b' ↔
      b' = bd a R r (θ + 2 * alpha R r) ∨ b' = bd a R r (θ - 2 * alpha R r) := by
  obtain ⟨a0, a1, a2⟩ := alpha_spec hr hR
  have hs : 0 < (R - r) / 2 := by linarith
  have crit (φ : ℝ) : Touch (bd a R r θ).set (bd a R r φ).set ∧
      Disjoint (bd a R r θ).disc (bd a R r φ).disc ↔
      ∃ k : ℤ, φ = θ + 2 * alpha R r + k * (2 * Real.pi) ∨
        φ = θ - 2 * alpha R r + k * (2 * Real.pi) := by
    refine (outside_iff (bd a R r θ).1 (bd a R r φ).1 hs hs).trans ?_
    rw [dist_beads hr hR]
    have s1 : (R + r) * |Real.sin ((φ - θ) / 2)| = (R - r) / 2 + (R - r) / 2 ↔
        |Real.sin ((φ - θ) / 2)| = Real.sin (alpha R r) := by
      rw [a2, eq_div_iff (by linarith)]; constructor <;> intro h <;> linarith
    have s0 : 0 ≤ Real.sin (alpha R r) := by rw [a2]; exact div_nonneg (by linarith) (by linarith)
    have s2 : |Real.sin ((φ - θ) / 2)| = Real.sin (alpha R r) ↔
        Real.cos (φ - θ) = Real.cos (2 * alpha R r) := by
      rw [← pow_left_inj₀ (abs_nonneg _) s0 two_ne_zero, sq_abs,
        show φ - θ = 2 * ((φ - θ) / 2) by ring, Real.cos_two_mul', Real.cos_two_mul',
        Real.cos_sq', Real.cos_sq', show 2 * ((φ - θ) / 2) / 2 = (φ - θ) / 2 by ring]
      constructor <;> intro h <;> linarith
    rw [s1, s2, Real.cos_eq_cos_iff]
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨-k, Or.inl (by push_cast; linarith)⟩
      · exact ⟨k, Or.inr (by linarith)⟩
    · rintro ⟨k, h | h⟩
      · exact ⟨-k, Or.inl (by push_cast; linarith)⟩
      · exact ⟨k, Or.inr (by linarith)⟩
  constructor
  · rintro ⟨-, h2, h3⟩
    obtain ⟨φ, rfl⟩ := (bead_concentric hr hR b').mp h2
    obtain ⟨k, h | h⟩ := (crit φ).mp h3
    · exact Or.inl ((bd_eq_iff hr hR _ _).mpr ⟨k, h⟩)
    · exact Or.inr ((bd_eq_iff hr hR _ _).mpr ⟨k, h⟩)
  · rintro (rfl | rfl)
    · exact ⟨(bead_concentric hr hR _).mpr ⟨_, rfl⟩, (bead_concentric hr hR _).mpr ⟨_, rfl⟩,
        (crit _).mpr ⟨0, Or.inl (by simp)⟩⟩
    · exact ⟨(bead_concentric hr hR _).mpr ⟨_, rfl⟩, (bead_concentric hr hR _).mpr ⟨_, rfl⟩,
        (crit _).mpr ⟨0, Or.inr (by simp)⟩⟩

lemma two_concentric (hr : 0 < r) (hR : r < R) {b : Circ} (hb : Bead (a, R) (a, r) b) :
    {b' | Neighbours (a, R) (a, r) b b'}.encard = 2 := by
  obtain ⟨a0, a1, -⟩ := alpha_spec hr hR
  obtain ⟨θ, rfl⟩ := (bead_concentric hr hR b).mp hb
  have : {b' | Neighbours (a, R) (a, r) (bd a R r θ) b'} =
      {bd a R r (θ + 2 * alpha R r), bd a R r (θ - 2 * alpha R r)} := by
    ext b'; exact neighbours_concentric hr hR θ b'
  rw [this, Set.encard_pair]
  -- the two are different, because `0 < 4 α < 2 π`
  rw [Ne, bd_eq_iff hr hR]
  rintro ⟨k, hk⟩
  have h4 : 4 * alpha R r = k * (2 * Real.pi) := by linarith
  have k0 : 0 < k := by
    have : (0 : ℝ) < k := by
      by_contra h; push Not at h
      nlinarith [Real.pi_pos]
    exact_mod_cast this
  have k1 : k < 1 := by
    have : (k : ℝ) < 1 := by
      by_contra h; push Not at h
      nlinarith [Real.pi_pos]
    exact_mod_cast this
  omega

/-- In a chain the angle grows by `2 α` in each step, or it falls by `2 α` in each step. -/
lemma chain_angles (hr : 0 < r) (hR : r < R) {B : ℕ → Circ} (hB : Chain (a, R) (a, r) B) :
    ∃ θ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ j : ℕ, B j = bd a R r (θ + j * (e * (2 * alpha R r))) := by
  obtain ⟨θ, h0⟩ := (bead_concentric hr hR (B 0)).mp (hB.1 0).1
  obtain ⟨e, he, h1⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ B 1 = bd a R r (θ + e * (2 * alpha R r)) := by
    have := hB.1 0
    rw [h0, neighbours_concentric hr hR] at this
    rcases this with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← sub_eq_add_neg]; exact h⟩
  refine ⟨θ, e, he, ?_⟩
  suffices H : ∀ j : ℕ, B j = bd a R r (θ + j * (e * (2 * alpha R r))) ∧
      B (j + 1) = bd a R r (θ + (j + 1 : ℕ) * (e * (2 * alpha R r))) from fun j => (H j).1
  intro j
  induction j with
  | zero => exact ⟨by simpa using h0, by simpa using h1⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have nb := hB.1 (j + 1)
    have ne : B (j + 1 + 1) ≠ B j := hB.2 (j + 1) (by omega)
    rw [ih.2, neighbours_concentric hr hR] at nb
    rw [ih.1] at ne
    rcases he with rfl | rfl <;> rcases nb with h | h
    · rw [h]; congr 1; push_cast; ring
    · exact absurd (by rw [h]; congr 1; push_cast; ring) ne
    · exact absurd (by rw [h]; congr 1; push_cast; ring) ne
    · rw [h]; congr 1; push_cast; ring

/-- A chain closes after `n` steps if and only if `n α` is a multiple of `π`; then it is periodic. -/
lemma closes (hr : 0 < r) (hR : r < R) {B : ℕ → Circ} (hB : Chain (a, R) (a, r) B) (n : ℕ) :
    (B n = B 0 ↔ ∃ q : ℤ, n * alpha R r = Real.pi * q) ∧
      ((∃ q : ℤ, n * alpha R r = Real.pi * q) → ∀ j, B (n + j) = B j) := by
  obtain ⟨θ, e, he, H⟩ := chain_angles hr hR hB
  have back : (∃ q : ℤ, n * alpha R r = Real.pi * q) → ∀ j, B (n + j) = B j := by
    rintro ⟨q, hq⟩ j
    rw [H, H, bd_eq_iff hr hR]
    rcases he with rfl | rfl
    · exact ⟨q, by push_cast; linear_combination 2 * hq⟩
    · exact ⟨-q, by push_cast; linear_combination -2 * hq⟩
  refine ⟨⟨fun h => ?_, fun h => back h 0⟩, back⟩
  rw [H, H, bd_eq_iff hr hR] at h
  obtain ⟨k, hk⟩ := h
  rcases he with rfl | rfl
  · exact ⟨k, by push_cast at hk; linarith⟩
  · exact ⟨-k, by push_cast at hk ⊢; linarith⟩

/-- Part (c). -/
lemma sine (hr : 0 < r) (hR : r < R) {n : ℕ} (hn : 1 ≤ n) :
    (∃ q : ℤ, n * alpha R r = Real.pi * q) ↔
      ∃ q : ℤ, 0 < q ∧ (q : ℝ) < n / 2 ∧ Real.sin (Real.pi * q / n) = (R - r) / (R + r) := by
  obtain ⟨a0, a1, a2⟩ := alpha_spec hr hR
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have pi := Real.pi_pos
  constructor
  · rintro ⟨q, hq⟩
    have e : Real.pi * q / n = alpha R r := by rw [← hq]; field_simp
    refine ⟨q, ?_, ?_, by rw [e, a2]⟩
    · have : (0 : ℝ) < q := by
        by_contra h; push Not at h
        nlinarith [mul_pos n0 a0]
      exact_mod_cast this
    · have : Real.pi * q < Real.pi * (n / 2) := by rw [← hq]; nlinarith
      exact lt_of_mul_lt_mul_left this pi.le
  · rintro ⟨q, q0, q1, hs⟩
    have q0' : (0 : ℝ) < q := by exact_mod_cast q0
    have b0 : 0 < Real.pi * q / n := by positivity
    have b1 : Real.pi * q / n < Real.pi / 2 := by
      rw [div_lt_iff₀ n0]; nlinarith
    have e : Real.pi * q / n = alpha R r :=
      Real.injOn_sin ⟨by linarith, b1.le⟩ ⟨by linarith, a1.le⟩ (hs.trans a2.symm)
    exact ⟨q, by rw [← e]; field_simp⟩

end Concentric

/-! ### Step 2: an inversion with its centre outside -/

/-- The vector of a circle, and the circle of a vector with positive curvature. -/
def cv (b : Circ) : E := vec b.1 b.2
def uv (v : E) : Circ := ((1 / v.1 : ℝ) • v.2.1, 1 / v.1)

lemma cv_uv {v : E} (h : Oriented v) (hk : 0 < v.1) : cv (uv v) = v := vec_of_pos h hk.ne'

lemma uv_cv {b : Circ} (h : 0 < b.2) : uv (cv b) = b := by
  refine Prod.ext ?_ ?_
  · simp only [uv, cv, vec, smul_smul]; rw [one_div_one_div, mul_one_div_cancel h.ne', one_smul]
  · simp [uv, cv, vec]

/-- An oriented circle as a combination of its centre and `∞`. -/
lemma decompose {u : E} (h : Oriented u) (hk : u.1 ≠ 0) :
    u = u.1 • p (((1 / u.1 : ℝ) • u.2.1 : ℂ) : Plane) + (-(1 / u.1)) • p ∞ := by
  rw [oriented_iff] at h
  coords <;> field_simp <;> linarith

/-- Two finite limiting points are separated by each of the two circles. -/
lemma separated {v₁ v₂ : E} (h1 : Oriented v₁) (h2 : Oriented v₂) {c c' : ℂ} (hc : c ≠ c')
    (l : (c : Plane) ∈ limiting v₁ v₂) (l' : (c' : Plane) ∈ limiting v₁ v₂) :
    ((sigma (unitAt c) v₁).1 ≠ 0 ∧ (sigma (unitAt c) v₂).1 ≠ 0 ∧
      (uv (sigma (unitAt c) v₁)).1 = (uv (sigma (unitAt c) v₂)).1) ∧
    form v₁ (p c) * form v₁ (p c') < 0 ∧ form v₂ (p c) * form v₂ (p c') < 0 := by
  have hn := unitAt_oriented c
  set u₁ := sigma (unitAt c) v₁ with hu1
  set u₂ := sigma (unitAt c) v₂ with hu2
  have o1 : Oriented u₁ := sigma_oriented hn h1
  have o2 : Oriented u₂ := sigma_oriented hn h2
  have Jc : invVec (unitAt c) c = ∞ := by rw [invVec_unitAt, inv_centre]
  have hinj := (invVec_invol hn).injective
  -- the plane is moved to the plane of the images
  have plane {z : Plane} (hz : p z ∈ P v₁ v₂) : p (invVec (unitAt c) z) ∈ P u₁ u₂ := by
    obtain ⟨t, ht, e⟩ := point hn z
    obtain ⟨x, y, e'⟩ := hz
    have : p (invVec (unitAt c) z) = t⁻¹ • sigma (unitAt c) (p z) := by
      rw [e, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [this, e', sigma_add, sigma_smul, sigma_smul]
    exact smul_mem_P _ ⟨_, _, rfl⟩
  have m1 : (c : Plane) ∉ K v₁ := l.2.2 _ ⟨v₁, ⟨1, 0, by simp⟩, h1, rfl⟩
  have m2 : (c : Plane) ∉ K v₂ := l.2.2 _ ⟨v₂, ⟨0, 1, by simp⟩, h2, rfl⟩
  obtain ⟨k1, k2, ce⟩ := concentric_infty (v₁ := u₁) (v₂ := u₂)
    (by rw [hu1, ← image_K hn, ← Jc, hinj.mem_set_image]; exact m1)
    (by rw [hu2, ← image_K hn, ← Jc, hinj.mem_set_image]; exact m2) (Jc ▸ plane l.2.1)
  refine ⟨⟨k1, k2, ce⟩, ?_⟩
  set a : ℂ := (1 / u₁.1 : ℝ) • u₁.2.1 with ha
  have d1 : u₁ = u₁.1 • p a + (-(1 / u₁.1)) • p ∞ := decompose o1 k1
  have d2 : u₂ = u₂.1 • p a + (-(1 / u₂.1)) • p ∞ := by
    have := decompose o2 k2; rwa [← ce] at this
  have pai : form (p a) (p ∞) = -1 / 2 := by rw [form_p_infty]; simp
  -- the second limiting point goes to the common centre
  have Jc' : invVec (unitAt c) c' = a := by
    have hne : invVec (unitAt c) c' ≠ ∞ := by
      rw [← Jc]; exact fun h => hc (OnePoint.coe_eq_coe.mp (hinj h)).symm
    obtain ⟨x, y, e⟩ := plane l'.2.1
    set q := invVec (unitAt c) c' with hq
    obtain ⟨s, t, e⟩ : ∃ s t : ℝ, p q = s • p a + t • p ∞ := by
      refine ⟨x * u₁.1 + y * u₂.1, x * -(1 / u₁.1) + y * -(1 / u₂.1), ?_⟩
      calc p q = x • u₁ + y • u₂ := e
        _ = x • (u₁.1 • p a + (-(1 / u₁.1)) • p ∞) + y • (u₂.1 • p a + (-(1 / u₂.1)) • p ∞) := by
          rw [← d1, ← d2]
        _ = _ := by module
    have h0 := form_p_self q
    have hs : s ≠ 0 := by
      rintro rfl
      refine hne (form_p_eq_zero.mp ?_)
      rw [e, zero_smul, zero_add, form_smul_left, form_p_self, mul_zero]
    have ht : t = 0 := by
      rw [e] at h0
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, form_p_self,
        form_comm (p ∞) (p a), pai] at h0
      have : s * t = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hs
    refine form_p_eq_zero.mp ?_
    rw [e, ht, zero_smul, add_zero, form_smul_left, form_p_self, mul_zero]
  have sep {v u : E} (hu : u = sigma (unitAt c) v) (k : u.1 ≠ 0)
      (d : u = u.1 • p a + (-(1 / u.1)) • p ∞) : form v (p c) * form v (p c') < 0 := by
    obtain ⟨t, ht, e⟩ := same_sign hn v c
    obtain ⟨t', ht', e'⟩ := same_sign hn v c'
    rw [e, e', Jc, Jc', ← hu]
    have f1 : form u (p ∞) = -u.1 / 2 := form_p_infty u
    have f2 : form u (p a) = 1 / (2 * u.1) := by
      nth_rw 1 [d]
      rw [form_add_left, form_smul_left, form_smul_left, form_p_self, form_comm (p ∞), pai]
      field_simp; ring
    rw [f1, f2]
    have : t * (-u.1 / 2) * (t' * (1 / (2 * u.1))) = -(t * t' / 4) := by field_simp; ring
    rw [this]
    have := mul_pos ht ht'
    linarith
  exact ⟨sep hu1 k1 d1, sep hu2 k2 d2⟩

lemma nested_disc {K L : Circ} (h : Nested K L) {z : Plane} (hz : 0 ≤ form (cv L) (p z)) :
    0 < form (cv K) (p z) := by
  induction z using OnePoint.rec with
  | infty =>
    rw [form_p_infty] at hz
    have : 0 < 1 / L.2 := one_div_pos.mpr h.2.1
    simp only [cv, vec] at hz
    linarith
  | coe x =>
    have hx : ‖x - L.1‖ ≤ L.2 := by
      rw [cv, form_vec_p _ _ h.2.1.ne'] at hz
      have : 0 ≤ L.2 ^ 2 - ‖x - L.1‖ ^ 2 := by
        by_contra hlt
        push Not at hlt
        have h2 : 0 < 2 * L.2 := by linarith [h.2.1]
        exact absurd hz (not_le.mpr (div_neg_of_neg_of_pos hlt h2))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) h.2.1.le two_ne_zero).mp (by linarith)
    exact (mem_D_vec_coe K.1 x h.1).mpr (mem_ball_iff_norm.mp (h.2.2 (mem_closedBall_iff_norm.mpr hx)))

lemma form_cv_neg {b : Circ} (hb : 0 < b.2) (c : ℂ) : form (cv b) (p c) < 0 ↔ b.2 < ‖c - b.1‖ := by
  rw [cv, form_vec_p _ _ hb.ne', div_lt_iff₀ (by positivity), zero_mul, sub_neg,
    pow_lt_pow_iff_left₀ hb.le (norm_nonneg _) two_ne_zero]

/-- Step 2. -/
lemma exists_centre {K L : Circ} (h : Nested K L) (hne : K.1 ≠ L.1) :
    ∃ c : ℂ, K.2 < ‖c - K.1‖ ∧
      (uv (sigma (unitAt c) (cv K))).1 = (uv (sigma (unitAt c) (cv L))).1 := by
  have o1 : Oriented (cv K) := vec_oriented _ h.1.ne'
  have o2 : Oriented (cv L) := vec_oriented _ h.2.1.ne'
  have hK : Shared.K (cv K) ≠ Shared.K (cv L) := by
    rw [cv, cv, K_vec _ h.1, K_vec _ h.2.1]
    exact fun e => hne (circle_inj h.1 h.2.1 e).1
  have g : 1 < |form (cv K) (cv L)| := by
    by_contra hg
    push Not at hg
    have empty : (Shared.K (cv K) ∩ Shared.K (cv L)).encard = 0 := by
      rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      rintro z ⟨h1, h2⟩
      exact (nested_disc h (z := z) (le_of_eq h2.symm)).ne' h1
    rcases hg.lt_or_eq with h' | h'
    · rw [(count o1 o2 hK).1 h'] at empty; norm_num at empty
    · rw [(count o1 o2 hK).2.1 h'] at empty; norm_num at empty
  obtain ⟨z, z', hzz, hl⟩ := Set.encard_eq_two.mp (limiting_two o1 o2 hK g)
  have l : z ∈ limiting (cv K) (cv L) := by rw [hl]; simp
  have l' : z' ∈ limiting (cv K) (cv L) := by rw [hl]; simp
  -- `∞` is not a limiting point, because the centres are different
  have finite {z : Plane} (l : z ∈ limiting (cv K) (cv L)) : ∃ c : ℂ, z = c := by
    induction z using OnePoint.rec with
    | infty =>
      refine absurd ?_ hne
      obtain ⟨-, -, e⟩ := concentric_infty (l.2.2 _ ⟨_, ⟨1, 0, by simp⟩, o1, rfl⟩)
        (l.2.2 _ ⟨_, ⟨0, 1, by simp⟩, o2, rfl⟩) l.2.1
      have a := congrArg Prod.fst (uv_cv h.1)
      have b := congrArg Prod.fst (uv_cv h.2.1)
      exact a.symm.trans (e.trans b)
    | coe c => exact ⟨c, rfl⟩
  obtain ⟨c, rfl⟩ := finite l
  obtain ⟨c', rfl⟩ := finite l'
  have hcc : c ≠ c' := fun e => hzz (by rw [e])
  obtain ⟨e1, s1, s2⟩ := separated o1 o2 hcc l l'
  obtain ⟨e2, -, -⟩ := separated o1 o2 hcc.symm l' l
  -- one of them lies in the disc of `L`, hence in the disc of `K`; the other is outside
  rcases lt_or_ge (form (cv L) (p c)) 0 with hc | hc
  · have : 0 < form (cv L) (p c') := by by_contra hn; push Not at hn; nlinarith
    have := nested_disc h this.le
    exact ⟨c, (form_cv_neg h.1 c).mp (by by_contra hn; push Not at hn; nlinarith), e1.2.2⟩
  · have := nested_disc h hc
    exact ⟨c', (form_cv_neg h.1 c').mp (by by_contra hn; push Not at hn; nlinarith), e2.2.2⟩

/-! ### Step 3: the general case -/

lemma form_cv {b b' : Circ} (h : 0 < b.2) (h' : 0 < b'.2) :
    (form (cv b) (cv b') = -1 ↔ ‖b.1 - b'.1‖ = b.2 + b'.2) ∧
      (form (cv b) (cv b') = 1 ↔ ‖b.1 - b'.1‖ ^ 2 = (b'.2 - b.2) ^ 2) := by
  rw [cv, cv, form_vec _ _ h.ne' h'.ne', div_eq_iff (by positivity), div_eq_iff (by positivity),
    ← pow_left_inj₀ (norm_nonneg _) (by positivity : 0 ≤ b.2 + b'.2) two_ne_zero]
  constructor <;> constructor <;> intro h <;> linarith

lemma bead_iff_form {K L : Circ} (h : Nested K L) (b : Circ) :
    Bead K L b ↔ 0 < b.2 ∧ form (cv b) (cv K) = 1 ∧ form (cv b) (cv L) = -1 := by
  rw [bead_iff_dist h.1 h.2.1]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, (form_cv h0 h.1).2.mpr (by rw [h2]), (form_cv h0 h.2.1).1.mpr h3⟩
  · rintro ⟨h0, h2, h3⟩
    rw [(form_cv h0 h.1).2] at h2
    rw [(form_cv h0 h.2.1).1] at h3
    have hlt : b.2 < K.2 := by
      by_contra hge
      push Not at hge
      -- otherwise the disc of the bead contains the disc of `K`
      have e : ‖b.1 - K.1‖ = b.2 - K.2 := by
        refine (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp ?_
        rw [h2]; ring
      -- the point of `L` opposite to the bead lies in the disc of `K`
      have hb : 0 < ‖b.1 - L.1‖ := by rw [h3]; linarith [h.2.1]
      set y : ℂ := L.1 - ((L.2 / ‖b.1 - L.1‖ : ℝ) : ℂ) * (b.1 - L.1) with hy
      have y1 : ‖y - L.1‖ = L.2 := by
        rw [hy, sub_sub_cancel_left, norm_neg, norm_mul, norm_real,
          Real.norm_of_nonneg (div_nonneg h.2.1.le hb.le), div_mul_cancel₀ _ hb.ne']
      have y2 : ‖y - K.1‖ < K.2 :=
        mem_ball_iff_norm.mp (h.2.2 (mem_closedBall_iff_norm.mpr y1.le))
      have y3 : ‖b.1 - y‖ = b.2 + 2 * L.2 := by
        rw [show b.1 - y = ((1 + L.2 / ‖b.1 - L.1‖ : ℝ) : ℂ) * (b.1 - L.1) by
          rw [hy]; push_cast; ring, norm_mul, norm_real, Real.norm_of_nonneg
          (add_nonneg zero_le_one (div_nonneg h.2.1.le hb.le)), add_mul, one_mul,
          div_mul_cancel₀ _ hb.ne', h3]
        ring
      have := norm_sub_le_norm_sub_add_norm_sub b.1 K.1 y
      rw [norm_sub_rev K.1 y] at this
      linarith [h.2.1]
    exact ⟨h0, hlt, (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp h2, h3⟩

lemma neighbours_iff_form {K L : Circ} {b b' : Circ} (hb : Bead K L b) (hb' : Bead K L b') :
    Neighbours K L b b' ↔ form (cv b) (cv b') = -1 := by
  rw [(form_cv hb.1 hb'.1).1, ← outside_iff _ _ hb.1 hb'.1]
  exact ⟨fun h => h.2.2, fun h => ⟨hb, hb', h⟩⟩

/-- The image of a circle under the inversion in the unit circle around `c`. -/
def move (c : ℂ) (b : Circ) : Circ := uv (sigma (unitAt c) (cv b))

/-- If `c` is outside the closed disc, then the image has the vector `σ v`, so its open disc is the
image of the open disc; and `c = I(∞)` is again outside the closed disc. -/
lemma move_spec {c : ℂ} {b : Circ} (hb : 0 < b.2) (hc : b.2 < ‖c - b.1‖) :
    cv (move c b) = sigma (unitAt c) (cv b) ∧ 0 < (move c b).2 ∧
      (move c b).2 < ‖c - (move c b).1‖ ∧ move c (move c b) = b ∧
      invVec (unitAt c) '' b.set = (move c b).set ∧
      invVec (unitAt c) '' D (cv b) = D (cv (move c b)) := by
  have hn := unitAt_oriented c
  have o : Oriented (cv b) := vec_oriented _ hb.ne'
  have pos : 0 < (sigma (unitAt c) (cv b)).1 := by
    obtain ⟨t, ht, e⟩ := same_sign hn (cv b) c
    rw [invVec_unitAt, inv_centre, form_p_infty] at e
    have := (form_cv_neg hb c).mpr hc
    by_contra h; push Not at h
    nlinarith
  have e1 : cv (move c b) = sigma (unitAt c) (cv b) := cv_uv (sigma_oriented hn o) pos
  have e2 : 0 < (move c b).2 := one_div_pos.mpr pos
  refine ⟨e1, e2, ?_, ?_, ?_, ?_⟩
  · rw [← form_cv_neg e2, e1]
    obtain ⟨t, ht, e⟩ := same_sign hn (cv b) ∞
    rw [invVec_unitAt, inv_infty, form_p_infty] at e
    have : 0 < (cv b).1 := one_div_pos.mpr hb
    by_contra h; push Not at h
    nlinarith
  · rw [move, e1, sigma_sigma hn, uv_cv hb]
  · rw [Circ.set, Circ.set, ← K_vec _ hb, ← K_vec _ e2]
    change _ '' Shared.K (cv b) = Shared.K (cv _)
    rw [image_K hn, e1]
  · rw [image_D hn, e1]

lemma bead_outside {K L b : Circ} (h : Nested K L) {c : ℂ} (hc : K.2 < ‖c - K.1‖)
    (hb : Bead K L b) : b.2 < ‖c - b.1‖ := by
  obtain ⟨-, -, h2, -⟩ := (bead_iff_dist h.1 h.2.1 b).mp hb
  have := norm_sub_le_norm_sub_add_norm_sub c b.1 K.1
  linarith

/-- The two circles after the inversion: they are nested, and `c` is outside. -/
lemma nested_move {K L : Circ} (h : Nested K L) {c : ℂ} (hc : K.2 < ‖c - K.1‖)
    (he : (move c K).1 = (move c L).1) : L.2 < ‖c - L.1‖ ∧ Nested (move c K) (move c L) := by
  have hL : L.2 < ‖c - L.1‖ := by
    rw [← form_cv_neg h.2.1]
    by_contra hn; push Not at hn
    exact lt_asymm (nested_disc h hn) ((form_cv_neg h.1 c).mpr hc)
  refine ⟨hL, ?_⟩
  obtain ⟨-, k2, -, -, -, kD⟩ := move_spec h.1 hc
  obtain ⟨-, l2, -, -, lK, -⟩ := move_spec h.2.1 hL
  -- a point of the image of `L` lies in the disc of the image of `K`
  have hlt : (move c L).2 < (move c K).2 := by
    have hy : (((move c L).1 + ((move c L).2 : ℂ) : ℂ) : Plane) ∈ (move c L).set := by
      rw [mem_circle_coe, add_sub_cancel_left, norm_real, Real.norm_of_nonneg l2.le]
    rw [← lK] at hy
    obtain ⟨z, hz, e⟩ := hy
    have hz' : z ∈ D (cv K) := by
      refine nested_disc h (le_of_eq ?_)
      rw [Circ.set, ← K_vec _ h.2.1] at hz
      exact hz.symm
    have := Set.mem_image_of_mem (invVec (unitAt c)) hz'
    rw [kD, e, cv, mem_D_vec_coe _ _ k2, he, add_sub_cancel_left, norm_real,
      Real.norm_of_nonneg l2.le] at this
    exact this
  refine ⟨k2, l2, ?_⟩
  rw [Circ.disc, he]
  exact Metric.closedBall_subset_ball hlt

/-- `I` sends beads to beads. -/
lemma bead_move {K L b : Circ} (h : Nested K L) {c : ℂ} (hc : K.2 < ‖c - K.1‖)
    (hL : L.2 < ‖c - L.1‖) (h' : Nested (move c K) (move c L)) (hb : Bead K L b) :
    Bead (move c K) (move c L) (move c b) := by
  obtain ⟨eb, b2, -⟩ := move_spec hb.1 (bead_outside h hc hb)
  rw [bead_iff_form h', eb, (move_spec h.1 hc).1, (move_spec h.2.1 hL).1,
    form_sigma (unitAt_oriented c), form_sigma (unitAt_oriented c)]
  exact ⟨b2, ((bead_iff_form h b).mp hb).2⟩

/-- `I` sends neighbours to neighbours. -/
lemma neighbours_move {K L b b' : Circ} (h : Nested K L) {c : ℂ} (hc : K.2 < ‖c - K.1‖)
    (hL : L.2 < ‖c - L.1‖) (h' : Nested (move c K) (move c L)) (hb : Neighbours K L b b') :
    Neighbours (move c K) (move c L) (move c b) (move c b') := by
  rw [neighbours_iff_form (bead_move h hc hL h' hb.1) (bead_move h hc hL h' hb.2.1),
    (move_spec hb.1.1 (bead_outside h hc hb.1)).1,
    (move_spec hb.2.1.1 (bead_outside h hc hb.2.1)).1, form_sigma (unitAt_oriented c)]
  exact (neighbours_iff_form hb.1 hb.2.1).mp hb

/-- A pair `K, L` for which the porism holds. -/
def Porism (K L : Circ) : Prop :=
  (∀ b, Bead K L b → {b' | Neighbours K L b b'}.encard = 2) ∧
  ∀ n : ℕ, 1 ≤ n → (∃ B, Chain K L B ∧ B n = B 0) → ∀ B, Chain K L B → ∀ j, B (n + j) = B j

lemma porism_concentric {a : ℂ} {R r : ℝ} (hr : 0 < r) (hR : r < R) : Porism (a, R) (a, r) :=
  ⟨fun _ => two_concentric hr hR, fun n _ ⟨_, hB, hn⟩ _ hB' =>
    (closes hr hR hB' n).2 ((closes hr hR hB n).1.mp hn)⟩

lemma concentric_lt {K L : Circ} (h : Nested K L) (he : K.1 = L.1) : L.2 < K.2 := by
  have : L.1 + (L.2 : ℂ) ∈ K.disc := h.2.2 (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg h.2.1.le])
  rw [mem_ball_iff_norm, he, add_sub_cancel_left, norm_real, Real.norm_of_nonneg h.2.1.le] at this
  exact this

lemma porism {K L : Circ} (h : Nested K L) : Porism K L := by
  by_cases he : K.1 = L.1
  · have := porism_concentric (a := K.1) h.2.1 (concentric_lt h he)
    rwa [show ((K.1, L.2) : Circ) = L by rw [he]] at this
  obtain ⟨c, hc, e⟩ := exists_centre h he
  obtain ⟨hL, h'⟩ := nested_move h hc e
  have base : Porism (move c K) (move c L) := by
    have := porism_concentric (a := (move c K).1) h'.2.1 (concentric_lt h' e)
    rwa [show (((move c K).1, (move c L).2) : Circ) = move c L from Prod.ext e rfl] at this
  -- the inversion back
  obtain ⟨-, -, hc', kk, -⟩ := move_spec h.1 hc
  obtain ⟨-, -, hL', ll, -⟩ := move_spec h.2.1 hL
  have back : ∀ {b}, Bead K L b → move c (move c b) = b := fun hb =>
    (move_spec hb.1 (bead_outside h hc hb)).2.2.2.1
  have back' : ∀ {b}, Bead (move c K) (move c L) b → move c (move c b) = b := fun hb =>
    (move_spec hb.1 (bead_outside h' hc' hb)).2.2.2.1
  have nback : ∀ {b b'}, Neighbours (move c K) (move c L) b b' →
      Neighbours K L (move c b) (move c b') := fun hb => by
    have := neighbours_move h' hc' hL' (by rw [kk, ll]; exact h) hb
    rwa [kk, ll] at this
  have chain : ∀ {B}, Chain K L B → Chain (move c K) (move c L) (fun j => move c (B j)) :=
    fun {B} hB => ⟨fun j => neighbours_move h hc hL h' (hB.1 j), fun j hj e => hB.2 j hj (by
      have := congrArg (move c) e
      rwa [back (hB.1 _).1, back (hB.1 _).1] at this)⟩
  refine ⟨fun b hb => ?_, fun n hn ⟨B, hB, e⟩ B' hB' j => ?_⟩
  · have im : move c '' {b' | Neighbours K L b b'} =
        {b' | Neighbours (move c K) (move c L) (move c b) b'} := by
      ext b'
      constructor
      · rintro ⟨x, hx, rfl⟩; exact neighbours_move h hc hL h' hx
      · intro hx
        refine ⟨move c b', ?_, back' hx.2.1⟩
        have := nback hx
        rwa [back hb] at this
    have inj : Set.InjOn (move c) {b' | Neighbours K L b b'} := by
      intro x hx y hy hxy
      rw [← back hx.2.1, ← back hy.2.1, hxy]
    rw [← inj.encard_image, im]
    exact base.1 _ (bead_move h hc hL h' hb)
  · have := base.2 n hn ⟨_, chain hB, congrArg (move c) e⟩ _ (chain hB') j
    have := congrArg (move c) this
    rwa [back (hB'.1 _).1, back (hB'.1 _).1] at this

/-- Two neighbours for every bead give exactly one chain for each beginning. -/
lemma unique_chain {K L : Circ}
    (h : ∀ b, Bead K L b → {b' | Neighbours K L b b'}.encard = 2) {b₀ b₁ : Circ}
    (h01 : Neighbours K L b₀ b₁) : ∃! B, Chain K L B ∧ B 0 = b₀ ∧ B 1 = b₁ := by
  classical
  have symm {b b'} (hb : Neighbours K L b b') : Neighbours K L b' b :=
    ⟨hb.2.1, hb.1, touch_symm hb.2.2.1, hb.2.2.2.symm⟩
  -- the neighbour that is different from the previous bead
  have other {x y : Circ} (hxy : Neighbours K L x y) :
      ∃ z, (Neighbours K L y z ∧ z ≠ x) ∧ ∀ z', Neighbours K L y z' → z' ≠ x → z' = z := by
    obtain ⟨u, v, huv, e⟩ := Set.encard_eq_two.mp (h y hxy.2.1)
    have mem (z : Circ) : Neighbours K L y z ↔ z = u ∨ z = v := by
      have : z ∈ {b' | Neighbours K L y b'} ↔ z ∈ ({u, v} : Set Circ) := by rw [e]
      simpa using this
    rcases (mem x).mp (symm hxy) with rfl | rfl
    · exact ⟨v, ⟨(mem v).mpr (Or.inr rfl), huv.symm⟩,
        fun z' h1 h2 => ((mem z').mp h1).resolve_left h2⟩
    · exact ⟨u, ⟨(mem u).mpr (Or.inl rfl), huv⟩,
        fun z' h1 h2 => ((mem z').mp h1).resolve_right h2⟩
  let next : Circ × Circ → Circ × Circ := fun q =>
    (q.2, if hq : Neighbours K L q.1 q.2 then (other hq).choose else q.2)
  let S : ℕ → Circ × Circ := fun j => next^[j] (b₀, b₁)
  have S_succ (j : ℕ) : S (j + 1) = next (S j) := Function.iterate_succ_apply' _ _ _
  have nb (j : ℕ) : Neighbours K L (S j).1 (S j).2 := by
    induction j with
    | zero => exact h01
    | succ j ih =>
      rw [S_succ]
      simp only [next, ih, dite_eq_left]
      exact (other ih).choose_spec.1.1
  have step (j : ℕ) : (S (j + 1)).1 = (S j).2 := by rw [S_succ]
  refine ⟨fun j => (S j).1, ⟨⟨fun j => ?_, fun j hj => ?_⟩, rfl, rfl⟩, ?_⟩
  · dsimp only; rw [step]; exact nb j
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    dsimp only
    rw [step, S_succ, Nat.add_sub_cancel]
    simp only [next, nb i, dite_eq_left]
    exact (other (nb i)).choose_spec.1.2
  · rintro B ⟨hB, e0, e1⟩
    have H : ∀ j, B j = (S j).1 ∧ B (j + 1) = (S j).2 := by
      intro j
      induction j with
      | zero => exact ⟨e0, e1⟩
      | succ j ih =>
        refine ⟨by rw [step]; exact ih.2, ?_⟩
        rw [S_succ]
        simp only [next, nb j, dite_eq_left]
        refine (other (nb j)).choose_spec.2 _ ?_ ?_
        · rw [← ih.2]; exact hB.1 (j + 1)
        · rw [← ih.1]; exact hB.2 (j + 1) (by omega)
    ext1 j; exact (H j).1

/-- geo.inversion.steiner.proof. -/
theorem steiner {K L : Circ} (h : Nested K L) :
    ((∀ b, Bead K L b → {b' | Neighbours K L b b'}.encard = 2) ∧
      ∀ b₀ b₁, Neighbours K L b₀ b₁ → ∃! B, Chain K L B ∧ B 0 = b₀ ∧ B 1 = b₁) ∧
    (∀ n : ℕ, 1 ≤ n → (∃ B, Chain K L B ∧ B n = B 0) →
      ∀ B, Chain K L B → ∀ j, B (n + j) = B j) ∧
    (K.1 = L.1 → ∀ n : ℕ, 1 ≤ n → ∀ B, Chain K L B →
      (B n = B 0 ↔ ∃ q : ℤ, 0 < q ∧ (q : ℝ) < n / 2 ∧
        Real.sin (Real.pi * q / n) = (K.2 - L.2) / (K.2 + L.2))) := by
  obtain ⟨p1, p2⟩ := porism h
  refine ⟨⟨p1, fun _ _ => unique_chain p1⟩, p2, fun he n hn B hB => ?_⟩
  have hlt := concentric_lt h he
  have hB' : Chain (K.1, K.2) (K.1, L.2) B := by
    rwa [show ((K.1, L.2) : Circ) = L by rw [he]]
  rw [(closes h.2.1 hlt hB' n).1, sine h.2.1 hlt hn]

end Arche.Lessons.CircleInversion.Steiner
end
