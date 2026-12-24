import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace Arche.Lessons.Spacetime.Velocities

/-- Space, with the usual length. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- Events `(t, x)`. -/
abbrev Event := ℝ × Space

/-- The form `t t' - x · x'`. -/
def form (v w : Event) : ℝ := v.1 * w.1 - ⟪v.2, w.2⟫
/-- Timelike and directed to the future. -/
def Future (v : Event) : Prop := ‖v.2‖ < v.1
/-- The time on a clock that moves uniformly from `0` to `v`. -/
def τ (v : Event) : ℝ := √(form v v)

lemma form_self (v : Event) : form v v = v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  rw [form, real_inner_self_eq_norm_sq]; ring

lemma form_pos {v : Event} (h : Future v) : 0 < form v v := by
  have := norm_nonneg v.2
  unfold Future at h
  rw [form_self]; nlinarith

lemma τ_pos {v : Event} (h : Future v) : 0 < τ v := Real.sqrt_pos.mpr (form_pos h)
lemma τ_sq {v : Event} (h : Future v) : τ v ^ 2 = form v v := Real.sq_sqrt (form_pos h).le

/-- Step 1, the identity between the two squares. -/
lemma square (t t' p q : ℝ) :
    (t * t' - p * q) ^ 2 - (t ^ 2 - p ^ 2) * (t' ^ 2 - q ^ 2) = (t * q - t' * p) ^ 2 := by ring

/-- Step 1, the lower bound by the lengths in space. -/
lemma lower (v w : Event) : v.1 * w.1 - ‖v.2‖ * ‖w.2‖ ≤ form v w := by
  have := real_inner_le_norm v.2 w.2
  unfold form; linarith

lemma lower_pos {v w : Event} (hv : Future v) (hw : Future w) :
    0 < v.1 * w.1 - ‖v.2‖ * ‖w.2‖ := by
  have a := norm_nonneg v.2
  have b := norm_nonneg w.2
  unfold Future at hv hw
  nlinarith [mul_lt_mul'' hv hw a b]

lemma product_sq {v w : Event} (hv : Future v) (hw : Future w) :
    (v.1 * w.1 - ‖v.2‖ * ‖w.2‖) ^ 2 - (τ v * τ w) ^ 2 = (v.1 * ‖w.2‖ - w.1 * ‖v.2‖) ^ 2 := by
  rw [mul_pow, τ_sq hv, τ_sq hw, form_self, form_self, square]

lemma middle {v w : Event} (hv : Future v) (hw : Future w) :
    τ v * τ w ≤ v.1 * w.1 - ‖v.2‖ * ‖w.2‖ := by
  apply le_of_sq_le_sq _ (lower_pos hv hw).le
  nlinarith [product_sq hv hw, sq_nonneg (v.1 * ‖w.2‖ - w.1 * ‖v.2‖)]

lemma form_smul (v : Event) (c : ℝ) : form v (c • v) = c * form v v := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right]; ring

lemma τ_smul (v : Event) {c : ℝ} (hc : 0 < c) : τ (c • v) = c * τ v := by
  have : form (c • v) (c • v) = c ^ 2 * form v v := by
    simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right,
      real_inner_smul_left]; ring
  rw [τ, this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, τ]

/-- Step 1. The inequality of Cauchy and Schwarz, turned round, with the case of equality. -/
theorem product {v w : Event} (hv : Future v) (hw : Future w) :
    τ v * τ w ≤ form v w ∧ (form v w = τ v * τ w ↔ ∃ c : ℝ, 0 < c ∧ w = c • v) := by
  refine ⟨(middle hv hw).trans (lower v w), fun h => ?_, ?_⟩
  · have m := middle hv hw
    have l := lower v w
    have e1 : v.1 * w.1 - ‖v.2‖ * ‖w.2‖ = τ v * τ w := by linarith
    have inner : ⟪v.2, w.2⟫ = ‖v.2‖ * ‖w.2‖ := by unfold form at h; linarith
    have cross : v.1 * ‖w.2‖ = w.1 * ‖v.2‖ := by
      have := product_sq hv hw
      rw [e1, sub_self] at this
      linarith [pow_eq_zero_iff (two_ne_zero) |>.mp this.symm]
    have tv : 0 < v.1 := (norm_nonneg _).trans_lt hv
    have tw : 0 < w.1 := (norm_nonneg _).trans_lt hw
    have len : ‖w.2‖ = w.1 / v.1 * ‖v.2‖ := by field_simp; linarith
    refine ⟨w.1 / v.1, div_pos tw tv, Prod.ext ?_ ?_⟩
    · simp [tv.ne']
    · -- the same direction, or both zero
      rw [Prod.smul_snd]
      by_cases hz : ‖v.2‖ = 0
      · rw [hz, mul_zero] at len
        rw [norm_eq_zero.mp hz, norm_eq_zero.mp len, smul_zero]
      · have dir := inner_eq_norm_mul_iff_real.mp inner
        have : ‖v.2‖ • w.2 = ‖v.2‖ • (w.1 / v.1) • v.2 := by
          rw [← dir, len, smul_smul, mul_comm]
        exact smul_right_injective _ hz this
  · rintro ⟨c, hc, rfl⟩
    rw [form_smul, τ_smul v hc, ← τ_sq hv]; ring

lemma form_add (v w : Event) : form (v + w) (v + w) = form v v + 2 * form v w + form w w := by
  simp only [form, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
    real_inner_comm v.2 w.2]; ring

/-- Step 2. The sum, and the reversed triangle inequality. -/
theorem sum {v w : Event} (hv : Future v) (hw : Future w) :
    Future (v + w) ∧ τ v + τ w ≤ τ (v + w) ∧
      (τ (v + w) = τ v + τ w ↔ ∃ c : ℝ, 0 < c ∧ w = c • v) := by
  have hs : Future (v + w) := (norm_add_le v.2 w.2).trans_lt (add_lt_add hv hw)
  have sq : τ (v + w) ^ 2 = τ v ^ 2 + 2 * form v w + τ w ^ 2 := by
    rw [τ_sq hs, τ_sq hv, τ_sq hw, form_add]
  obtain ⟨le, eq⟩ := product hv hw
  have a := τ_pos hv
  have b := τ_pos hw
  have c := τ_pos hs
  refine ⟨hs, le_of_sq_le_sq (by nlinarith) c.le, ?_⟩
  rw [← eq]
  constructor
  · intro h; rw [h] at sq; linarith
  · intro h
    rw [h] at sq
    exact (sq_eq_sq₀ c.le (add_pos a b).le).mp (by rw [sq]; ring)

/-- Step 3. The moving clock: `p` and `q` are two events on the path with the velocity `w`, and
their time coordinates differ by `t`. -/
theorem dilation (w : Space) (hw : ‖w‖ < 1) (p q : Event) (t : ℝ) (ht : 0 < t)
    (time : q.1 - p.1 = t) (path : q.2 = p.2 + (q.1 - p.1) • w) :
    Future (q - p) ∧ τ (q - p) = √(1 - ‖w‖ ^ 2) * t ∧ (w ≠ 0 → √(1 - ‖w‖ ^ 2) * t < t) := by
  have e : q - p = (t, t • w) := Prod.ext time (by rw [Prod.snd_sub, path, time]; simp)
  have n : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [e]; change ‖t • w‖ < t; rw [n]; nlinarith
  · rw [e, τ, form_self, n, show t ^ 2 - (t * ‖w‖) ^ 2 = (1 - ‖w‖ ^ 2) * t ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg t), Real.sqrt_sq ht.le]
  · have := norm_pos_iff.mpr h
    have : √(1 - ‖w‖ ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith
    nlinarith

/-- The boost with the velocity `a`, on the plane of the pairs `(t, z)`. -/
def B (a : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := ((p.1 + a * p.2) / √(1 - a ^ 2), (p.2 + a * p.1) / √(1 - a ^ 2))
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

/-- The points `(t, c t)` of a point with the velocity `c`. -/
def line (c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = c * p.1}

lemma gap {a : ℝ} (h : |a| < 1) : 0 < 1 - a ^ 2 := by
  have := abs_lt.mp h
  nlinarith

lemma denom {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) : 0 < 1 + a * b := by
  have := abs_lt.mp ha
  have := abs_lt.mp hb
  nlinarith

/-- Step 4. `B a` keeps `t² - z²`. -/
lemma keeps {a : ℝ} (ha : |a| < 1) (p : ℝ × ℝ) :
    (B a p).1 ^ 2 - (B a p).2 ^ 2 = p.1 ^ 2 - p.2 ^ 2 := by
  have h := gap ha
  simp only [B, LinearMap.coe_mk, AddHom.coe_mk, div_pow, Real.sq_sqrt h.le]
  field_simp; ring

/-- Step 4. The line of a point at rest. -/
lemma rest {a : ℝ} (ha : |a| < 1) : B a '' line 0 = line a := by
  have s := Real.sqrt_pos.mpr (gap ha)
  ext ⟨t, z⟩
  constructor
  · rintro ⟨⟨u, y⟩, h, e⟩
    simp only [line, mem_ofPred_eq, zero_mul] at h
    subst h
    rw [← e]
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, line, mem_ofPred_eq]; ring
  · intro h
    simp only [line, mem_ofPred_eq] at h
    subst h
    refine ⟨(√(1 - a ^ 2) * t, 0), by simp [line], ?_⟩
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk]
    ext <;> field_simp <;> simp

/-- Step 4. The velocity of the composite is less than one. -/
lemma small {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    1 - ((a + b) / (1 + a * b)) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 + a * b) ^ 2 ∧
      |(a + b) / (1 + a * b)| < 1 := by
  have d := denom ha hb
  have e : 1 - ((a + b) / (1 + a * b)) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 + a * b) ^ 2 := by
    field_simp; ring
  refine ⟨e, abs_lt_of_sq_lt_sq ?_ zero_le_one |>.trans_le le_rfl⟩
  have : 0 < (1 - a ^ 2) * (1 - b ^ 2) / (1 + a * b) ^ 2 :=
    div_pos (mul_pos (gap ha) (gap hb)) (pow_pos d 2)
  linarith

/-- Step 4. The product of two boosts. -/
lemma compose {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    B a ∘ₗ B b = B ((a + b) / (1 + a * b)) := by
  have d := denom ha hb
  have sa := Real.sqrt_pos.mpr (gap ha)
  have sb := Real.sqrt_pos.mpr (gap hb)
  have root : √(1 - ((a + b) / (1 + a * b)) ^ 2) =
      √(1 - a ^ 2) * √(1 - b ^ 2) / (1 + a * b) := by
    rw [(small ha hb).1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul (gap ha).le,
      Real.sqrt_sq d.le]
  apply LinearMap.ext
  rintro ⟨t, z⟩
  have d' := d.ne'
  simp only [LinearMap.comp_apply, B, LinearMap.coe_mk, AddHom.coe_mk, root]
  ext
  · rw [show t + (a + b) / (1 + a * b) * z = ((1 + a * b) * t + (a + b) * z) / (1 + a * b) by
      field_simp, div_div_div_cancel_right₀ d']
    field_simp; ring
  · rw [show z + (a + b) / (1 + a * b) * t = ((1 + a * b) * z + (a + b) * t) / (1 + a * b) by
      field_simp, div_div_div_cancel_right₀ d']
    field_simp; ring

/-- Step 4. The value on the two lines of light. -/
lemma lightValue {a e : ℝ} (ha : |a| < 1) (he : e = 1 ∨ e = -1) (t : ℝ) :
    B a (t, e * t) = ((1 + e * a) / √(1 - a ^ 2)) • (t, e * t) := by
  have s := Real.sqrt_pos.mpr (gap ha)
  rcases he with rfl | rfl <;> simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk,
    smul_eq_mul] <;> ext <;> dsimp only <;> ring

/-- Step 4. The velocities `1` and `-1` are kept. -/
lemma light {a e : ℝ} (ha : |a| < 1) (he : e = 1 ∨ e = -1) : B a '' line e = line e := by
  have s := Real.sqrt_pos.mpr (gap ha)
  have f : 0 < (1 + e * a) / √(1 - a ^ 2) := by
    have := abs_lt.mp ha
    apply div_pos _ s
    rcases he with rfl | rfl <;> linarith
  ext ⟨t, z⟩
  constructor
  · rintro ⟨⟨u, y⟩, h, k⟩
    simp only [line, mem_ofPred_eq] at h
    subst h
    rw [← k, lightValue ha he]
    simp only [line, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul]; ring
  · intro h
    simp only [line, mem_ofPred_eq] at h
    subst h
    refine ⟨(((1 + e * a) / √(1 - a ^ 2))⁻¹ * t, e * (((1 + e * a) / √(1 - a ^ 2))⁻¹ * t)),
      by simp [line], ?_⟩
    rw [lightValue ha he, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_left_comm _ e,
      mul_inv_cancel_left₀ f.ne']

/-- geo.spacetime.velocities.proof. Parts (a), (b) and (c). -/
theorem certificate :
    (∀ v w : Event, Future v → Future w →
      0 < form v v ∧ Future (v + w) ∧ τ v * τ w ≤ form v w ∧ τ v + τ w ≤ τ (v + w) ∧
      (form v w = τ v * τ w ↔ ∃ c : ℝ, 0 < c ∧ w = c • v) ∧
      (τ (v + w) = τ v + τ w ↔ ∃ c : ℝ, 0 < c ∧ w = c • v)) ∧
    (∀ (w : Space) (_ : ‖w‖ < 1) (p q : Event) (t : ℝ) (_ : 0 < t) (_ : q.1 - p.1 = t)
      (_ : q.2 = p.2 + (q.1 - p.1) • w),
      Future (q - p) ∧ τ (q - p) = √(1 - ‖w‖ ^ 2) * t ∧ (w ≠ 0 → √(1 - ‖w‖ ^ 2) * t < t)) ∧
    (∀ a : ℝ, |a| < 1 →
      (∀ p, (B a p).1 ^ 2 - (B a p).2 ^ 2 = p.1 ^ 2 - p.2 ^ 2) ∧ B a '' line 0 = line a ∧
      B a '' line 1 = line 1 ∧ B a '' line (-1) = line (-1)) ∧
    (∀ a b : ℝ, |a| < 1 → |b| < 1 →
      B a ∘ₗ B b = B ((a + b) / (1 + a * b)) ∧ |(a + b) / (1 + a * b)| < 1) :=
  ⟨fun _ _ hv hw => ⟨form_pos hv, (sum hv hw).1, (product hv hw).1, (sum hv hw).2.1,
      (product hv hw).2, (sum hv hw).2.2⟩,
    dilation,
    fun _ ha => ⟨keeps ha, rest ha, light ha (.inl rfl), light ha (.inr rfl)⟩,
    fun _ _ ha hb => ⟨compose ha hb, (small ha hb).2⟩⟩

end Arche.Lessons.Spacetime.Velocities
