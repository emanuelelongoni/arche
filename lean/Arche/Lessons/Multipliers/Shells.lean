import Arche.Lessons.Multipliers.Weak
import Mathlib.Data.Set.Finite.List

/-!
# The part of a multiplier in one shell

The hypotheses of `ana.multipliers.mikhlin` and the first half of step 1 of
`ana.multipliers.mikhlin.proof`: the derivatives of the part of `m` near `|ξ| = a` are bounded in the
mean by the product rule.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace Arche.Lessons.Multipliers.Shells
noncomputable section
open Weak

variable {n : ℕ}

/-! ### Derivatives of functions with finitely many derivatives on an open set -/

section Words
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Z : Set (Sp n)}

lemma D_on (hZ : IsOpen Z) {N : ℕ} {f : Sp n → F} (h : ContDiffOn ℝ (N + 1 : ℕ) f Z) (i : Fin n) :
    ContDiffOn ℝ N (D i f) Z :=
  (h.fderiv_of_isOpen hZ (m := N) (by norm_cast)).clm_apply contDiffOn_const

lemma Dw_on (hZ : IsOpen Z) {N : ℕ} (w : List (Fin n)) {f : Sp n → F}
    (h : ContDiffOn ℝ (N + w.length : ℕ) f Z) : ContDiffOn ℝ N (Dw w f) Z := by
  induction w generalizing f with
  | nil => exact h
  | cons i w ih => exact ih (D_on hZ h i)

lemma diffAt (hZ : IsOpen Z) {N : ℕ} {f : Sp n → F} (h : ContDiffOn ℝ (N + 1 : ℕ) f Z) {x : Sp n}
    (hx : x ∈ Z) : DifferentiableAt ℝ f x :=
  (h.contDiffAt (hZ.mem_nhds hx)).differentiableAt (by simp)

lemma Dw_add_on (hZ : IsOpen Z) (w : List (Fin n)) {f g : Sp n → F}
    (hf : ContDiffOn ℝ w.length f Z) (hg : ContDiffOn ℝ w.length g Z) :
    EqOn (Dw w (f + g)) (Dw w f + Dw w g) Z := by
  induction w generalizing f g with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    have e : EqOn (D i (f + g)) (D i f + D i g) Z := fun x hx => by
      simp [D, fderiv_add (diffAt hZ hf hx) (diffAt hZ hg hx)]
    exact (Dw_congr hZ e w).trans (ih (D_on hZ hf i) (D_on hZ hg i))

lemma D_comm_on (hZ : IsOpen Z) {N : ℕ} {f : Sp n → F} (h : ContDiffOn ℝ (N + 2 : ℕ) f Z)
    (i j : Fin n) : EqOn (D i (D j f)) (D j (D i f)) Z := fun x hx => by
  have hc := h.contDiffAt (hZ.mem_nhds hx)
  have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (m := 1) (by norm_cast; omega)).differentiableAt (by simp)
  have s : IsSymmSndFDerivAt ℝ f x := hc.isSymmSndFDerivAt (by simp)
  have k (a b : Fin n) : D a (D b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (e b)) x (e a) = _
    rw [fderiv_clm_apply d (by fun_prop)]; simp
  rw [k, k, s.eq]

lemma Dw_perm_on (hZ : IsOpen Z) {w w' : List (Fin n)} (p : w.Perm w') {f : Sp n → F}
    (h : ContDiffOn ℝ w.length f Z) : EqOn (Dw w f) (Dw w' f) Z := by
  induction p generalizing f with
  | nil => exact fun _ _ => rfl
  | cons i _ ih => exact ih (D_on hZ h i)
  | swap i j l => exact Dw_congr hZ (D_comm_on hZ h i j) l
  | trans p _ a b => exact (a h).trans (b (by rwa [← p.length_eq]))

end Words

/-! ### Norms -/

/-- The norm of `L²(S)`. -/
def nrm {F : Type*} [NormedAddCommGroup F] (S : Set (Sp n)) (f : Sp n → F) : ℝ := √(Q S f)

lemma nrm_add {S : Set (Sp n)} {f g : Sp n → ℂ} (hf : L2 S f) (hg : L2 S g) :
    nrm S (f + g) ≤ nrm S f + nrm S g := by
  rw [nrm, nrm, nrm, Q_eq hf, Q_eq hg, Q_eq (hf.add hg), MemLp.toLp_add,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_add_le _ _

lemma nrm_nonneg {S : Set (Sp n)} (f : Sp n → ℂ) : 0 ≤ nrm S f := Real.sqrt_nonneg _

lemma nrm_congr {S : Set (Sp n)} (hS : MeasurableSet S) {f g : Sp n → ℂ} (h : EqOn f g S) :
    nrm S f = nrm S g := by
  rw [nrm, nrm, Q_congr ((ae_restrict_mem hS).mono h)]

/-- The product rule: `‖D_w(φg)‖ ≤ 2^|w| c B a^(-|w|)`. -/
lemma product_rule {Z S : Set (Sp n)} (hZ : IsOpen Z) (hS : MeasurableSet S) (s : S ⊆ Z)
    (L : ∀ h : Sp n → ℂ, ContinuousOn h Z → L2 S h) (b : ℝ) (hb : 0 ≤ b) (w : List (Fin n))
    {φ : Sp n → ℝ} {g : Sp n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ w.length g Z)
    {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h1 : ∀ u : List (Fin n), u.length ≤ w.length → ∀ ξ, |Dw u φ ξ| ≤ c * b ^ u.length)
    (h2 : ∀ u : List (Fin n), u.length ≤ w.length → nrm S (Dw u g) ≤ B * b ^ u.length) :
    nrm S (Dw w fun ξ => φ ξ • g ξ) ≤ 2 ^ w.length * (c * B) * b ^ w.length := by
  induction w generalizing φ g c B with
  | nil =>
    have a := h2 [] le_rfl
    have d := h1 [] le_rfl
    simp only [Dw, List.length_nil, pow_zero, mul_one, one_mul] at a d ⊢
    have lg := L g hg.continuousOn
    refine le_trans (Real.sqrt_le_sqrt (y := c ^ 2 * Q S g) ?_) ?_
    · have i := (memLp_two_iff_integrable_sq_norm lg.aestronglyMeasurable).1 lg
      rw [Q, Q, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (i.const_mul _)
        (.of_forall fun ξ => ?_)
      simp only [norm_smul, mul_pow, Real.norm_eq_abs]
      gcongr
      exact d ξ
    · rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
      exact mul_le_mul_of_nonneg_left a hc
  | cons i w ih =>
    have hg' : ContDiffOn ℝ w.length g Z := hg.of_le (by norm_cast; simp)
    have e : EqOn (D i fun ξ => φ ξ • g ξ)
        ((fun ξ => D i φ ξ • g ξ) + fun ξ => φ ξ • D i g ξ) Z := fun x hx => by
      rw [D, fderiv_fun_smul (diff hφ x) (diffAt hZ hg hx)]
      simp [D, add_comm]
    have c1 : ContDiffOn ℝ w.length (fun ξ => D i φ ξ • g ξ) Z :=
      ((D_smooth hφ i).of_le (by exact_mod_cast le_top)).contDiffOn.smul hg'
    have c2 : ContDiffOn ℝ w.length (fun ξ => φ ξ • D i g ξ) Z :=
      (hφ.of_le (by exact_mod_cast le_top)).contDiffOn.smul (D_on hZ hg i)
    have q1 := ih (D_smooth hφ i) hg' (c := c * b) (by positivity) hB (fun u hu ξ => by
      have := h1 (i :: u) (Nat.succ_le_succ hu) ξ
      rwa [List.length_cons, pow_succ', ← mul_assoc] at this)
      (fun u hu => h2 u (hu.trans (Nat.le_succ _)))
    have q2 := ih hφ (D_on hZ hg i) (B := B * b) hc (by positivity)
      (fun u hu => h1 u (hu.trans (Nat.le_succ _))) (fun u hu => by
      have := h2 (i :: u) (Nat.succ_le_succ hu)
      rwa [List.length_cons, pow_succ', ← mul_assoc] at this)
    have l (f : Sp n → ℂ) (hf : ContDiffOn ℝ w.length f Z) : L2 S (Dw w f) :=
      L _ (Dw_on hZ (N := 0) w (by simpa using hf)).continuousOn
    calc nrm S (Dw (i :: w) fun ξ => φ ξ • g ξ)
        = nrm S (Dw w (fun ξ => D i φ ξ • g ξ) + Dw w fun ξ => φ ξ • D i g ξ) :=
          nrm_congr hS (((Dw_congr hZ e w).trans (Dw_add_on hZ w c1 c2)).mono s)
      _ ≤ _ := nrm_add (l _ c1) (l _ c2)
      _ ≤ _ := add_le_add q1 q2
      _ = _ := by rw [List.length_cons]; ring

/-! ### The multiplier -/

/-- The integral condition of Mikhlin and Hörmander. -/
structure Cond (k : ℕ) (M : ℝ) (m : Sp n → ℂ) : Prop where
  smooth : ContDiffOn ℝ k m {0}ᶜ
  bound : ∀ R : ℝ, 0 < R → ∀ α : Fin n → ℕ, ∑ i, α i ≤ k →
    R ^ (2 * ((∑ i, α i : ℕ) : ℤ) - n) * ∫ ξ in {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}, ‖pd α m ξ‖ ^ 2 ≤ M ^ 2

/-- The shell `a/2 < |ξ| < 2a`. -/
def shell (n : ℕ) (a : ℝ) : Set (Sp n) := {ξ | a / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * a}

lemma open_shell (r R : ℝ) : IsOpen {ξ : Sp n | r < ‖ξ‖ ∧ ‖ξ‖ < R} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma l2_shell {r R : ℝ} (hr : 0 < r) (h : Sp n → ℂ) (hh : ContinuousOn h {0}ᶜ) :
    L2 {ξ | r < ‖ξ‖ ∧ ‖ξ‖ < R} h := by
  let T : Set (Sp n) := {ξ | r ≤ ‖ξ‖} ∩ closedBall 0 R
  have cT : IsCompact T := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have sub : {ξ : Sp n | r < ‖ξ‖ ∧ ‖ξ‖ < R} ⊆ T := fun ξ h => ⟨h.1.le, by simpa using h.2.le⟩
  have cc : ContinuousOn h T := hh.mono fun ξ hξ h0 => by
    have h1 : r ≤ ‖ξ‖ := hξ.1
    rw [mem_singleton_iff.1 h0, norm_zero] at h1; linarith
  have i : IntegrableOn (fun ξ => ‖h ξ‖ ^ 2) T := (cc.norm.pow 2).integrableOn_compact cT
  exact (memLp_two_iff_integrable_sq_norm ((cc.mono sub).aestronglyMeasurable
    (open_shell r R).measurableSet)).2 (i.mono_set sub)

/-- The condition on the two shells that make up `a/2 < |ξ| < 2a`. -/
lemma Cond.shell {k : ℕ} {M : ℝ} {m : Sp n → ℂ} (h : Cond k M m) {a : ℝ} (ha : 0 < a)
    (w : List (Fin n)) (hw : w.length ≤ k) :
    nrm (shell n a) (Dw w m) ≤ (2 ^ (k + 1) * |M| * √(a ^ n)) * a⁻¹ ^ w.length := by
  have Z : IsOpen ({0}ᶜ : Set (Sp n)) := isOpen_compl_singleton
  let g := fun ξ => ‖Dw w m ξ‖ ^ 2
  have cD : ContinuousOn (Dw w m) {0}ᶜ :=
    (Dw_on Z (N := 0) w (h.smooth.of_le (by norm_cast; omega))).continuousOn
  have int (r R : ℝ) (hr : 0 < r) : IntegrableOn g {ξ | r < ‖ξ‖ ∧ ‖ξ‖ < R} := by
    have := l2_shell (R := R) hr _ cD
    exact (memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this
  have one (R : ℝ) (hR : 0 < R) : ∫ ξ in {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}, g ξ ≤
      M ^ 2 * (R ^ n * (R⁻¹ ^ w.length) ^ 2) := by
    have b := h.bound R hR (fun i => w.count i) (by rwa [count_sum])
    have e : ∫ ξ in {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}, ‖pd (fun i => w.count i) m ξ‖ ^ 2 =
        ∫ ξ in {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}, g ξ := by
      refine setIntegral_congr_fun (open_shell _ _).measurableSet fun ξ hξ => ?_
      have hξ0 : ξ ∈ ({0}ᶜ : Set (Sp n)) := fun h0 => by
        have := hξ.1
        rw [mem_singleton_iff.1 h0, norm_zero] at this; linarith
      have p : w.Perm (word fun i => w.count i) :=
        List.perm_iff_count.2 fun i => (word_count (fun i => w.count i) i).symm
      simp only [g]
      rw [Dw_perm_on Z p (h.smooth.of_le (by exact_mod_cast hw)) hξ0]; rfl
    rw [e, count_sum, zpow_sub₀ hR.ne', zpow_natCast, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at b
    have pw : R ^ (2 * (w.length : ℤ)) = R ^ w.length * R ^ w.length := by
      rw [two_mul, zpow_add₀ hR.ne', zpow_natCast]
    rw [pw] at b
    have q : (0 : ℝ) < R ^ w.length := by positivity
    calc _ = (R ^ w.length * R ^ w.length * ∫ ξ in {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}, g ξ) *
          (R⁻¹ ^ w.length) ^ 2 := by rw [inv_pow]; field_simp
      _ ≤ (M ^ 2 * R ^ n) * (R⁻¹ ^ w.length) ^ 2 := by gcongr
      _ = _ := by ring
  have null : volume (sphere (0 : Sp n) a) = 0 := Measure.addHaar_sphere_of_ne_zero _ _ ha.ne'
  have cover : Shells.shell n a ⊆ ({ξ | a / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * (a / 2)} ∪
      {ξ | a < ‖ξ‖ ∧ ‖ξ‖ < 2 * a}) ∪ sphere 0 a := fun ξ hξ => by
    rcases lt_trichotomy ‖ξ‖ a with c | c | c
    · exact .inl (.inl ⟨hξ.1, by linarith⟩)
    · exact .inr (by simpa using c)
    · exact .inl (.inr ⟨c, hξ.2⟩)
  have g0 : 0 ≤ g := fun ξ => by positivity
  have i1 := int (a / 2) (2 * (a / 2)) (by positivity)
  have i2 := int a (2 * a) ha
  have i3 : IntegrableOn g (sphere (0 : Sp n) a) := IntegrableOn.of_measure_zero null
  have hq : Q (Shells.shell n a) (Dw w m) ≤
      (2 ^ (k + 1) * |M| * √(a ^ n) * a⁻¹ ^ w.length) ^ 2 := by
    calc Q (Shells.shell n a) (Dw w m) ≤ ∫ ξ in ({ξ | a / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * (a / 2)} ∪
          {ξ | a < ‖ξ‖ ∧ ‖ξ‖ < 2 * a}) ∪ sphere 0 a, g ξ :=
          setIntegral_mono_set ((i1.union i2).union i3) (.of_forall g0) (.of_forall cover)
      _ = ∫ ξ in {ξ | a / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * (a / 2)} ∪ {ξ | a < ‖ξ‖ ∧ ‖ξ‖ < 2 * a}, g ξ :=
          setIntegral_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 null))
      _ = (∫ ξ in {ξ | a / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * (a / 2)}, g ξ) +
          ∫ ξ in {ξ | a < ‖ξ‖ ∧ ‖ξ‖ < 2 * a}, g ξ :=
          setIntegral_union (Set.disjoint_left.2 fun ξ h h' => by
            have := h.2; have := h'.1; linarith) (open_shell _ _).measurableSet i1 i2
      _ ≤ M ^ 2 * ((a / 2) ^ n * ((a / 2)⁻¹ ^ w.length) ^ 2) +
          M ^ 2 * (a ^ n * (a⁻¹ ^ w.length) ^ 2) := add_le_add (one _ (by positivity)) (one a ha)
      _ ≤ M ^ 2 * (a ^ n * (2 ^ k * a⁻¹ ^ w.length) ^ 2) +
          M ^ 2 * (a ^ n * (2 ^ k * a⁻¹ ^ w.length) ^ 2) := by
          have e : (a / 2)⁻¹ ^ w.length = 2 ^ w.length * a⁻¹ ^ w.length := by
            rw [inv_div, div_eq_mul_inv, mul_pow]
          have p2 : (2 : ℝ) ^ w.length ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hw
          have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
          rw [e]
          gcongr
          · linarith
          · exact le_mul_of_one_le_left (by positivity) p1
      _ ≤ _ := by
          have : (2 ^ (k + 1) * |M| * √(a ^ n) * a⁻¹ ^ w.length) ^ 2 =
              4 * (M ^ 2 * (a ^ n * (2 ^ k * a⁻¹ ^ w.length) ^ 2)) := by
            rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring
          rw [this]
          have : 0 ≤ M ^ 2 * (a ^ n * (2 ^ k * a⁻¹ ^ w.length) ^ 2) := by positivity
          linarith
  rw [nrm]
  exact Real.sqrt_le_iff.2 ⟨by positivity, hq⟩

/-- The part `θ(ξ/a) m(ξ)` of the multiplier. -/
def part (θ : Sp n → ℝ) (a : ℝ) (m : Sp n → ℂ) (ξ : Sp n) : ℂ := θ (a⁻¹ • ξ) • m ξ

/-- `θ` is smooth, and `0` outside of `1/2 < |ξ| < 2`. -/
structure Cut (θ : Sp n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  zero : ∀ ξ, ξ ∉ shell n 1 → θ ξ = 0

lemma Cut.part_zero {θ : Sp n → ℝ} (h : Cut θ) {a : ℝ} (ha : 0 < a) (m : Sp n → ℂ) {ξ : Sp n}
    (hξ : ξ ∉ shell n a) : part θ a m ξ = 0 := by
  rw [part, h.zero, zero_smul]
  intro c
  apply hξ
  have e : ‖a⁻¹ • ξ‖ = ‖ξ‖ / a := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  rw [shell, mem_ofPred_eq, e, lt_div_iff₀ ha, div_lt_iff₀ ha] at c
  exact ⟨by linarith [c.1], by linarith [c.2]⟩

lemma part_support {θ : Sp n → ℝ} (h : Cut θ) {a : ℝ} (ha : 0 < a) (m : Sp n → ℂ) :
    tsupport (part θ a m) ⊆ {ξ | a / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * a} := by
  refine closure_minimal (fun ξ hξ => ?_)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  by_contra c
  exact hξ (h.part_zero ha m fun s => c ⟨s.1.le, s.2.le⟩)

lemma part_compact {θ : Sp n → ℝ} (h : Cut θ) {a : ℝ} (ha : 0 < a) (m : Sp n → ℂ) :
    HasCompactSupport (part θ a m) :=
  (isCompact_closedBall (0 : Sp n) (2 * a)).of_isClosed_subset (isClosed_tsupport _)
    ((part_support h ha m).trans fun ξ hξ => by simpa using hξ.2)

lemma part_smooth {θ : Sp n → ℝ} (h : Cut θ) {a : ℝ} (ha : 0 < a) {k : ℕ} {m : Sp n → ℂ}
    (hm : ContDiffOn ℝ k m {0}ᶜ) : ContDiff ℝ k (part θ a m) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have : ξ ∉ tsupport (part θ a m) := fun c => by
      have := (part_support h ha m c).1
      rw [hξ, norm_zero] at this; linarith
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds this] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  · have a1 : ContDiff ℝ k fun ξ : Sp n => θ (a⁻¹ • ξ) :=
      (h.smooth.of_le (by exact_mod_cast le_top)).comp (contDiff_const_smul _)
    exact a1.contDiffAt.smul (hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))

lemma Dw_scale {θ : Sp n → ℝ} (h : ContDiff ℝ ∞ θ) (b : ℝ) (w : List (Fin n)) :
    Dw w (fun ξ => θ (b • ξ)) = b ^ w.length • fun ξ => Dw w θ (b • ξ) := by
  induction w generalizing θ with
  | nil => simp [Dw]
  | cons i w ih =>
    have : D i (fun ξ => θ (b • ξ)) = b • fun ξ => D i θ (b • ξ) := by
      ext ξ
      have a := (diff h (b • ξ)).hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).const_smul b)
      change fderiv ℝ (θ ∘ fun ξ => b • ξ) ξ (e i) = _
      rw [a.fderiv]
      simp [D]
    have sm : ContDiff ℝ ∞ fun ξ => D i θ (b • ξ) := (D_smooth h i).comp (contDiff_const_smul b)
    rw [Dw, this, Dw_smul sm, ih (D_smooth h i), smul_smul,
      List.length_cons, pow_succ']
    rfl

/-- The derivatives of `θ(ξ/a)` of the order `i` are at most `c a^(-i)`. -/
lemma cut_bound {θ : Sp n → ℝ} (h : Cut θ) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : ℝ, 0 < a →
    ∀ u : List (Fin n), u.length ≤ k → ∀ ξ, |Dw u (fun ξ => θ (a⁻¹ • ξ)) ξ| ≤ c * a⁻¹ ^ u.length := by
  have cs : HasCompactSupport θ := HasCompactSupport.intro (isCompact_closedBall (0 : Sp n) 2)
    fun ξ hξ => h.zero ξ fun c => hξ (by simpa using c.2.le)
  have t : Test univ θ := ⟨h.smooth, cs, subset_univ _⟩
  choose C hC using fun u : List (Fin n) =>
    (Dw_test t u).smooth.continuous.bounded_above_of_compact_support (Dw_test t u).compact
  have C0 (u) : 0 ≤ C u := (norm_nonneg _).trans (hC u 0)
  have fin : {u : List (Fin n) | u.length ≤ k}.Finite := List.finite_length_le (Fin n) k
  refine ⟨∑ u ∈ fin.toFinset, C u, Finset.sum_nonneg fun u _ => C0 u, fun a ha u hu ξ => ?_⟩
  rw [Dw_scale h.smooth, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  gcongr
  exact (hC u _).trans (Finset.single_le_sum (fun u _ => C0 u) (fin.mem_toFinset.2 hu))

/-- The first half of step 1: `‖∂^α m_j‖₂ ≤ c M a^(n/2 - |α|)`. -/
theorem part_bound {θ : Sp n → ℝ} (h : Cut θ) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (M : ℝ) (m : Sp n → ℂ),
    Cond k M m → ∀ a : ℝ, 0 < a → ∀ w : List (Fin n), w.length ≤ k →
      nrm univ (Dw w (part θ a m)) ≤ c * |M| * √(a ^ n) * a⁻¹ ^ w.length := by
  obtain ⟨c, c0, hc⟩ := cut_bound h k
  refine ⟨2 ^ k * (c * 2 ^ (k + 1)), by positivity, fun M m hm a ha w hw => ?_⟩
  have ha2 : 0 < a / 2 := by positivity
  have sub : shell n a ⊆ {0}ᶜ := fun ξ hξ h0 => by
    have := hξ.1
    rw [mem_singleton_iff.1 h0, norm_zero] at this; linarith
  have main := product_rule (S := shell n a) isOpen_compl_singleton (open_shell _ _).measurableSet sub
    (l2_shell ha2) a⁻¹ (by positivity) w (φ := fun ξ => θ (a⁻¹ • ξ)) (g := m)
    (h.smooth.comp (contDiff_const_smul _)) (hm.smooth.of_le (by exact_mod_cast hw)) c0
    (B := 2 ^ (k + 1) * |M| * √(a ^ n)) (by positivity)
    (fun u hu => hc a ha u (hu.trans hw)) (fun u hu => hm.shell ha u (hu.trans hw))
  have e : nrm univ (Dw w (part θ a m)) = nrm (shell n a) (Dw w (part θ a m)) := by
    rw [nrm, nrm, Q, Q, Measure.restrict_univ]
    congr 1
    let T : Set (Sp n) := {ξ | a / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * a}
    have z (ξ) (hξ : ξ ∉ T) : ‖Dw w (part θ a m) ξ‖ ^ 2 = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun c => hξ (part_support h ha m (Dw_support w _ c))]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z]
    refine setIntegral_congr_set ?_
    have n1 : volume (sphere (0 : Sp n) (a / 2)) = 0 := Measure.addHaar_sphere_of_ne_zero _ _ ha2.ne'
    have n2 : volume (sphere (0 : Sp n) (2 * a)) = 0 :=
      Measure.addHaar_sphere_of_ne_zero _ _ (by positivity)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 n1, measure_eq_zero_iff_ae_notMem.1 n2]
      with ξ h1 h2
    simp only [mem_sphere_zero_iff_norm] at h1 h2
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm h1), lt_of_le_of_ne h.2 h2⟩,
      fun h => ⟨h.1.le, h.2.le⟩⟩
  rw [e]
  refine main.trans ?_
  have p : (2 : ℝ) ^ w.length ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hw
  calc _ ≤ 2 ^ k * (c * (2 ^ (k + 1) * |M| * √(a ^ n))) * a⁻¹ ^ w.length := by gcongr
    _ = _ := by ring

end
end Arche.Lessons.Multipliers.Shells
