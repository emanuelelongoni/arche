import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Arche.Lessons.ConservationLaws.EntropyJump
import Arche.Lessons.ConservationLaws.Kruzhkov
import Arche.Lessons.ConservationLaws.Pieces

/-!
# A rectangular pulse

The certificate of `x.ana.conservation.pulse.solution`: the left edge opens into a fan, the right edge is a
jump, and after the time `2` the fan follows the jump at `√(2t)`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.Pulse
noncomputable section

/-- The initial values: `1` on `(0,1)` and `0` elsewhere. -/
def pulse₀ (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then 1 else 0

/-- The solution. On the line `x = t` it has the value `1` of both sides. -/
def pulse (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ 2 then
    if 0 < p.1 ∧ p.1 ≤ p.2 then p.1 / p.2 else if p.2 < p.1 ∧ p.1 < 1 + p.2 / 2 then 1 else 0
  else if 0 < p.1 ∧ p.1 < √(2 * p.2) then p.1 / p.2 else 0

/-! ### The front `√(2t)` -/

lemma sqrt_le_line {t : ℝ} (ht : 0 < t) : √(2 * t) ≤ 1 + t/2 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (1 - t/2)]⟩

lemma sqrt_le_t {t : ℝ} (ht : 2 ≤ t) : √(2 * t) ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

lemma t_le_sqrt {t : ℝ} (h0 : 0 < t) (ht : t ≤ 2) : t ≤ √(2 * t) := Real.le_sqrt_of_sq_le (by nlinarith)

/-- Step 2: `s(t) = √(2t)` solves `s' = s/(2t)`, that is `s' = (s/t + 0)/2`. -/
lemma front_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => √(2 * t)) (√(2 * t) / t / 2) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  refine (h.sqrt (by positivity)).congr_deriv ?_
  have h1 : 0 < √(2 * t) := Real.sqrt_pos.mpr (by positivity)
  have h2 : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  field_simp
  linarith

/-- Step 2: `s(2) = 2`, the value next to the jump is `√(2/t)`, and the area stays `1`. -/
theorem front {t : ℝ} (ht : 0 < t) : √(2 * 2) = (2:ℝ) ∧ √(2 * t) / t = √(2 / t) ∧
    ∫ x in 0..√(2 * t), x / t = 1 := by
  refine ⟨Real.sqrt_mul_self (by norm_num), ?_, ?_⟩
  · rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), div_eq_div_iff ht.ne'
      (Real.sqrt_pos.mpr ht).ne', mul_assoc, Real.mul_self_sqrt ht.le]
  · rw [intervalIntegral.integral_div, integral_id, Real.sq_sqrt (by positivity)]
    field_simp; ring

/-! ### Bounds and measurability -/

lemma pulse_mem (p : ℝ × ℝ) (hp : p ∈ Upper) : 0 ≤ pulse p ∧ pulse p ≤ 1 := by
  have h0 : 0 < p.2 := hp
  unfold pulse
  split_ifs with h1 h2 h3 h4
  · exact ⟨div_nonneg h2.1.le h0.le, (div_le_one h0).mpr h2.2⟩
  · simp
  · simp
  · exact ⟨div_nonneg h4.1.le h0.le, (div_le_one h0).mpr (h4.2.le.trans (sqrt_le_t (not_le.mp h1).le))⟩
  · simp

lemma pulse_abs (p : ℝ × ℝ) (hp : p ∈ Upper) : |pulse p| ≤ 1 := by
  rw [abs_of_nonneg (pulse_mem p hp).1]; exact (pulse_mem p hp).2

lemma pulse_measurable : Measurable pulse := by
  have m1 : Measurable fun p : ℝ × ℝ => p.1 / p.2 := measurable_fst.div measurable_snd
  have s0 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (Measurable.ite (s0.inter (measurableSet_le measurable_fst measurable_snd)) m1
      (Measurable.ite ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst ((measurable_snd.div_const 2).const_add 1)))
        measurable_const measurable_const))
    (Measurable.ite (s0.inter (measurableSet_lt measurable_fst (measurable_snd.const_mul 2).sqrt)) m1
      measurable_const)

lemma pulse₀_measurable : Measurable pulse₀ :=
  Measurable.ite measurableSet_Ioo measurable_const measurable_const

lemma pulse₀_abs (x : ℝ) : |pulse₀ x| ≤ 1 := by unfold pulse₀; split_ifs <;> simp

/-! ### One curve -/

lemma burgers_convex : StrictConvexOn ℝ univ burgers := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, burgers]
  have h : 0 < a * b * (x - y)^2 := by
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy); positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

/-- Inside an open set `O` that meets one curve, between two pieces `g₁` and `g₂`: if the speed is the
mean of the two values, or the values are equal, and the values do not go up, the entropy inequality holds for the test functions of `O`. -/
lemma curve {g₁ g₂ φ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} {I : Set ℝ} {s : ℝ → ℝ} (hO : IsOpen O)
    (hU : O ⊆ Upper) (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hOI : ∀ p ∈ O, p.2 ∈ I)
    (hcu : ∀ t ∈ I, (s t, t) ∈ O)
    (h₁ : ∀ p ∈ leftOf s O, pulse p = g₁ p) (h₂ : ∀ p ∈ rightOf s O, pulse p = g₂ p)
    (P₁ : ∀ W, IsOpen W → W ⊆ Upper → (∀ p ∈ W, pulse p = g₁ p) → Piece pulse g₁ W)
    (P₂ : ∀ W, IsOpen W → W ⊆ Upper → (∀ p ∈ W, pulse p = g₂ p) → Piece pulse g₂ W)
    (speed : ∀ t ∈ I, HasDerivAt s ((g₁ (s t, t) + g₂ (s t, t)) / 2) t ∨ g₂ (s t, t) = g₁ (s t, t))
    (down : ∀ t ∈ I, g₂ (s t, t) ≤ g₁ (s t, t)) (k : ℝ) (hφ : Test O φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |pulse p - k|) (fun p => q burgers (pulse p) k) φ := by
  have Q₁ := P₁ _ (isOpen_leftOf hs.continuousOn hO hOI) (leftOf_subset.trans hU) h₁
  have Q₂ := P₂ _ (isOpen_rightOf hs.continuousOn hO hOI) (rightOf_subset.trans hU) h₂
  rw [pair_restrict isOpen_Upper.measurableSet hU hφ]
  refine ((EntropyJump.entropy_jump (um := fun t => g₁ (s t, t)) (up := fun t => g₂ (s t, t))
    burgers_smooth hI hs hO hOI hcu Q₁.contDiffOn Q₂.contDiffOn
    (fun t ht => Q₁.limit (hU (hcu t ht)) rfl) (fun t ht => Q₂.limit (hU (hcu t ht)) rfl) ?_ ?_).2
    burgers_convex).mpr down k φ hφ h0
  · rintro p (hp | hp)
    · exact Q₁.equation p hp
    · exact Q₂.equation p hp
  · intro t ht
    rcases speed t ht with h | h
    · rw [h.deriv]
      simp only [burgers]; ring
    · simp only [h, sub_self, mul_zero]

/-! ### The five open sets -/

lemma o_sqrt : IsOpen {p : ℝ × ℝ | p.1 < √(2 * p.2)} :=
  isOpen_lt continuous_fst (continuous_snd.const_mul 2).sqrt

lemma o_diag : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd

lemma o_diag' : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst

lemma o_pos : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst

lemma o_early : IsOpen {p : ℝ × ℝ | p.2 < 2} := isOpen_lt continuous_snd continuous_const

lemma o_late : IsOpen {p : ℝ × ℝ | 2 < p.2} := isOpen_lt continuous_const continuous_snd

lemma o_line : IsOpen {p : ℝ × ℝ | p.1 < 1 + p.2/2} :=
  isOpen_lt continuous_fst (continuous_const.add (continuous_snd.div_const 2))

lemma o_line' : IsOpen {p : ℝ × ℝ | 1 + p.2/2 < p.1} :=
  isOpen_lt (continuous_const.add (continuous_snd.div_const 2)) continuous_fst

/-- Around `x = 0`, around `x = t` for `t < 2`, around the jump for `t < 2`, around the jump for `t > 2`, and
the region on the right side, where `u = 0`. -/
def sets : Fin 5 → Set (ℝ × ℝ) := ![{p | 0 < p.2 ∧ p.1 < p.2 ∧ p.1 < √(2 * p.2)},
  {p | 0 < p.2 ∧ p.2 < 2 ∧ 0 < p.1 ∧ p.1 < 1 + p.2/2}, {p | 0 < p.2 ∧ p.2 < 2 ∧ p.2 < p.1},
  {p | 0 < p.2 ∧ 2 < p.2 ∧ 0 < p.1}, {p | 0 < p.2 ∧ 1 + p.2/2 < p.1}]

lemma sets_open (i : Fin 5) : IsOpen (sets i) := by
  fin_cases i
  exacts [isOpen_Upper.inter (o_diag.inter o_sqrt), isOpen_Upper.inter (o_early.inter (o_pos.inter o_line)),
    isOpen_Upper.inter (o_early.inter o_diag'), isOpen_Upper.inter (o_late.inter o_pos),
    isOpen_Upper.inter o_line']

lemma sets_upper (i : Fin 5) : sets i ⊆ Upper := by
  fin_cases i <;> exact fun p hp => hp.1

/-- They cover everything except the point `(2,2)`. -/
lemma sets_cover : Upper \ {((2:ℝ), (2:ℝ))} ⊆ ⋃ i, sets i := by
  rintro ⟨x, t⟩ ⟨ht, hne⟩
  have ht : 0 < t := ht
  refine mem_iUnion.mpr ?_
  rcases lt_trichotomy t 2 with h2 | h2 | h2
  · rcases lt_or_ge x t with hx | hx
    · exact ⟨0, ht, hx, hx.trans_le (t_le_sqrt ht h2.le)⟩
    · rcases lt_or_ge x (1 + t/2) with hx' | hx'
      · exact ⟨1, ht, h2, ht.trans_le hx, hx'⟩
      · exact ⟨2, ht, h2, show t < x by linarith⟩
  · subst h2
    rcases lt_trichotomy x 2 with hx | hx | hx
    · exact ⟨0, ht, hx, by simp only; rw [(front ht).1]; exact hx⟩
    · exact absurd (by rw [hx]; rfl) hne
    · exact ⟨4, ht, show (1:ℝ) + 2/2 < x by linarith⟩
  · rcases le_or_gt x 0 with hx | hx
    · exact ⟨0, ht, hx.trans_lt ht, hx.trans_lt (Real.sqrt_pos.mpr (by positivity))⟩
    · exact ⟨3, ht, h2, hx⟩

/-- Steps 1 and 2: the inequality for the test functions of each of the five sets. -/
lemma sets_entropy (k : ℝ) (i : Fin 5) {φ : ℝ × ℝ → ℝ} (hφ : Test (sets i) φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |pulse p - k|) (fun p => q burgers (pulse p) k) φ := by
  have c : ∀ c : ℝ, ∀ W, IsOpen W → W ⊆ Upper → (∀ p ∈ W, pulse p = c) → Piece pulse (fun _ => c) W :=
    fun c W h h' e => Piece.const h h' e
  have oS := sets_open i
  have uS := sets_upper i
  fin_cases i
  · -- the fan begins at `x = 0`
    refine curve (I := Ioi 0) (s := fun _ => 0) (g₁ := fun _ => 0) (g₂ := fan) oS uS isOpen_Ioi
      contDiffOn_const (fun p hp => hp.1)
      (fun t ht => ⟨ht, ht, Real.sqrt_pos.mpr (mul_pos two_pos ht)⟩) (fun p hp => ?_) (fun p hp => ?_)
      (c 0) (fun W => Piece.fan) (fun t _ => .inr (by simp [fan]))
      (fun t _ => by simp [fan]) k hφ h0
    · have h : p.1 < 0 := hp.2
      simp only [pulse]
      split_ifs with a1 a2 a3 a4
      · exact absurd a2.1 h.not_gt
      · exact absurd (a3.1.trans h) hp.1.1.not_gt
      · rfl
      · exact absurd a4.1 h.not_gt
      · rfl
    · have h : 0 < p.1 := hp.2
      simp only [pulse]
      rw [ite_eq_left (show 0 < p.1 ∧ p.1 ≤ p.2 from ⟨h, hp.1.2.1.le⟩),
        ite_eq_left (show 0 < p.1 ∧ p.1 < √(2 * p.2) from ⟨h, hp.1.2.2⟩), ite_self]; rfl
  · -- the fan ends at `x = t`
    refine curve (I := Ioo 0 2) (s := fun t => t) (g₁ := fan) (g₂ := fun _ => 1) oS uS isOpen_Ioo
      contDiffOn_id (fun p hp => ⟨hp.1, hp.2.1⟩)
      (fun t ht => ⟨ht.1, ht.2, ht.1, show t < 1 + t/2 by linarith [ht.2]⟩) (fun p hp => ?_)
      (fun p hp => ?_) (fun W => Piece.fan) (c 1) (fun t ht => ?_)
      (fun t ht => by simp [fan, ht.1.ne']) k hφ h0
    · have h : p.1 < p.2 := hp.2
      simp only [pulse]
      rw [ite_eq_left hp.1.2.1.le, ite_eq_left (show 0 < p.1 ∧ p.1 ≤ p.2 from ⟨hp.1.2.2.1, h.le⟩)]; rfl
    · have h : p.2 < p.1 := hp.2
      simp only [pulse]
      rw [ite_eq_left hp.1.2.1.le, ite_eq_right (fun h' => h.not_ge h'.2),
        ite_eq_left (show p.2 < p.1 ∧ p.1 < 1 + p.2/2 from ⟨h, hp.1.2.2.2⟩)]
    · exact .inr (by simp [fan, ht.1.ne'])
  · -- the jump from `1` to `0`
    refine curve (I := Ioo 0 2) (s := fun t => 1 + t/2) (g₁ := fun _ => 1) (g₂ := fun _ => 0) oS uS isOpen_Ioo
      (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 1 + t/2).contDiffOn (fun p hp => ⟨hp.1, hp.2.1⟩)
      (fun t ht => ⟨ht.1, ht.2, show t < 1 + t/2 by linarith [ht.2]⟩) (fun p hp => ?_)
      (fun p hp => ?_) (c 1) (c 0) (fun t ht => ?_) (fun t ht => zero_le_one) k hφ h0
    · have h : p.1 < 1 + p.2/2 := hp.2
      simp only [pulse]
      rw [ite_eq_left hp.1.2.1.le, ite_eq_right (fun h' => hp.1.2.2.not_ge h'.2),
        ite_eq_left (show p.2 < p.1 ∧ p.1 < 1 + p.2/2 from ⟨hp.1.2.2, h⟩)]
    · have h : 1 + p.2/2 < p.1 := hp.2
      simp only [pulse]
      rw [ite_eq_left hp.1.2.1.le, ite_eq_right (fun h' => hp.1.2.2.not_ge h'.2),
        ite_eq_right (fun h' => h.not_gt h'.2)]
    · left; simpa using ((hasDerivAt_id t).div_const 2).const_add 1
  · -- the jump at `√(2t)`
    refine curve (I := Ioi 2) (s := fun t => √(2 * t)) (g₁ := fan) (g₂ := fun _ => 0) oS uS isOpen_Ioi
      (fun t ht => (ContDiffAt.sqrt (by fun_prop) (by have : (2:ℝ) < t := ht; positivity)).contDiffWithinAt)
      (fun p hp => hp.2.1) (fun t ht => ?_) (fun p hp => ?_)
      (fun p hp => ?_) (fun W => Piece.fan) (c 0) (fun t ht => ?_) (fun t ht => ?_) k hφ h0
    · have : (2:ℝ) < t := ht
      exact ⟨show 0 < t by linarith, ht, Real.sqrt_pos.mpr (by linarith)⟩
    · simp only [pulse]
      rw [ite_eq_right hp.1.2.1.not_ge, ite_eq_left (show 0 < p.1 ∧ p.1 < √(2 * p.2) from ⟨hp.1.2.2, hp.2⟩)]; rfl
    · have h : √(2 * p.2) < p.1 := hp.2
      simp only [pulse]
      rw [ite_eq_right hp.1.2.1.not_ge, ite_eq_right (fun h' => h.not_gt h'.2)]
    · have : (2:ℝ) < t := ht
      left; simpa [fan] using front_deriv (show 0 < t by linarith)
    · have : (2:ℝ) < t := ht
      exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  · -- `u = 0` on the right side; any curve will do
    have z : ∀ p ∈ sets 4, pulse p = 0 := fun p hp => by
      have h1 : 0 < p.2 := hp.1
      have h : 1 + p.2/2 < p.1 := hp.2
      simp only [pulse]
      split_ifs with a1 a2 a3 a4
      · linarith [a2.2]
      · exact absurd a3.2 h.not_gt
      · rfl
      · exact absurd (a4.2.trans_le (sqrt_le_line h1)) h.not_gt
      · rfl
    refine curve (I := Ioi 0) (s := fun t => 2 + t/2) (g₁ := fun _ => 0) (g₂ := fun _ => 0) oS uS isOpen_Ioi
      (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 + t/2).contDiffOn (fun p hp => hp.1)
      (fun t ht => ⟨ht, show 1 + t/2 < 2 + t/2 by linarith⟩) (fun p hp => z p hp.1)
      (fun p hp => z p hp.1) (c 0) (c 0) (fun t ht => .inr rfl) (fun t ht => le_rfl) k hφ h0

/-! ### Step 3 -/

/-- One point does no harm: multiply the test function by a smooth function that is `0` on the disc with the
radius `δ`, `1` outside of the disc with the radius `2δ`, and has derivatives of size at most `c/δ`. The error
is at most a constant times `δ² · 1/δ`. -/
theorem remove_point {U F : ℝ × ℝ → ℝ} {C : ℝ} (hU : Measurable U) (hF : Measurable F)
    (bU : ∀ p ∈ Upper, |U p| ≤ C) (bF : ∀ p ∈ Upper, |F p| ≤ C) (P : ℝ × ℝ)
    (h : ∀ φ, Test (Upper \ {P}) φ → (∀ p, 0 ≤ φ p) → 0 ≤ pair Upper U F φ) {φ : ℝ × ℝ → ℝ}
    (hφ : Test Upper φ) (h0 : ∀ p, 0 ≤ φ p) : 0 ≤ pair Upper U F φ := by
  have mU := isOpen_Upper.measurableSet
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bU (0, 1) (show (0:ℝ) < 1 from one_pos))
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have bs : ContDiff ℝ ∞ b := b.contDiff
  have dφ : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have db : Differentiable ℝ b := bs.differentiable (by simp)
  obtain ⟨A, hA⟩ := hφ.compact.exists_bound_of_continuous hφ.smooth.continuous
  obtain ⟨A', hA'⟩ := (hφ.compact.fderiv ℝ).exists_bound_of_continuous (hφ.smooth.continuous_fderiv (by simp))
  obtain ⟨B', hB'⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (bs.continuous_fderiv (by simp))
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have A0' : 0 ≤ A' := (norm_nonneg _).trans (hA' 0)
  have B0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  -- the error for the radius `δ`
  have err : ∀ δ > 0, δ ≤ 1 → -(2 * C * (A' + A * B') * 16 * δ) ≤ pair Upper U F φ := by
    intro δ hδ hδ1
    let β : ℝ × ℝ → ℝ := fun p => b (δ⁻¹ • (p - P))
    have sβ : ContDiff ℝ ∞ β := bs.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => δ⁻¹ • (p - P))
    have dβ : ∀ p, HasFDerivAt β (δ⁻¹ • fderiv ℝ b (δ⁻¹ • (p - P))) p := fun p => by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => δ⁻¹ • (p - P)) (δ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
        ((hasFDerivAt_id p).sub_const P).fun_const_smul δ⁻¹
      refine ((db _).hasFDerivAt.comp p h1).congr_fderiv ?_
      ext <;> simp
    have t1 : Test (Upper \ {P}) fun p => (1 - β p) * φ p := by
      refine hφ.mul_left (contDiff_const.sub sβ) fun p hp => ⟨hp.2, fun hpP => ?_⟩
      rw [mem_singleton_iff] at hpP
      subst hpP
      have near : ∀ᶠ z in 𝓝 p, 1 - β z = 0 := by
        filter_upwards [Metric.closedBall_mem_nhds p hδ] with z hz
        have : δ⁻¹ • (z - p) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
            inv_mul_le_iff₀ hδ, mul_one, ← dist_eq_norm]
          exact hz
        simp only [β, b.one_of_mem_closedBall this, sub_self]
      exact (notMem_tsupport_iff_eventuallyEq.mpr near) hp.1
    have t2 : Test Upper fun p => β p * φ p := hφ.mul_left sβ inter_subset_right
    have n1 := h _ t1 fun p => mul_nonneg (sub_nonneg.mpr b.le_one) (h0 p)
    have ii : ∀ {ψ : ℝ × ℝ → ℝ}, Test Upper ψ →
        IntegrableOn (fun p => U p * dt ψ p + F p * dx ψ p) Upper := fun hψ => by
      obtain ⟨i1, i2⟩ := pair_integrable mU hU.aestronglyMeasurable hF.aestronglyMeasurable bU bF
        (hψ.mono (subset_univ _))
      exact i1.add i2
    have split : pair Upper U F φ = pair Upper U F (fun p => (1 - β p) * φ p)
        + pair Upper U F (fun p => β p * φ p) := by
      rw [pair, pair, pair, ← integral_add (ii (t1.mono sdiff_subset)) (ii t2)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have d1 := (dβ p).differentiableAt
      have d2 : DifferentiableAt ℝ (fun p => 1 - β p) p := (differentiableAt_const _).sub d1
      have e : ∀ v, fderiv ℝ (fun p => 1 - β p) p v = -fderiv ℝ β p v := fun v => by
        rw [fderiv_const_sub]; rfl
      simp only [dt_mul d2 (dφ p), dx_mul d2 (dφ p), dt_mul d1 (dφ p), dx_mul d1 (dφ p)]
      simp only [dt, dx, e]; ring
    -- the size of the derivatives
    have size : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ∀ p, |fderiv ℝ (fun p => β p * φ p) p v| ≤ (A' + A * B') / δ := by
      intro v hv p
      have e : fderiv ℝ (fun p => β p * φ p) p v = β p * fderiv ℝ φ p v + fderiv ℝ β p v * φ p := by
        rw [fderiv_fun_mul (dβ p).differentiableAt (dφ p)]; simp [mul_comm]
      have a1 : |β p| ≤ 1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
      have a2 : |fderiv ℝ φ p v| ≤ A' := ((fderiv ℝ φ p).le_opNorm v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hA' p))
      have a3 : |fderiv ℝ β p v| ≤ B' / δ := by
        rw [(dβ p).fderiv]
        have := ((fderiv ℝ b (δ⁻¹ • (p - P))).le_opNorm v).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hB' _))
        rw [_root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hδ).le
      have a4 : A' ≤ A' / δ := by rw [le_div_iff₀ hδ]; exact mul_le_of_le_one_right A0' hδ1
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have b1 := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
      have b2 := mul_le_mul a3 (hA p) (norm_nonneg _) (div_nonneg B0' hδ.le)
      rw [Real.norm_eq_abs] at b2
      calc |β p| * |fderiv ℝ φ p v| + |fderiv ℝ β p v| * |φ p| ≤ A' / δ + B' / δ * A := by linarith
        _ = (A' + A * B') / δ := by ring
    have n2 : |pair Upper U F (fun p => β p * φ p)| ≤ 2 * C * (A' + A * B') * 16 * δ := by
      have zb : ∀ p ∉ Metric.closedBall P (2*δ), p ∉ tsupport fun p => β p * φ p := by
        intro p hp h'
        have sub : tsupport β ⊆ Metric.closedBall P (2*δ) := by
          refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
          by_contra hc
          refine hz (b.zero_of_le_dist ?_)
          have : 2 * δ < dist z P := not_le.mp hc
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← dist_eq_norm,
            le_inv_mul_iff₀ hδ]
          change δ * 2 ≤ _
          linarith
        exact hp (sub (tsupport_mul_subset_left h'))
      have S0 : 0 ≤ (A' + A * B') / δ := by positivity
      rw [pair, ← integral_indicator mU, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Metric.closedBall P (2*δ)) fun p hp => by
          by_cases hpU : p ∈ Upper
          · rw [indicator_of_mem hpU, dt_zero (zb p hp), dx_zero (zb p hp)]; ring
          · rw [indicator_of_notMem hpU]]
      have vol : volume.real (Metric.closedBall P (2*δ)) = 16 * δ^2 := by
        obtain ⟨x, t⟩ := P
        rw [← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
          Real.volume_real_closedBall (by positivity), Real.volume_real_closedBall (by positivity)]
        ring
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 2 * C * ((A' + A * B') / δ))
        (s := Metric.closedBall P (2*δ)) (f := Upper.indicator fun p =>
          U p * dt (fun p => β p * φ p) p + F p * dx (fun p => β p * φ p) p)
        (isCompact_closedBall _ _).measure_lt_top fun p _ => by
          by_cases hpU : p ∈ Upper
          · rw [indicator_of_mem hpU]
            have u1 := mul_le_mul (bU p hpU) (size (0, 1) (by simp [Prod.norm_def]) p) (abs_nonneg _) C0
            have u2 := mul_le_mul (bF p hpU) (size (1, 0) (by simp [Prod.norm_def]) p) (abs_nonneg _) C0
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            simp only [dt, dx]
            linarith
          · rw [indicator_of_notMem hpU, norm_zero]; positivity
      refine this.trans_eq ?_
      rw [vol]; field_simp
    rw [split]
    linarith [(abs_le.mp n2).1]
  -- `δ → 0`
  have lim : Tendsto (fun δ : ℝ => -(2 * C * (A' + A * B') * 16 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => -(2 * C * (A' + A * B') * 16 * δ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with δ h1 h2
  exact err δ h1 (le_of_lt h2)

/-- The distance to `k` and its flux are bounded. -/
lemma pulse_bound (k : ℝ) : ∃ C, (∀ p ∈ Upper, |(|pulse p - k|)| ≤ C) ∧
    ∀ p ∈ Upper, |q burgers (pulse p) k| ≤ C := by
  have c : Continuous fun a => q burgers a k :=
    (q_continuous burgers_smooth.continuous).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max (1 + |k|) C, fun p hp => ?_, fun p hp => (hC (pulse p) (pulse_mem p hp)).trans (le_max_right _ _)⟩
  rw [abs_abs]
  exact ((abs_sub _ _).trans (add_le_add (pulse_abs p hp) le_rfl)).trans (le_max_left _ _)

lemma pulse_flux_measurable (k : ℝ) : Measurable fun p => q burgers (pulse p) k := by
  have c : Continuous fun a => q burgers a k :=
    (q_continuous burgers_smooth.continuous).comp (continuous_id.prodMk continuous_const)
  exact c.measurable.comp pulse_measurable

/-- The distance to `k` and its flux pair with the test functions. -/
lemma pulse_pairs (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test univ φ) :
    IntegrableOn (fun p => |pulse p - k| * dt φ p + q burgers (pulse p) k * dx φ p) Upper := by
  obtain ⟨C, bU, bF⟩ := pulse_bound k
  obtain ⟨i1, i2⟩ := pair_integrable isOpen_Upper.measurableSet
    (pulse_measurable.sub_const k).norm.aestronglyMeasurable (pulse_flux_measurable k).aestronglyMeasurable bU bF hφ
  exact i1.add i2

/-- A test function whose support does not contain `(2,2)` is a finite sum of functions, each of which belongs
to one of the five sets. -/
lemma pulse_away (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test (Upper \ {((2:ℝ), (2:ℝ))}) φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |pulse p - k|) (fun p => q burgers (pulse p) k) φ := by
  rw [pair_restrict isOpen_Upper.measurableSet sdiff_subset hφ]
  refine local_global sets_open sets_cover (fun φ hφ => (pulse_pairs k hφ).mono_set sdiff_subset)
    (fun i φ hφ h0 => ?_) hφ h0
  rw [← pair_restrict isOpen_Upper.measurableSet sdiff_subset (hφ.mono inter_subset_right)]
  exact sets_entropy k i (hφ.mono inter_subset_left) h0

/-- The inequality for all test functions. -/
theorem pulse_ineq (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Test Upper φ) (h0 : ∀ p, 0 ≤ φ p) :
    0 ≤ pair Upper (fun p => |pulse p - k|) (fun p => q burgers (pulse p) k) φ := by
  obtain ⟨C, bU, bF⟩ := pulse_bound k
  exact remove_point (pulse_measurable.sub_const k).norm (pulse_flux_measurable k) bU bF ((2:ℝ), (2:ℝ))
    (fun φ hφ h0 => pulse_away k hφ h0) hφ h0

/-- `u(·,t)` differs from `u₀` only on `[0,t]` and `[1,1+t/2]`. -/
lemma pulse_initial {t x : ℝ} (ht : 0 < t) (h1 : x ∉ Icc 0 t) (h2 : x ∉ Icc 1 (1 + t/2)) :
    pulse (x, t) = pulse₀ x := by
  simp only [pulse, pulse₀]
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_right (fun h : 0 < x ∧ x ≤ t => h.1.not_ge hx),
      ite_eq_right (fun h : t < x ∧ x < 1 + t/2 => (ht.trans h.1).not_ge hx),
      ite_eq_right (fun h : 0 < x ∧ x < √(2*t) => h.1.not_ge hx),
      ite_eq_right (fun h : 0 < x ∧ x < 1 => h.1.not_ge hx), ite_self]
  · have hxt : t < x := not_le.mp fun h => h1 ⟨hx.le, h⟩
    rw [ite_eq_right (fun h : 0 < x ∧ x ≤ t => h.2.not_gt hxt)]
    rcases lt_or_ge x 1 with h | h
    · rw [ite_eq_left (show t ≤ 2 by linarith), ite_eq_left (show t < x ∧ x < 1 + t/2 from ⟨hxt, by linarith⟩),
        ite_eq_left (show 0 < x ∧ x < 1 from ⟨hx, h⟩)]
    · have h' : 1 + t/2 < x := not_le.mp fun h' => h2 ⟨h, h'⟩
      rw [ite_eq_right (fun g : t < x ∧ x < 1 + t/2 => g.2.not_gt h'),
        ite_eq_right (fun g : 0 < x ∧ x < √(2*t) => (g.2.trans_le (sqrt_le_line ht)).not_gt h'),
        ite_eq_right (fun g : 0 < x ∧ x < 1 => g.2.not_ge h), ite_self]

/-- Step 3. The function is an entropy solution. -/
theorem pulse_entropy : IsEntropySolution burgers pulse₀ pulse := by
  refine ⟨pulse_measurable, ⟨1, pulse_abs⟩, fun k φ hφ h0 => pulse_ineq k hφ h0, ?_⟩
  -- for `t → 0` the function differs from `u₀` only on a set of length at most `2t`
  refine initial_mean (B := 1 + 1) (c := 2) (fun t ht x =>
    (abs_sub _ _).trans (add_le_add (pulse_abs _ ht) (pulse₀_abs x))) fun t ht =>
    ⟨Icc 0 t ∪ Icc 1 (1 + t/2), measurableSet_Icc.union measurableSet_Icc, ?_, fun x hx =>
      pulse_initial ht (fun h => hx (.inl h)) fun h => hx (.inr h)⟩
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The least upper bound is `1` until the time `2`. -/
lemma largest_early {t : ℝ} (ht : 0 < t) (h2 : t ≤ 2) : IsLUB (range fun x => pulse (x, t)) 1 := by
  refine ⟨by rintro _ ⟨x, rfl⟩; exact (pulse_mem _ ht).2, fun b hb => ?_⟩
  refine (hb ⟨t, rfl⟩).trans' (le_of_eq ?_)
  simp only [pulse]
  rw [ite_eq_left h2, ite_eq_left (show 0 < t ∧ t ≤ t from ⟨ht, le_rfl⟩), div_self ht.ne']

/-- Afterwards it is `√(2/t)`; it is approached at the jump. -/
lemma largest_late {t : ℝ} (h2 : 2 < t) : IsLUB (range fun x => pulse (x, t)) √(2 / t) := by
  have ht : 0 < t := by linarith
  have S : 0 < √(2 * t) := Real.sqrt_pos.mpr (by positivity)
  have val : ∀ x, pulse (x, t) = if 0 < x ∧ x < √(2 * t) then x / t else 0 := fun x => by
    simp only [pulse]; rw [ite_eq_right h2.not_ge]
  rw [← (front ht).2.1]
  constructor
  · rintro _ ⟨x, rfl⟩
    simp only [val]
    split_ifs with h
    · exact div_le_div_of_nonneg_right h.2.le ht.le
    · exact (div_pos S ht).le
  · intro b hb
    rw [div_le_iff₀ ht]
    refine le_of_forall_lt fun x hx => ?_
    have hy : max x 0 < √(2 * t) := max_lt hx S
    obtain ⟨y, y1, y2⟩ := exists_between hy
    have h0 : 0 < y := (le_max_right _ _).trans_lt y1
    have := hb ⟨y, rfl⟩
    simp only [val] at this
    rw [ite_eq_left (show 0 < y ∧ y < √(2 * t) from ⟨h0, y2⟩), div_le_iff₀ ht] at this
    exact ((le_max_left _ _).trans_lt y1).trans_le this

/-- x.ana.conservation.pulse.solution. The function `pulse` is an entropy solution, every other one is equal
to it almost everywhere, the least upper bound of the values is `1` until the time `2` and `√(2/t)` afterwards, and it tends to
`0`. -/
theorem rectangular_pulse :
    IsEntropySolution burgers pulse₀ pulse ∧
    (∀ v, IsEntropySolution burgers pulse₀ v → v =ᵐ[volume.restrict Upper] pulse) ∧
    (∀ t, 0 < t → t ≤ 2 → IsLUB (range fun x => pulse (x, t)) 1) ∧
    (∀ t, 2 < t → IsLUB (range fun x => pulse (x, t)) √(2 / t)) ∧
    Tendsto (fun t : ℝ => √(2 / t)) atTop (𝓝 0) := by
  refine ⟨pulse_entropy, fun v hv => Kruzhkov.unique burgers_smooth pulse₀_measurable ⟨1, pulse₀_abs⟩ hv
    pulse_entropy, fun t => largest_early, fun t => largest_late, ?_⟩
  have := (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id
  have h := (Real.continuous_sqrt.tendsto 0).comp this
  rw [Real.sqrt_zero] at h
  exact h

end
end Arche.Lessons.ConservationLaws.Pulse
