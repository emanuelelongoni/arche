import Arche.Lessons.ElementaryPrimes.Remainder
import Arche.Lessons.ElementaryPrimes.Equivalents

/-! Selberg's elementary proof of the prime number theorem:
nt.analytic.prime-number-theorem.proof-elementary.

The input is the certificate `Remainder.remainder` of the three bounds for the remainder, the bound
`ψ(x) ≤ 5x`, and the passage from `ψ` to `ϑ` and `π` in `Equivalents.of_psi`. -/

namespace Arche.Lessons.ElementaryPrimes.PrimeNumberTheorem
open Filter Real MeasureTheory Set
open Arche.Lessons.ElementaryPrimes.SharedA
open scoped Topology Chebyshev

/-! ### Upper limits of bounded functions -/

section limsup
variable {f : ℝ → ℝ} (h0 : ∀ᶠ x in atTop, 0 ≤ f x) (h4 : ∀ᶠ x in atTop, f x ≤ 4)
include h0 h4

lemma limsup_nonneg : 0 ≤ limsup f atTop :=
  le_limsup_of_frequently_le h0.frequently (isBoundedUnder_of_eventually_le h4)

omit h4 in
lemma limsup_le {c : ℝ} (h : ∀ᶠ x in atTop, f x ≤ c) : limsup f atTop ≤ c :=
  limsup_le_of_le (isBoundedUnder_of_eventually_ge h0).isCoboundedUnder_le h

omit h0 in
lemma eventually_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in atTop, f x ≤ limsup f atTop + ε :=
  (eventually_lt_of_limsup_lt (by linarith : limsup f atTop < limsup f atTop + ε)
    (isBoundedUnder_of_eventually_le h4)).mono fun _ h => h.le

end limsup

/-! ### The integral of the absolute value -/

/-- The integral `W(ζ)` of `|V|` from `0` to `ζ`. -/
noncomputable def W (ζ : ℝ) : ℝ := ∫ η in (0 : ℝ)..ζ, |V η|

lemma W_sub (a b : ℝ) : W b - W a = ∫ η in a..b, |V η| :=
  intervalIntegral.integral_interval_sub_left (abs_V_integrable 0 b) (abs_V_integrable 0 a)

lemma W_mono : Monotone W := fun a b h => by
  have : 0 ≤ ∫ η in a..b, |V η| := intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _
  linarith [W_sub a b]

lemma W_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ W a :=
  intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _

lemma integral_le {a b c : ℝ} (h : a ≤ b) (H : ∀ x ∈ Icc a b, |V x| ≤ c) :
    ∫ η in a..b, |V η| ≤ c * (b - a) := by
  calc _ ≤ ∫ _ in a..b, c :=
        intervalIntegral.integral_mono_on h (abs_V_integrable a b) (by simp) H
    _ = _ := by simp [mul_comm]

lemma W_upper {a : ℝ} (h : 0 ≤ a) : W a ≤ 4 * a := by
  have := integral_le h fun x hx => abs_V_le hx.1
  rw [sub_zero] at this
  exact this

/-- `V` is continuous from the right. -/
lemma V_right (ξ : ℝ) : ContinuousWithinAt V (Ici ξ) ξ := by
  have e : (fun η => ψ (exp η)) =ᶠ[𝓝[≥] ξ] fun _ => ψ (exp ξ) := by
    have t : Tendsto exp (𝓝[≥] ξ) (𝓝 (exp ξ)) := continuous_exp.continuousAt.mono_left inf_le_left
    filter_upwards [t.eventually (gt_mem_nhds (Nat.lt_floor_add_one (exp ξ))),
      self_mem_nhdsWithin] with η h₁ h₂
    have : ⌊exp η⌋₊ = ⌊exp ξ⌋₊ := by
      refine le_antisymm (Nat.lt_succ_iff.mp ?_) (Nat.floor_le_floor (exp_le_exp.mpr h₂))
      exact (Nat.floor_lt (exp_pos η).le).mpr (by push_cast; exact h₁)
    rw [Chebyshev.psi_eq_psi_coe_floor, this, ← Chebyshev.psi_eq_psi_coe_floor]
  have c : ContinuousWithinAt (fun η => ψ (exp η)) (Ici ξ) ξ :=
    continuousWithinAt_const.congr_of_eventuallyEq e rfl
  have d : Continuous fun η : ℝ => exp (-η) := by fun_prop
  exact (d.continuousWithinAt.mul c).sub continuousWithinAt_const

/-- The order of integration on a triangle, by the right derivative of the difference. -/
lemma triangle {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η| = ∫ ζ in (0 : ℝ)..ξ, W ζ := by
  have iv := abs_V_integrable
  have iw : ∀ a b, IntervalIntegrable (fun η => η * |V η|) volume a b := fun a b =>
    (iv a b).continuousOn_mul continuousOn_id
  have cW : Continuous W := intervalIntegral.continuous_primitive iv 0
  have cU : Continuous fun ζ => ∫ η in (0 : ℝ)..ζ, η * |V η| :=
    intervalIntegral.continuous_primitive iw 0
  have cI : Continuous fun ζ => ∫ η in (0 : ℝ)..ζ, W η :=
    intervalIntegral.continuous_primitive (fun a b => cW.intervalIntegrable a b) 0
  let Φ : ℝ → ℝ := fun ζ =>
    (ζ * W ζ - ∫ η in (0 : ℝ)..ζ, η * |V η|) - ∫ η in (0 : ℝ)..ζ, W η
  have zero : Φ ξ = Φ 0 := by
    refine constant_of_has_deriv_right_zero (((continuous_id.mul cW).sub cU).sub cI).continuousOn
      (fun ζ _ => ?_) ξ ⟨hξ, le_rfl⟩
    have r : ContinuousWithinAt (fun η => |V η|) (Ioi ζ) ζ :=
      ((V_right ζ).mono Ioi_subset_Ici_self).abs
    have m₁ : StronglyMeasurableAtFilter (fun η => |V η|) (𝓝[>] ζ) volume :=
      ⟨Ioc ζ (ζ + 1), Ioc_mem_nhdsGT (by linarith), (iv ζ (ζ + 1)).1.aestronglyMeasurable⟩
    have m₂ : StronglyMeasurableAtFilter (fun η => η * |V η|) (𝓝[>] ζ) volume :=
      ⟨Ioc ζ (ζ + 1), Ioc_mem_nhdsGT (by linarith), (iw ζ (ζ + 1)).1.aestronglyMeasurable⟩
    have dW : HasDerivWithinAt W |V ζ| (Ici ζ) ζ :=
      intervalIntegral.integral_hasDerivWithinAt_right (iv 0 ζ) m₁ r
    have dU : HasDerivWithinAt (fun ζ => ∫ η in (0 : ℝ)..ζ, η * |V η|) (ζ * |V ζ|) (Ici ζ) ζ :=
      intervalIntegral.integral_hasDerivWithinAt_right (iw 0 ζ) m₂
        (continuousWithinAt_id.mul r)
    have dI : HasDerivWithinAt (fun ζ => ∫ η in (0 : ℝ)..ζ, W η) (W ζ) (Ici ζ) ζ :=
      (intervalIntegral.integral_hasDerivAt_right (cW.intervalIntegrable 0 ζ)
        (cW.stronglyMeasurableAtFilter _ _) cW.continuousAt).hasDerivWithinAt
    have := (((hasDerivWithinAt_id ζ (Ici ζ)).mul dW).sub dU).sub dI
    convert this using 1
    simp
  have e : ∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η| = ξ * W ξ - ∫ η in (0 : ℝ)..ξ, η * |V η| := by
    rw [W, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((iv 0 ξ).const_mul ξ) (iw 0 ξ)]
    exact intervalIntegral.integral_congr fun η _ => by ring
  have z : Φ 0 = 0 := by simp [Φ]
  rw [z] at zero
  rw [e]
  exact sub_eq_zero.mp zero

/-- The average of `|V|` up to `ξ`. -/
noncomputable def avg (ξ : ℝ) : ℝ := 1 / ξ * ∫ η in (0 : ℝ)..ξ, |V η|

lemma avg_eq (ξ : ℝ) : avg ξ = W ξ / ξ := by unfold avg W; ring

noncomputable def α : ℝ := limsup (fun ξ => |V ξ|) atTop
noncomputable def β : ℝ := limsup avg atTop

lemma v0 : ∀ᶠ ξ in atTop, 0 ≤ |V ξ| := .of_forall fun _ => abs_nonneg _
lemma v4 : ∀ᶠ ξ in atTop, |V ξ| ≤ 4 := (eventually_ge_atTop 0).mono fun _ h => abs_V_le h
lemma avg0 : ∀ᶠ ξ in atTop, 0 ≤ avg ξ := (eventually_ge_atTop 0).mono fun ξ h => by
  rw [avg_eq]; exact div_nonneg (W_nonneg h) h
lemma avg4 : ∀ᶠ ξ in atTop, avg ξ ≤ 4 := (eventually_gt_atTop 0).mono fun ξ h => by
  rw [avg_eq, div_le_iff₀ h]; exact W_upper h.le

/-- Every multiple of `1/ξ` is eventually small. -/
lemma small (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ξ : ℝ in atTop, c / ξ ≤ ε :=
  ((tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hε)).mono fun _ h => h.le

/-- The three bounds, with a constant `K`. -/
structure Bounds (K : ℝ) : Prop where
  a : ∀ ξ : ℝ, 0 ≤ ξ →
    ξ ^ 2 * |V ξ| ≤ 2 * (∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η|) + K * (1 + ξ)
  b : ∀ ξ τ : ℝ, 0 < ξ → 0 ≤ τ → |V (ξ + τ)| ≤ |V ξ| + τ + K / ξ
  c : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |∫ η in a..b, V η| ≤ K

lemma Bounds.nonneg {K : ℝ} (h : Bounds K) : 0 ≤ K :=
  (abs_nonneg _).trans (h.c 0 0 le_rfl le_rfl)

/-- Step 1. The greatest values are at most the averages. -/
lemma step1 {K : ℝ} (hK : Bounds K) : α ≤ β := by
  have β0 : 0 ≤ β := limsup_nonneg avg0 avg4
  have K0 := hK.nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- `W ζ ≤ (β + ε/2) ζ + c`
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((eventually_le avg4 (half_pos hε)).and (eventually_gt_atTop 0))
  have X0 : 0 < X := (hX X le_rfl).2
  set c := W X
  have c0 : 0 ≤ c := W_nonneg X0.le
  have bound : ∀ ζ : ℝ, 0 ≤ ζ → W ζ ≤ (β + ε / 2) * ζ + c := by
    intro ζ hζ
    rcases le_total ζ X with h | h
    · have := mul_nonneg (by linarith : 0 ≤ β + ε / 2) hζ
      linarith [W_mono h]
    · have := (hX ζ h).1
      rw [avg_eq, div_le_iff₀ (by linarith)] at this
      change W ζ ≤ (β + ε / 2) * ζ at this
      linarith
  have cW : Continuous W := intervalIntegral.continuous_primitive abs_V_integrable 0
  have dbl : ∀ ξ : ℝ, 0 ≤ ξ →
      2 * (∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η|) ≤ (β + ε / 2) * ξ ^ 2 + 2 * c * ξ := by
    intro ξ hξ
    rw [triangle hξ]
    have h : ∫ ζ in (0 : ℝ)..ξ, W ζ ≤ ∫ ζ in (0 : ℝ)..ξ, ((β + ε / 2) * ζ + c) :=
      intervalIntegral.integral_mono_on hξ (cW.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun ζ hζ => bound ζ hζ.1
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_const_mul, integral_id] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  refine limsup_le v0 ?_
  filter_upwards [eventually_ge_atTop 1, small (2 * c + 2 * K) (half_pos hε)] with ξ h1 hs
  have p : 0 < ξ := by linarith
  have h := (hK.a ξ p.le).trans (add_le_add_left (dbl ξ p.le) _)
  rw [div_le_iff₀ p] at hs
  refine le_of_mul_le_mul_left ?_ (pow_pos p 2)
  nlinarith

/-! ### Step 2 -/

lemma sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ exp x := by
  have h := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x / 2)
  have e : exp x = exp (x / 2) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  have : x ≤ exp (x / 2) := by nlinarith [sq_nonneg (x - 2)]
  exact pow_le_pow_left₀ hx this 2

lemma V_nonneg_iff {ξ : ℝ} : 0 ≤ V ξ ↔ exp ξ ≤ ψ (exp ξ) := by
  have h := R_exp ξ
  have p := exp_pos ξ
  unfold R at h
  rw [← mul_nonneg_iff_of_pos_left p, ← h, sub_nonneg]

lemma V_nonpos_iff {ξ : ℝ} : V ξ ≤ 0 ↔ ψ (exp ξ) ≤ exp ξ := by
  have h := R_exp ξ
  have p := exp_pos ξ
  unfold R at h
  constructor <;> intro k
  · linarith [mul_nonpos_of_nonneg_of_nonpos p.le k]
  · by_contra! q
    linarith [mul_pos p q]

/-- A jump of `ψ` at `y` is at most `log y`. -/
lemma jump {x y : ℝ} (hy : 1 ≤ y) (h : y - 1 < x) : ψ y ≤ ψ x + log y := by
  have ly := log_nonneg hy
  obtain ⟨n, hn⟩ : ∃ n, ⌊y⌋₊ = n + 1 :=
    ⟨⌊y⌋₊ - 1, by have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy); omega⟩
  have fy : ((n + 1 : ℕ) : ℝ) ≤ y := hn ▸ Nat.floor_le (by linarith)
  have nx : (n : ℝ) ≤ x := by push_cast at fy; linarith
  have a : ψ (n : ℝ) ≤ ψ x := Chebyshev.psi_mono nx
  have b : ψ y = ψ (n : ℝ) + ArithmeticFunction.vonMangoldt (n + 1) := by
    rw [Chebyshev.psi, Chebyshev.psi, hn, Nat.floor_natCast, Finset.sum_Ioc_succ_top (Nat.zero_le _)]
  have c : ArithmeticFunction.vonMangoldt (n + 1) ≤ log y :=
    ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log (by positivity) fy)
  linarith

/-- At the infimum of a set of points at which `V` has a strict sign, `V` has the weak sign. -/
lemma at_inf {S : Set ℝ} {x : ℝ} (hx : IsGLB S x) (ne : S.Nonempty) {P : Set ℝ}
    (cl : IsClosed P) (h : ∀ ξ ∈ S, V ξ ∈ P) : V x ∈ P := by
  have m : x ∈ closure S := hx.mem_closure ne
  have sub : S ⊆ Ici x := fun ξ hξ => hx.1 hξ
  exact cl.closure_subset_iff.mpr (image_subset_iff.mpr h)
    (((V_right x).mono sub).mem_closure_image m)

/-- Points below the infimum and close to it. -/
lemma below {s x : ℝ} (h : s < x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η, s ≤ η ∧ η < x ∧ exp x - δ < exp η := by
  have t : Tendsto exp (𝓝[<] x) (𝓝 (exp x)) := continuous_exp.continuousAt.mono_left inf_le_left
  obtain ⟨η, h₁, h₂, h₃⟩ := ((t.eventually (lt_mem_nhds (by linarith : exp x - δ < exp x))).and
    (Ico_mem_nhdsLT h)).exists
  exact ⟨η, h₂, h₃, h₁⟩

/-- Step 2. A change of sign gives a small value. -/
lemma step2 {a b : ℝ} (ha : 0 < a) (hp : ∃ ξ ∈ Icc a b, 0 < V ξ) (hn : ∃ ξ ∈ Icc a b, V ξ < 0) :
    ∃ ξ ∈ Icc a b, |V ξ| ≤ 1 / ξ := by
  obtain ⟨p, hp, Vp⟩ := hp
  obtain ⟨n, hn, Vn⟩ := hn
  have ne : p ≠ n := by rintro rfl; linarith
  rcases lt_or_gt_of_ne ne with h | h
  · -- from positive to negative: the value is zero
    set S := {ξ | ξ ∈ Icc p n ∧ V ξ < 0}
    have Sne : S.Nonempty := ⟨n, ⟨h.le, le_rfl⟩, Vn⟩
    have bd : BddBelow S := ⟨p, fun ξ hξ => hξ.1.1⟩
    have glb := isGLB_csInf Sne bd
    set x := sInf S
    have px : p ≤ x := le_csInf Sne fun ξ hξ => hξ.1.1
    have xn : x ≤ n := csInf_le bd ⟨⟨h.le, le_rfl⟩, Vn⟩
    have up : V x ≤ 0 := at_inf glb Sne isClosed_Iic fun ξ hξ => hξ.2.le
    have low : 0 ≤ V x := by
      rcases px.eq_or_lt with e | lt
      · rw [← e]; exact Vp.le
      rw [V_nonneg_iff]
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨η, h₁, h₂, h₃⟩ := below lt hδ
      have : 0 ≤ V η := by
        by_contra! neg
        exact absurd (csInf_le bd ⟨⟨h₁, h₂.le.trans xn⟩, neg⟩) (not_le.mpr h₂)
      have := V_nonneg_iff.mp this
      have := Chebyshev.psi_mono (exp_le_exp.mpr h₂.le)
      linarith
    refine ⟨x, ⟨hp.1.trans px, xn.trans hn.2⟩, ?_⟩
    rw [le_antisymm up low, abs_zero]
    have : 0 < x := by linarith [hp.1]
    positivity
  · -- from negative to positive: the value is at most the jump
    set S := {ξ | ξ ∈ Icc n p ∧ 0 < V ξ}
    have Sne : S.Nonempty := ⟨p, ⟨h.le, le_rfl⟩, Vp⟩
    have bd : BddBelow S := ⟨n, fun ξ hξ => hξ.1.1⟩
    have glb := isGLB_csInf Sne bd
    set x := sInf S
    have nx : n ≤ x := le_csInf Sne fun ξ hξ => hξ.1.1
    have xp : x ≤ p := csInf_le bd ⟨⟨h.le, le_rfl⟩, Vp⟩
    have low : 0 ≤ V x := at_inf glb Sne isClosed_Ici fun ξ hξ => hξ.2.le
    have x0 : 0 < x := by linarith [hn.1]
    have lt : n < x := by
      refine lt_of_le_of_ne nx fun e => ?_
      rw [← e] at low; linarith
    have up : ψ (exp x) ≤ exp x + x := by
      obtain ⟨η, h₁, h₂, h₃⟩ := below lt one_pos
      have : V η ≤ 0 := by
        by_contra! pos
        exact absurd (csInf_le bd ⟨⟨h₁, h₂.le.trans xp⟩, pos⟩) (not_le.mpr h₂)
      have := V_nonpos_iff.mp this
      have := exp_le_exp.mpr h₂.le
      have := jump (one_le_exp x0.le) h₃
      rw [log_exp] at this
      linarith
    refine ⟨x, ⟨hn.1.trans nx, xp.trans hp.2⟩, ?_⟩
    rw [abs_of_nonneg low, le_div_iff₀ x0]
    refine le_of_mul_le_mul_left ?_ (exp_pos x)
    have e := R_exp x
    unfold R at e
    have := sq_le_exp x0.le
    nlinarith

/-! ### Step 3 -/

/-- Step 3. The integral over a window of length `δ`. -/
lemma step3 {K : ℝ} (hK : Bounds K) (α0 : 0 < α) {δ : ℝ}
    (hδ : δ = (3 * α ^ 2 + 4 * K) / (2 * α)) :
    α < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in atTop,
      ∫ η in ζ..ζ + δ, |V η| ≤ α * δ - α ^ 2 / 2 + ε := by
  have K0 := hK.nonneg
  have e : α * δ = 3 / 2 * α ^ 2 + 2 * K := by rw [hδ]; field_simp; ring
  have lt : α < δ := by
    refine lt_of_mul_lt_mul_left ?_ α0.le
    nlinarith [pow_pos α0 2]
  refine ⟨lt, fun ε hε => ?_⟩
  have δ0 : 0 < δ := α0.trans lt
  set ε' := ε / (2 * δ) with hε'
  have ε0 : 0 < ε' := by positivity
  have εδ : ε' * δ = ε / 2 := by rw [hε']; field_simp
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp (eventually_le v4 ε0)
  change ∀ b ≥ Z, |V b| ≤ α + ε' at hZ
  filter_upwards [eventually_ge_atTop Z, eventually_gt_atTop 0,
    small ((K + 1) * α) (half_pos hε)] with ζ hζ ζ0 hs
  have far : ∀ a b, ζ ≤ a → a ≤ b → ∫ η in a..b, |V η| ≤ (α + ε') * (b - a) := fun a b ha h =>
    integral_le h fun x hx => hZ x (hζ.trans (ha.trans hx.1))
  have split : ∀ a b c, ∫ η in a..c, |V η| = (∫ η in a..b, |V η|) + ∫ η in b..c, |V η| :=
    fun a b c => (intervalIntegral.integral_add_adjacent_intervals
      (abs_V_integrable a b) (abs_V_integrable b c)).symm
  by_cases both : (∃ ξ ∈ Icc ζ (ζ + δ - α), 0 < V ξ) ∧ (∃ ξ ∈ Icc ζ (ζ + δ - α), V ξ < 0)
  · -- both signs occur
    obtain ⟨x, ⟨x₁, x₂⟩, hx⟩ := step2 ζ0 both.1 both.2
    have x0 : 0 < x := by linarith
    have near : ∫ η in x..x + α, |V η| ≤ α ^ 2 / 2 + (K + 1) * α / ζ := by
      calc _ ≤ ∫ η in x..x + α, ((η - x) + (K + 1) / ζ) := by
            refine intervalIntegral.integral_mono_on (by linarith) (abs_V_integrable _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun η hη => ?_
            have h := hK.b x (η - x) x0 (by linarith [hη.1])
            rw [add_sub_cancel] at h
            have q : (K + 1) / x ≤ (K + 1) / ζ :=
              div_le_div_of_nonneg_left (by linarith) ζ0 x₁
            rw [add_div] at q
            linarith
        _ = _ := by
            rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
              (by simp), intervalIntegral.integral_comp_sub_right (fun y => y) x, integral_id]
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
    have f₁ := far ζ x le_rfl x₁
    have f₂ := far (x + α) (ζ + δ) (by linarith) (by linarith)
    rw [split ζ x (ζ + δ), split x (x + α) (ζ + δ)]
    have : ε' * (δ - α) ≤ ε / 2 := by nlinarith
    nlinarith
  · -- `V` keeps its sign on the window
    have J : ζ ≤ ζ + δ - α := by linarith
    have one : ∫ η in ζ..ζ + δ - α, |V η| ≤ K := by
      have c := hK.c ζ (ζ + δ - α) ζ0.le J
      rcases not_and_or.mp both with h | h
      · push Not at h
        have : ∫ η in ζ..ζ + δ - α, |V η| = -∫ η in ζ..ζ + δ - α, V η := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun η hη => ?_
          rw [uIcc_of_le J] at hη
          exact abs_of_nonpos (h η hη)
        rw [this]; exact (neg_le_abs _).trans c
      · push Not at h
        have : ∫ η in ζ..ζ + δ - α, |V η| = ∫ η in ζ..ζ + δ - α, V η := by
          refine intervalIntegral.integral_congr fun η hη => ?_
          rw [uIcc_of_le J] at hη
          exact abs_of_nonneg (h η hη)
        rw [this]; exact (le_abs_self _).trans c
    have f := far (ζ + δ - α) (ζ + δ) J (by linarith)
    rw [split ζ (ζ + δ - α) (ζ + δ)]
    have : ε' * α ≤ ε / 2 := by nlinarith
    nlinarith

/-! ### Step 4 -/

/-- Divide a long interval into windows of length `δ` and a rest. -/
lemma windows {δ m : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m)
    (h : ∀ᶠ ζ in atTop, ∫ η in ζ..ζ + δ, |V η| ≤ m) : β ≤ m / δ := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp h
  have chain : ∀ k : ℕ, W (Z + k * δ) ≤ W Z + k * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have s := hZ (Z + k * δ) (by have := mul_nonneg (k.cast_nonneg (α := ℝ)) hδ.le; linarith)
      rw [← W_sub] at s
      have e : Z + ((k + 1 : ℕ) : ℝ) * δ = Z + k * δ + δ := by push_cast; ring
      rw [e]; push_cast; linarith
  refine le_of_forall_pos_le_add fun ε hε => limsup_le avg0 ?_
  set C := |W Z| + |m / δ * Z| + m
  filter_upwards [eventually_ge_atTop Z, eventually_gt_atTop 0, small C hε] with ξ h₁ h₂ h₃
  have q0 : 0 ≤ (ξ - Z) / δ := div_nonneg (by linarith) hδ.le
  have fl := Nat.floor_le q0
  have lt := Nat.lt_floor_add_one ((ξ - Z) / δ)
  set k := ⌊(ξ - Z) / δ⌋₊
  have le : ξ ≤ Z + ((k + 1 : ℕ) : ℝ) * δ := by
    rw [div_lt_iff₀ hδ] at lt; push_cast; linarith
  have w := (W_mono le).trans (chain (k + 1))
  have b : (k : ℝ) * m ≤ m / δ * ξ - m / δ * Z := by
    calc _ ≤ (ξ - Z) / δ * m := mul_le_mul_of_nonneg_right fl hm
      _ = _ := by ring
  rw [div_le_iff₀ h₂] at h₃
  rw [avg_eq, div_le_iff₀ h₂]
  push_cast at w
  have := le_abs_self (W Z)
  have := neg_abs_le (m / δ * Z)
  simp only [C] at h₃
  linarith

/-- Step 4, first part: the upper limit is zero. -/
lemma alpha_zero : α = 0 := by
  obtain ⟨K, hK⟩ := Remainder.remainder
  have B : Bounds K := ⟨hK.1, hK.2.1, hK.2.2⟩
  have nn : 0 ≤ α := limsup_nonneg v0 v4
  by_contra ne
  have α0 : 0 < α := lt_of_le_of_ne nn (Ne.symm ne)
  obtain ⟨lt, h⟩ := step3 B α0 rfl
  set δ := (3 * α ^ 2 + 4 * K) / (2 * α)
  have δ0 : 0 < δ := α0.trans lt
  have sq := pow_pos α0 2
  have w := windows δ0 (by nlinarith) (h (α ^ 2 / 4) (by linarith))
  have s := (step1 B).trans w
  rw [le_div_iff₀ δ0] at s
  linarith

/-- Step 4: the relative remainder tends to zero. -/
lemma V_tendsto : Tendsto V atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_le v4 (half_pos hε)] with ξ h
  change |V ξ| ≤ α + ε / 2 at h
  rw [alpha_zero] at h
  simp only [Function.comp, dist_zero_right, norm_eq_abs, abs_abs]
  linarith

/-- `ψ(x)/x → 1`. -/
theorem psi_tendsto : Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1) := by
  have h := (V_tendsto.comp tendsto_log_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp, V, exp_neg, exp_log hx]
  ring

/-- nt.analytic.prime-number-theorem.proof-elementary. The prime number theorem in both forms,
with `π(x)` the number of primes up to `x` and `ϑ(x)` the sum of their logarithms. -/
theorem primeNumberTheorem :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => 1 / x * ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, log (p : ℝ)) atTop
      (𝓝 1) := by
  obtain ⟨t, p⟩ := Equivalents.of_psi psi_tendsto
  exact ⟨p, t.congr fun x => by rw [Chebyshev.theta]; ring⟩

end Arche.Lessons.ElementaryPrimes.PrimeNumberTheorem
