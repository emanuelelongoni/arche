import Mathlib
import Arche.Lessons.ComplexAnalysis.Analytic

/-! The class `S` of normalised injective functions on the unit disc, its coefficients,
and the Koebe function with its rotations. -/

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Univalent.Defs

open Arche.Lessons.ComplexAnalysis

/-- The open unit disc. -/
abbrev D : Set ℂ := ball (0 : ℂ) 1

/-- ana.univalent.schlicht. The class `S`. -/
structure S (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f D
  inj : InjOn f D
  zero : f 0 = 0
  one : deriv f 0 = 1

/-- The coefficients of the power series around `0`. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

variable {f g : ℂ → ℂ} {z w c : ℂ} {b : ℕ → ℂ}

lemma mem_D : z ∈ D ↔ ‖z‖ < 1 := by simp [D]
lemma zero_mem : (0 : ℂ) ∈ D := by simp [D]
lemma open_D : IsOpen D := isOpen_ball
lemma nhds_D (hz : z ∈ D) : D ∈ 𝓝 z := open_D.mem_nhds hz

/-- The power series converges on the whole disc. -/
lemma hasSum (d : DifferentiableOn ℂ f D) (hz : z ∈ D) :
    HasSum (fun n => coeff f n * z^n) (f z) := by
  simpa [Analytic.taylor, coeff] using Analytic.wholeDisc open_D d subset_rfl z hz

lemma hasSum_deriv (d : DifferentiableOn ℂ f D) (hz : z ∈ D) :
    HasSum (fun n => coeff f n * (n * z^(n-1))) (deriv f z) := by
  have := (PowerSeries.onDomain (Analytic.roomBall 0 1) zero_mem
    (Analytic.wholeDisc open_D d subset_rfl)).1 z hz |>.1
  refine this.congr_fun fun n => ?_
  simp [Analytic.taylor, coeff, PowerSeries.term]

/-- Uniqueness of coefficients: any series that represents `f` near `0` has them. -/
lemma coeff_unique {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => b n * z^n) (f z)) (n : ℕ) :
    coeff f n = b n := by
  have E : PowerSeries.Expansion (ball (0:ℂ) r) 0 b f := fun z hz => by simpa using h z hz
  exact ((PowerSeries.onDomain (Analytic.roomBall 0 r) (mem_ball_self hr) E).2 n).2.symm

lemma coeff_congr (h : EqOn f g D) : coeff f = coeff g := by
  funext n
  have : f =ᶠ[𝓝 0] g := h.eventuallyEq_of_mem (nhds_D zero_mem)
  simp [coeff, this.iteratedDeriv_eq]

lemma coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]
lemma coeff_one (f : ℂ → ℂ) : coeff f 1 = deriv f 0 := by simp [coeff]
lemma coeff_two (f : ℂ → ℂ) : coeff f 2 = deriv (deriv f) 0 / 2 := by
  simp [coeff, iteratedDeriv_succ, iteratedDeriv_zero]

lemma S.coeff_zero (h : S f) : coeff f 0 = 0 := (Defs.coeff_zero f).trans h.zero
lemma S.coeff_one (h : S f) : coeff f 1 = 1 := (Defs.coeff_one f).trans h.one

lemma S.congr (h : S f) (e : EqOn f g D) : S g := by
  have ev : f =ᶠ[𝓝 0] g := e.eventuallyEq_of_mem (nhds_D zero_mem)
  exact ⟨h.diff.congr fun z hz => (e hz).symm, h.inj.congr e,
    (e zero_mem).symm.trans h.zero, ev.deriv_eq.symm.trans h.one⟩

lemma S.ne_zero (h : S f) (hz : z ∈ D) (nz : z ≠ 0) : f z ≠ 0 := fun e =>
  nz (h.inj hz zero_mem (e.trans h.zero.symm))

/-- Division by `z` shifts the coefficients. -/
lemma quotient (d : DifferentiableOn ℂ f D) : ∃ q : ℂ → ℂ, DifferentiableOn ℂ q D ∧
    (∀ z, f z = f 0 + z * q z) ∧ q 0 = deriv f 0 ∧ ∀ n, coeff q n = coeff f (n+1) := by
  have dq : DifferentiableOn ℂ (dslope f 0) D := fun z hz =>
    ((d.analyticAt (nhds_D hz)).dslope 0).differentiableAt.differentiableWithinAt
  have fact (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
    have := sub_smul_dslope f 0 z
    simp only [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  refine ⟨dslope f 0, dq, fact, dslope_same _ _, fun n => ?_⟩
  have H : ∀ z ∈ ball (0:ℂ) 1, HasSum
      (fun n => (if n = 0 then f 0 else coeff (dslope f 0) (n-1)) * z^n) (f z) := by
    intro z hz
    have := (hasSum dq hz).mul_left z
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ite_true, pow_zero, mul_one]
    rw [fact z, add_sub_cancel_left]
    refine this.congr_fun fun n => ?_
    simp [pow_succ]; ring
  simpa using (coeff_unique one_pos H (n+1)).symm

/-- The form `f z = z + z² h z` with `h 0 = a₂` of a function in `S`. -/
lemma S.expand (h : S f) : ∃ q : ℂ → ℂ, DifferentiableOn ℂ q D ∧
    (∀ z, f z = z + z^2 * q z) ∧ q 0 = coeff f 2 := by
  obtain ⟨p, dp, ep, p0, cp⟩ := quotient h.diff
  obtain ⟨q, dq, eq, q0, cq⟩ := quotient dp
  refine ⟨q, dq, fun z => ?_, ?_⟩
  · rw [ep z, eq z, p0, h.one, h.zero]; ring
  · rw [q0, ← Defs.coeff_one, cp]

/-- Reading off the second coefficient. -/
lemma coeff_two_of (d : DifferentiableOn ℂ f D) {q : ℂ → ℂ} (cq : ContinuousAt q 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), f z = z + z^2 * q z) :
    f 0 = 0 ∧ deriv f 0 = 1 ∧ coeff f 2 = q 0 := by
  have f0 : f 0 = 0 := by simpa using h.self_of_nhds
  obtain ⟨p, dp, ep, p0, cp⟩ := quotient d
  obtain ⟨r, dr, er, r0, cr⟩ := quotient dp
  have np : ∀ᶠ z in 𝓝[≠] (0:ℂ), p z = 1 + z * q z := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz nz
    apply mul_left_cancel₀ (show z ≠ 0 from nz)
    rw [ep z, f0] at hz
    linear_combination hz
  have lim {u v : ℂ → ℂ} (cu : ContinuousAt u 0) (cv : ContinuousAt v 0)
      (e : ∀ᶠ z in 𝓝[≠] (0:ℂ), u z = v z) : u 0 = v 0 :=
    tendsto_nhds_unique (cu.tendsto.mono_left nhdsWithin_le_nhds)
      ((cv.tendsto.mono_left nhdsWithin_le_nhds).congr' (e.mono fun _ h => h.symm))
  have p1 : p 0 = 1 := by
    simpa using lim (dp.differentiableAt (nhds_D zero_mem)).continuousAt
      (continuousAt_const.add (continuousAt_id.mul cq)) np
  refine ⟨f0, p0.symm.trans p1, ?_⟩
  have := lim (dr.differentiableAt (nhds_D zero_mem)).continuousAt cq (by
    filter_upwards [np, self_mem_nhdsWithin] with z hz nz
    apply mul_left_cancel₀ (show z ≠ 0 from nz)
    rw [er z, p1] at hz
    linear_combination hz)
  rw [← this, r0, ← coeff_one, cp]

/-! ### The Koebe function -/

/-- The Koebe function. -/
def koebe (z : ℂ) : ℂ := z / (1 - z)^2

/-- The rotations `k_c` of the Koebe function (for `|c| = 1`). -/
def rot (c z : ℂ) : ℂ := z / (1 - c * z)^2

lemma koebe_eq : koebe = rot 1 := by funext z; simp [koebe, rot]

lemma conj_mul_self (hc : ‖c‖ = 1) : conj c * c = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp

/-- `k_c(z) = c̄ k(cz)`. -/
lemma rot_eq (hc : ‖c‖ = 1) (z : ℂ) : rot c z = conj c * koebe (c * z) := by
  have := conj_mul_self hc
  simp only [rot, koebe]
  rw [← mul_div_assoc, ← mul_assoc, this, one_mul]

lemma den_ne (hc : ‖c‖ ≤ 1) (hz : z ∈ D) : 1 - c * z ≠ 0 := by
  intro e
  have h : ‖c * z‖ = 1 := by rw [← sub_eq_zero.mp e, norm_one]
  rw [norm_mul] at h
  nlinarith [mem_D.mp hz, norm_nonneg z, norm_nonneg c]

lemma rot_diff (hc : ‖c‖ ≤ 1) : DifferentiableOn ℂ (rot c) D := by
  intro z hz
  have ne : (1 - c * z)^2 ≠ 0 := pow_ne_zero 2 (den_ne hc hz)
  have h : DifferentiableAt ℂ (fun z => (1 - c * z)^2) z := by fun_prop
  exact (differentiableAt_fun_id.fun_div h ne).differentiableWithinAt

lemma mul_mem_D (hc : ‖c‖ ≤ 1) (hz : z ∈ D) : c * z ∈ D := by
  rw [mem_D, norm_mul]
  nlinarith [mem_D.mp hz, norm_nonneg z, norm_nonneg c]

/-- `k_c` is injective: `k_c z = k_c w` gives `(z-w)(1-c²zw) = 0`. -/
lemma rot_inj (hc : ‖c‖ ≤ 1) : InjOn (rot c) D := by
  intro z hz w hw e
  have h1 := den_ne hc hz
  have h2 := den_ne hc hw
  have h3 := den_ne (z := c * (z * w)) hc (mul_mem_D hc (mul_mem_D (mem_D.mp hz).le hw))
  simp only [rot] at e
  rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)] at e
  have : (z - w) * (1 - c * (c * (z * w))) = 0 := by linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h3)

lemma rot_coeff_aux (hc : ‖c‖ ≤ 1) (z) (hz : z ∈ ball (0:ℂ) 1) :
    HasSum (fun n : ℕ => (n * c^(n-1)) * z^n) (rot c z) := by
  rcases eq_or_ne c 0 with rfl | c0
  · have : HasSum (fun n : ℕ => ((n:ℂ) * 0^(n-1)) * z^n) (((1:ℕ):ℂ) * 0^(1-1) * z^1) :=
      hasSum_single 1 fun n hn => by
        rcases n with _ | _ | n
        · simp
        · exact absurd rfl hn
        · simp
    simpa [rot] using this
  · have h := (hasSum_coe_mul_geometric_of_norm_lt_one
      (mem_D.mp (mul_mem_D hc hz))).mul_left c⁻¹
    have e : c⁻¹ * (c * z / (1 - c * z)^2) = rot c z := by
      simp only [rot]; field_simp
    rw [e] at h
    refine h.congr_fun fun n => ?_
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, mul_pow, pow_succ]; field_simp

lemma rot_coeff (hc : ‖c‖ ≤ 1) (n : ℕ) : coeff (rot c) n = n * c^(n-1) :=
  coeff_unique one_pos (rot_coeff_aux hc) n

lemma rot_mem (hc : ‖c‖ ≤ 1) : S (rot c) := by
  refine ⟨rot_diff hc, rot_inj hc, by simp [rot], ?_⟩
  rw [← coeff_one, rot_coeff hc]; simp

lemma koebe_mem : S koebe := koebe_eq ▸ rot_mem (by simp)
lemma koebe_coeff (n : ℕ) : coeff koebe n = n := by
  rw [koebe_eq, rot_coeff (by simp)]; simp

/-- `k = ((1+z)/(1-z))²/4 - 1/4`. -/
lemma koebe_square (hz : z ∈ D) : koebe z = ((1+z)/(1-z))^2/4 - 1/4 := by
  have : 1 - z ≠ 0 := by simpa using den_ne (c := 1) (by simp) hz
  simp only [koebe]
  field_simp
  ring

lemma cayley_re (hz : z ∈ D) : 0 < ((1+z)/(1-z)).re := by
  have ne : 1 - z ≠ 0 := by simpa using den_ne (c := 1) (by simp) hz
  have hp := Complex.normSq_pos.mpr ne
  have hn : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [mem_D.mp hz, norm_nonneg z]
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hp
  rw [Complex.normSq_apply] at hn
  simp only [add_re, sub_re, add_im, sub_im, one_re, one_im]
  nlinarith

/-- The image of the Koebe function: the plane without the half-line `(-∞,-1/4]`. -/
lemma koebe_image : koebe '' D = {w : ℂ | ¬ ∃ t : ℝ, t ≤ -(1/4) ∧ w = t} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩ ⟨t, ht, e⟩
    have hp := cayley_re hz
    rw [koebe_square hz] at e
    set s := (1+z)/(1-z)
    have e' : s^2 = ((4*t+1 : ℝ) : ℂ) := by push_cast; linear_combination 4 * e
    have re := congrArg Complex.re e'
    have im := congrArg Complex.im e'
    simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at re im
    have : s.im = 0 := by nlinarith [mul_eq_zero.mp (show s.re * s.im = 0 by linarith) |>.resolve_left hp.ne']
    rw [this] at re
    nlinarith
  · intro h
    obtain ⟨s, hs, pos⟩ : ∃ s : ℂ, s^2 = 4*w+1 ∧ 0 < s.re := by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (4*w+1) two_pos
      rcases lt_trichotomy s.re 0 with n | n | n
      · exact ⟨-s, by rw [neg_sq, hs], by simpa using n⟩
      · refine absurd ⟨(-(s.im^2)-1)/4, by nlinarith [sq_nonneg s.im], ?_⟩ h
        have : s = s.im * I := by apply Complex.ext <;> simp [n]
        rw [this, mul_pow, I_sq] at hs
        push_cast
        linear_combination -hs/4
      · exact ⟨s, hs, n⟩
    have ne : s + 1 ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this; linarith
    have hz : (s-1)/(s+1) ∈ D := by
      rw [mem_D, norm_div, div_lt_one (norm_pos_iff.mpr ne)]
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [add_re, sub_re, add_im, sub_im, one_re, one_im]
      nlinarith
    refine ⟨_, hz, ?_⟩
    simp only [koebe]
    have : 1 - (s-1)/(s+1) = 2/(s+1) := by field_simp; ring
    rw [this]
    field_simp
    linear_combination hs

/-- The rotated image: `k_c` omits exactly the half-line `{c̄ t : t ≤ -1/4}`. -/
lemma rot_image (hc : ‖c‖ = 1) :
    rot c '' D = {w : ℂ | ¬ ∃ t : ℝ, t ≤ -(1/4) ∧ w = conj c * t} := by
  have cc := conj_mul_self hc
  have key (w : ℂ) : w ∈ rot c '' D ↔ c * w ∈ koebe '' D := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨c*z, mul_mem_D hc.le hz, ?_⟩
      rw [rot_eq hc]; linear_combination (-koebe (c*z)) * cc
    · rintro ⟨z, hz, e⟩
      refine ⟨conj c * z, mul_mem_D (by simp [hc]) hz, ?_⟩
      rw [rot_eq hc, show c * (conj c * z) = z by linear_combination z * cc, e]
      linear_combination w * cc
  ext w
  rw [key, koebe_image]
  simp only [mem_ofPred_eq, not_iff_not]
  refine exists_congr fun t => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
  · linear_combination conj c * e - w * cc
  · rw [e]; linear_combination t * cc

lemma rot_omits (hc : ‖c‖ = 1) (hz : z ∈ D) : rot c z ≠ -(conj c)/4 := by
  intro e
  have : rot c z ∈ rot c '' D := mem_image_of_mem _ hz
  rw [rot_image hc] at this
  exact this ⟨-(1/4), le_rfl, by rw [e]; push_cast; ring⟩

lemma koebe_omits (hz : z ∈ D) : koebe z ≠ -(1/4) := by
  have := rot_omits (c := 1) (by simp) hz
  rw [← koebe_eq] at this
  simpa [neg_div] using this

end Arche.Lessons.Univalent.Defs
