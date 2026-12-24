import Arche.Lessons.Univalent.Quarter

/-! ana.univalent.distortion: growth and distortion. -/

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Univalent.Distortion

open Arche.Lessons.Univalent.Defs Arche.Lessons.Univalent.Operations

variable {f : ℂ → ℂ} {z c : ℂ} {r : ℝ}

/-- Step 1, part (a). The bound `2` for the second coefficient of the function moved to `z`. -/
lemma second (h : S f) (hz : z ∈ D) :
    ‖z * deriv (deriv f) z / deriv f z - ((2 * ‖z‖^2 / (1 - ‖z‖^2) : ℝ) : ℂ)‖ ≤
      4 * ‖z‖ / (1 - ‖z‖^2) := by
  obtain ⟨m, e⟩ := recentre h hz
  have b := (Bieberbach.bieberbachTwo m).1
  have pos : 0 < 1 - ‖z‖^2 := by nlinarith [mem_D.mp hz, norm_nonneg z]
  have ne : (1 : ℂ) - ‖z‖^2 ≠ 0 := one_sub_ne hz
  rw [e, norm_mul] at b
  have b' : ‖(1 - (‖z‖:ℂ)^2) * (deriv (deriv f) z / deriv f z) - 2 * conj z‖ ≤ 4 := by
    norm_num at b; linarith
  have zz : z * conj z = (‖z‖:ℂ)^2 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  have key : z * deriv (deriv f) z / deriv f z - ((2 * ‖z‖^2 / (1 - ‖z‖^2) : ℝ) : ℂ) =
      z / ((1 - ‖z‖^2 : ℝ) : ℂ) *
        ((1 - (‖z‖:ℂ)^2) * (deriv (deriv f) z / deriv f z) - 2 * conj z) := by
    push_cast
    rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ ne,
      show z / (1 - (‖z‖:ℂ)^2) * (2 * conj z) = 2 * (z * conj z) / (1 - (‖z‖:ℂ)^2) by ring, zz]
    ring
  rw [key, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg pos.le]
  calc _ ≤ ‖z‖ / (1 - ‖z‖^2) * 4 := by gcongr
    _ = _ := by ring

/-- The derivative of `ln |F|` along a real parameter. -/
lemma log_norm {F : ℝ → ℂ} {F' : ℂ} {t : ℝ} (h : HasDerivAt F F' t) (ne : F t ≠ 0) :
    HasDerivAt (fun t => Real.log ‖F t‖) (F' / F t).re t := by
  have H := (h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))).div_const 2
  have e : (fun t => Real.log (‖F t‖^2) / 2) = fun t => Real.log ‖F t‖ := by
    funext t; rw [Real.log_pow]; push_cast; ring
  rw [e] at H
  convert H using 1
  rw [Complex.inner, div_re, ← normSq_eq_norm_sq]
  simp only [mul_re, conj_re, conj_im]
  ring

/-- The derivative of `|F|`. -/
lemma norm_deriv {F : ℝ → ℂ} {F' : ℂ} {t : ℝ} (h : HasDerivAt F F' t) (ne : F t ≠ 0) :
    HasDerivAt (fun t => ‖F t‖) (‖F t‖ * (F' / F t).re) t := by
  have H := (log_norm h ne).exp
  rw [Real.exp_log (norm_pos_iff.mpr ne)] at H
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually_ne ne] with s hs
  rw [Real.exp_log (norm_pos_iff.mpr hs)]

lemma ray_mem (hc : ‖c‖ = 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : c * ρ ∈ D := by
  rw [mem_D, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1

lemma ray_deriv {g : ℂ → ℂ} (d : DifferentiableOn ℂ g D) (hc : ‖c‖ = 1) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (fun ρ : ℝ => g (c * ρ)) (deriv g (c * ρ) * c) ρ := by
  have H := (d.differentiableAt (nhds_D (ray_mem hc h0 h1))).hasDerivAt
  have K := ((hasDerivAt_id' (ρ:ℂ)).const_mul c)
  rw [mul_one] at K
  exact (H.comp (ρ:ℂ) K).comp_ofReal

/-- Step 2, part (b) along a radius. -/
lemma derivRay (h : S f) (hc : ‖c‖ = 1) (h0 : 0 ≤ r) (h1 : r < 1) :
    (1 - r) / (1 + r)^3 ≤ ‖deriv f (c * r)‖ ∧ ‖deriv f (c * r)‖ ≤ (1 + r) / (1 - r)^3 := by
  let u := fun ρ : ℝ => Real.log ‖deriv f (c * ρ)‖
  let up := fun ρ : ℝ => Real.log (1 + ρ) - 3 * Real.log (1 - ρ)
  let lo := fun ρ : ℝ => Real.log (1 - ρ) - 3 * Real.log (1 + ρ)
  have nz (ρ : ℝ) (p0 : 0 ≤ ρ) (p1 : ρ < 1) : deriv f (c * ρ) ≠ 0 :=
    deriv_ne h (ray_mem hc p0 p1)
  have du (ρ : ℝ) (p0 : 0 ≤ ρ) (p1 : ρ < 1) : HasDerivAt u
      (deriv (deriv f) (c * ρ) * c / deriv f (c * ρ)).re ρ :=
    log_norm (ray_deriv (h.diff.deriv open_D) hc p0 p1) (nz ρ p0 p1)
  have l1 (ρ : ℝ) (p0 : 0 ≤ ρ) : HasDerivAt (fun ρ : ℝ => Real.log (1 + ρ)) (1 / (1 + ρ)) ρ :=
    ((hasDerivAt_id' ρ).const_add 1).log (by positivity)
  have l2 (ρ : ℝ) (p1 : ρ < 1) : HasDerivAt (fun ρ : ℝ => Real.log (1 - ρ)) (-1 / (1 - ρ)) ρ :=
    ((hasDerivAt_id' ρ).const_sub 1).log (by linarith)
  have dup (ρ : ℝ) (p0 : 0 ≤ ρ) (p1 : ρ < 1) :
      HasDerivAt up ((2 * ρ + 4) / (1 - ρ^2)) ρ := by
    have H := (l1 ρ p0).fun_sub ((l2 ρ p1).const_mul 3)
    convert H using 1
    have a1 : 1 + ρ ≠ 0 := by positivity
    have a2 : 1 - ρ ≠ 0 := by linarith
    rw [show 1 - ρ^2 = (1+ρ)*(1-ρ) by ring]
    field_simp
    ring
  have dlo (ρ : ℝ) (p0 : 0 ≤ ρ) (p1 : ρ < 1) :
      HasDerivAt lo ((2 * ρ - 4) / (1 - ρ^2)) ρ := by
    have H := (l2 ρ p1).fun_sub ((l1 ρ p0).const_mul 3)
    convert H using 1
    have a1 : 1 + ρ ≠ 0 := by positivity
    have a2 : 1 - ρ ≠ 0 := by linarith
    rw [show 1 - ρ^2 = (1+ρ)*(1-ρ) by ring]
    field_simp
    ring
  -- the inequality between the derivatives, from part (a)
  have ineq (ρ : ℝ) (p0 : 0 < ρ) (p1 : ρ < 1) :
      (2 * ρ - 4) / (1 - ρ^2) ≤ (deriv (deriv f) (c * ρ) * c / deriv f (c * ρ)).re ∧
      (deriv (deriv f) (c * ρ) * c / deriv f (c * ρ)).re ≤ (2 * ρ + 4) / (1 - ρ^2) := by
    have A := second h (ray_mem hc p0.le p1)
    have n : ‖c * (ρ:ℂ)‖ = ρ := by
      rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_of_nonneg p0.le]
    rw [n] at A
    have B := abs_le.mp ((abs_re_le_norm _).trans A)
    rw [sub_re, ofReal_re, show c * (ρ:ℂ) * deriv (deriv f) (c * ρ) / deriv f (c * ρ) =
      (ρ:ℂ) * (deriv (deriv f) (c * ρ) * c / deriv f (c * ρ)) by ring, re_ofReal_mul] at B
    set x := (deriv (deriv f) (c * ρ) * c / deriv f (c * ρ)).re
    have q : 0 < 1 - ρ^2 := by nlinarith
    constructor
    · refine le_of_mul_le_mul_left ?_ p0
      have : ρ * ((2 * ρ - 4) / (1 - ρ^2)) = 2 * ρ^2 / (1 - ρ^2) - 4 * ρ / (1 - ρ^2) := by ring
      linarith [B.1]
    · refine le_of_mul_le_mul_left ?_ p0
      have : ρ * ((2 * ρ + 4) / (1 - ρ^2)) = 2 * ρ^2 / (1 - ρ^2) + 4 * ρ / (1 - ρ^2) := by ring
      linarith [B.2]
  -- integration from 0 to r
  have mono {v v' : ℝ → ℝ} (dv : ∀ ρ, 0 ≤ ρ → ρ < 1 → HasDerivAt v (v' ρ) ρ)
      (nn : ∀ ρ, 0 < ρ → ρ < 1 → 0 ≤ v' ρ) (v0 : v 0 = 0) : 0 ≤ v r := by
    have M : MonotoneOn v (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        (fun ρ hρ => (dv ρ hρ.1 (hρ.2.trans_lt h1)).continuousAt.continuousWithinAt) ?_ ?_
      · intro ρ hρ
        rw [interior_Icc] at hρ
        exact (dv ρ hρ.1.le (hρ.2.trans h1)).differentiableAt.differentiableWithinAt
      · intro ρ hρ
        rw [interior_Icc] at hρ
        rw [(dv ρ hρ.1.le (hρ.2.trans h1)).deriv]
        exact nn ρ hρ.1 (hρ.2.trans h1)
    rw [← v0]
    exact M ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  have u0 : u 0 = 0 := by simp [u, h.one]
  have R1 := mono (v := fun ρ => up ρ - u ρ) (fun ρ p0 p1 => (dup ρ p0 p1).fun_sub (du ρ p0 p1))
    (fun ρ p0 p1 => sub_nonneg.mpr (ineq ρ p0 p1).2) (by simp [up, u0])
  have R2 := mono (v := fun ρ => u ρ - lo ρ) (fun ρ p0 p1 => (du ρ p0 p1).fun_sub (dlo ρ p0 p1))
    (fun ρ p0 p1 => sub_nonneg.mpr (ineq ρ p0 p1).1) (by simp [lo, u0])
  have q1 : 0 < 1 - r := by linarith
  have q2 : 0 < 1 + r := by linarith
  have fp := norm_pos_iff.mpr (nz r h0 h1)
  have eup : up r = Real.log ((1 + r) / (1 - r)^3) := by
    rw [Real.log_div q2.ne' (pow_pos q1 3).ne', Real.log_pow]; push_cast; rfl
  have elo : lo r = Real.log ((1 - r) / (1 + r)^3) := by
    rw [Real.log_div q1.ne' (pow_pos q2 3).ne', Real.log_pow]; push_cast; rfl
  constructor
  · apply (Real.log_le_log_iff (by positivity) fp).mp
    rw [← elo]; exact sub_nonneg.mp R2
  · apply (Real.log_le_log_iff fp (by positivity)).mp
    rw [← eup]; exact sub_nonneg.mp R1

/-- Every point is on a radius. -/
lemma direction (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ z = c * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | nz
  · exact ⟨1, norm_one, by simp⟩
  · have : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
    exact ⟨z / ‖z‖, by simp [nz], by field_simp⟩

/-- Part (b). -/
lemma derivBounds (h : S f) (hz : z ∈ D) :
    (1 - ‖z‖) / (1 + ‖z‖)^3 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)^3 := by
  obtain ⟨c, hc, e⟩ := direction z
  have := derivRay h hc (norm_nonneg z) (mem_D.mp hz)
  rwa [← e] at this

/-- Step 3, the upper bound in (c). -/
lemma upper (h : S f) (hz : z ∈ D) : ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)^2 := by
  obtain ⟨c, hc, e⟩ := direction z
  have r1 := mem_D.mp hz
  have dB (ρ : ℝ) (p1 : ρ < 1) :
      HasDerivAt (fun ρ : ℝ => ρ / (1 - ρ)^2) ((1 + ρ) / (1 - ρ)^3) ρ := by
    have a : 1 - ρ ≠ 0 := by linarith
    have H := (hasDerivAt_id' ρ).fun_div (((hasDerivAt_id' ρ).const_sub 1).fun_pow 2)
      (pow_ne_zero 2 a)
    convert H using 1
    field_simp
    norm_num
    ring
  have F := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := ‖z‖)
    (f := fun ρ : ℝ => f (c * ρ)) (f' := fun ρ : ℝ => deriv f (c * ρ) * c)
    (B := fun ρ : ℝ => ρ / (1 - ρ)^2) (B' := fun ρ : ℝ => (1 + ρ) / (1 - ρ)^3)
    (fun ρ hρ => (ray_deriv h.diff hc hρ.1
      (hρ.2.trans_lt r1)).continuousAt.continuousWithinAt)
    (fun ρ hρ => (ray_deriv h.diff hc hρ.1 (hρ.2.trans r1)).hasDerivWithinAt)
    (by simp [h.zero])
    (fun ρ hρ => (dB ρ (hρ.2.trans_lt r1)).continuousAt.continuousWithinAt)
    (fun ρ hρ => (dB ρ (hρ.2.trans r1)).hasDerivWithinAt)
    (fun ρ hρ => by
      rw [norm_mul, hc, mul_one]
      exact (derivRay h hc hρ.1 (hρ.2.trans r1)).2)
    (x := ‖z‖) ⟨norm_nonneg z, le_rfl⟩
  rwa [← e] at F

/-- The inverse function along a real multiple of a vector: with `γ(t) = f⁻¹(tw)` we have
`f'(γ(t)) γ'(t) = w`. -/
lemma pull_deriv (h : S f) {w : ℂ} {t : ℝ} (ht : (t:ℂ) * w ∈ f '' D) :
    HasDerivAt (fun t : ℝ => Function.invFunOn f D (t * w))
      (w / deriv f (Function.invFunOn f D (t * w))) t := by
  set k := Function.invFunOn f D
  obtain ⟨-, op, dk⟩ := Conformal.Injective.injective open_D h.diff h.inj
  have K := (dk.differentiableAt (op.mem_nhds ht)).hasDerivAt
  have L : HasDerivAt (fun s : ℂ => s * w) w t := by
    simpa using (hasDerivAt_id' (t:ℂ)).mul_const w
  have G : HasDerivAt (fun t : ℝ => k (t * w)) (deriv k (t * w) * w) t :=
    (HasDerivAt.comp (h₂ := k) (h := fun s : ℂ => s * w) (t:ℂ) K L).comp_ofReal
  have kD : k (t * w) ∈ D := Function.invFunOn_mem ht
  have one : deriv f (k (t * w)) * deriv k (t * w) = 1 := by
    have C := ((h.diff.differentiableAt (nhds_D kD)).hasDerivAt).comp (t * w) K
    refine C.unique ((hasDerivAt_id' _).congr_of_eventuallyEq ?_)
    filter_upwards [op.mem_nhds ht] with y hy using Function.invFunOn_eq hy
  have ne := deriv_ne h kD
  convert G using 1
  rw [div_eq_iff ne]
  linear_combination -w * one

/-- Step 4, the lower bound in (c). Pull back the segment from `0` to `f z`. -/
lemma lower (h : S f) (hz : z ∈ D) : ‖z‖ / (1 + ‖z‖)^2 ≤ ‖f z‖ := by
  have r1 := mem_D.mp hz
  have r0 := norm_nonneg z
  by_cases big : 1/4 ≤ ‖f z‖
  · refine le_trans ?_ big
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - ‖z‖)]
  rcases eq_or_ne z 0 with rfl | nz
  · simp
  set w := f z
  have wn : w ≠ 0 := h.ne_zero hz nz
  have val (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ) * w ∈ f '' D := by
    obtain ⟨x, hx, e⟩ := Quarter.covers h (w := t * w) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg w, ht.2, not_le.mp big])
    exact ⟨x, hx, e⟩
  let k := Function.invFunOn f D
  let γ := fun t : ℝ => k (t * w)
  have γD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ D := Function.invFunOn_mem (val t ht)
  have fγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f (γ t) = t * w := Function.invFunOn_eq (val t ht)
  have dγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt γ (w / deriv f (γ t)) t :=
    pull_deriv h (val t ht)
  have dΦ (ρ : ℝ) (p : 0 ≤ ρ) :
      HasDerivAt (fun ρ : ℝ => ρ / (1 + ρ)^2) ((1 - ρ) / (1 + ρ)^3) ρ := by
    have a : 1 + ρ ≠ 0 := by positivity
    have H := (hasDerivAt_id' ρ).fun_div (((hasDerivAt_id' ρ).const_add 1).fun_pow 2)
      (pow_ne_zero 2 a)
    convert H using 1
    field_simp
    norm_num
    ring
  let v := fun t : ℝ => t * ‖w‖ - ‖γ t‖ / (1 + ‖γ t‖)^2
  have cv : ContinuousOn v (Icc 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.mul continuousAt_const).sub
      (ContinuousAt.comp (f := fun t => ‖γ t‖) (dΦ _ (norm_nonneg _)).continuousAt
        (dγ t ht).continuousAt.norm)
  have dv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : ∃ v', 0 ≤ v' ∧ HasDerivAt v v' t := by
    have ht' := Ioo_subset_Icc_self ht
    have γ0 : γ t ≠ 0 := by
      intro e
      have := fγ t ht'
      rw [e, h.zero] at this
      exact mul_ne_zero (by exact_mod_cast ht.1.ne') wn this.symm
    have N := norm_deriv (dγ t ht') γ0
    have P := (dΦ _ (norm_nonneg (γ t))).comp t N
    refine ⟨_, ?_, ((hasDerivAt_id' t).mul_const ‖w‖).fun_sub P⟩
    have g1 := mem_D.mp (γD t ht')
    have b := (derivBounds h (γD t ht')).1
    have np := norm_pos_iff.mpr (deriv_ne h (γD t ht'))
    have s1 : ‖γ t‖ * (w / deriv f (γ t) / γ t).re ≤ ‖w‖ / ‖deriv f (γ t)‖ := by
      have := re_le_norm (w / deriv f (γ t) / γ t)
      rw [norm_div, norm_div] at this
      have p := norm_pos_iff.mpr γ0
      calc _ ≤ ‖γ t‖ * (‖w‖ / ‖deriv f (γ t)‖ / ‖γ t‖) := by gcongr
        _ = _ := by field_simp
    have s2 : 0 ≤ (1 - ‖γ t‖) / (1 + ‖γ t‖)^3 :=
      div_nonneg (by linarith) (by positivity)
    rw [one_mul, sub_nonneg]
    calc _ ≤ (1 - ‖γ t‖) / (1 + ‖γ t‖)^3 * (‖w‖ / ‖deriv f (γ t)‖) :=
          mul_le_mul_of_nonneg_left s1 s2
      _ ≤ ‖deriv f (γ t)‖ * (‖w‖ / ‖deriv f (γ t)‖) := by gcongr
      _ = ‖w‖ := by field_simp
  have M : MonotoneOn v (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) cv ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, -, H⟩ := dv t ht
      exact H.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, p, H⟩ := dv t ht
      rwa [H.deriv]
  have e0 : γ 0 = 0 := h.inj (γD 0 (by simp)) zero_mem (by rw [fγ 0 (by simp), h.zero]; simp)
  have e1 : γ 1 = z := h.inj (γD 1 (by simp)) hz (by rw [fγ 1 (by simp)]; simp [w])
  have := M (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [v, e0, e1] at this
  simp at this
  exact this

lemma koebe_deriv (hz : z ∈ D) : deriv koebe z = (1 + z) / (1 - z)^3 := by
  have a : 1 - z ≠ 0 := by simpa using den_ne (c := 1) (by simp) hz
  have H := (hasDerivAt_id' z).fun_div (((hasDerivAt_id' z).const_sub 1).fun_pow 2)
    (pow_ne_zero 2 a)
  have : deriv koebe z = _ := H.deriv
  rw [this]
  field_simp
  norm_num
  ring

/-- The Koebe function at the real points `r` and `-r`. -/
lemma koebe_equality (h0 : 0 ≤ r) (h1 : r < 1) :
    ‖deriv koebe r‖ = (1 + r) / (1 - r)^3 ∧ ‖koebe r‖ = r / (1 - r)^2 ∧
    ‖deriv koebe (-r)‖ = (1 - r) / (1 + r)^3 ∧ ‖koebe (-r)‖ = r / (1 + r)^2 := by
  have m1 : (r:ℂ) ∈ D := by rw [mem_D, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1
  have m2 : -(r:ℂ) ∈ D := by rw [mem_D, norm_neg]; exact mem_D.mp m1
  have q1 : 0 < 1 - r := by linarith
  have e1 : (1 + (r:ℂ)) / (1 - r)^3 = (((1 + r) / (1 - r)^3 : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (r:ℂ) / (1 - r)^2 = ((r / (1 - r)^2 : ℝ) : ℂ) := by push_cast; rfl
  have e3 : (1 + -(r:ℂ)) / (1 - -r)^3 = (((1 - r) / (1 + r)^3 : ℝ) : ℂ) := by push_cast; ring
  have e4 : -(r:ℂ) / (1 - -r)^2 = -((r / (1 + r)^2 : ℝ) : ℂ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [koebe_deriv m1, e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [koebe, e2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [koebe_deriv m2, e3, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [koebe, e4, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- ana.univalent.distortion.proof. Parts (a), (b), (c), and equality for the Koebe function
on the right of (b) and (c) at `z = r` and on the left at `z = -r`. -/
theorem distortion :
    (∀ f : ℂ → ℂ, S f → ∀ z ∈ D,
      ‖z * deriv (deriv f) z / deriv f z - ((2 * ‖z‖^2 / (1 - ‖z‖^2) : ℝ) : ℂ)‖ ≤
        4 * ‖z‖ / (1 - ‖z‖^2) ∧
      ((1 - ‖z‖) / (1 + ‖z‖)^3 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)^3) ∧
      (‖z‖ / (1 + ‖z‖)^2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)^2)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖deriv koebe r‖ = (1 + r) / (1 - r)^3 ∧ ‖koebe r‖ = r / (1 - r)^2 ∧
      ‖deriv koebe (-r)‖ = (1 - r) / (1 + r)^3 ∧ ‖koebe (-r)‖ = r / (1 + r)^2) :=
  ⟨fun _ h _ hz => ⟨second h hz, derivBounds h hz, lower h hz, upper h hz⟩,
    fun _ => koebe_equality⟩

end Arche.Lessons.Univalent.Distortion
