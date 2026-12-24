import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic
import Arche.Lessons.HyperbolicDynamics.Shared

namespace Arche.Lessons.HyperbolicDynamics.FalseSmooth
open Function Filter Topology
noncomputable section

/-- The false claim: a map with derivatives of all orders is linear near a hyperbolic fixed point
after a continuously differentiable change of coordinates. -/
def Claim : Prop := ∀ (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
  ContDiff ℝ (⊤ : ℕ∞) F → F 0 = 0 → HasFDerivAt F (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 →
  Hyperbolic A →
  ∃ (V : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → (Fin n → ℝ)), IsOpen V ∧ 0 ∈ V ∧
    ContDiffOn ℝ 1 h V ∧ h 0 = 0 ∧ Bijective (fderiv ℝ h 0) ∧
    ∀ x ∈ V, F x ∈ V → h (F x) = A (h x)

abbrev E := Fin 3 → ℝ

/-- The witness (Hartman). -/
def F (v : E) : E := ![4 * v 0, 2 * (v 1 + v 0 * v 2), v 2 / 2]

def d : E := ![4, 2, 1/2]
lemma d_ne (i : Fin 3) : d i ≠ 0 := by fin_cases i <;> simp [d]

/-- The diagonal matrix with the entries 4, 2, 1/2. -/
def A : E ≃L[ℝ] E := ContinuousLinearEquiv.piCongrRight fun i =>
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (d i) (d_ne i))

lemma A_apply (v : E) (i : Fin 3) : A v i = v i * d i := rfl

lemma hyp : Hyperbolic A := by
  have e : (A : E →L[ℝ] E).toLinearMap = (Matrix.diagonal d).mulVecLin := by
    apply LinearMap.ext
    intro v
    funext i
    simp [Matrix.mulVec_diagonal, A_apply, mul_comm]
  intro μ hμ
  rw [e, Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal] at hμ
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Fin.prod_univ_three, mul_eq_zero, sub_eq_zero] at hμ
  rcases hμ with (h|h)|h <;> rw [h] <;> simp [d]

lemma smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [F] <;> fun_prop

lemma deriv : HasFDerivAt F (A : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_pi']
  have p (i : Fin 3) : HasFDerivAt (fun v : E => v i) (ContinuousLinearMap.proj (R := ℝ) i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  intro i
  fin_cases i
  · refine ((p 0).const_mul 4).congr_fderiv ?_
    ext v; simp [A_apply, d, mul_comm]
  · refine (((p 1).add ((p 0).mul (p 2))).const_mul 2).congr_fderiv ?_
    ext v; simp [A_apply, d, mul_comm]
  · refine ((p 2).mul_const (2⁻¹)).congr_fderiv ?_
    ext v; simp [A_apply, d, mul_comm]

/-- Step 1: the iterates. -/
lemma iter (k : ℕ) (x y z : ℝ) :
    F^[k] ![x,y,z] = ![4^k*x, 2^k*(y+k*(x*z)), z/2^k] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    have h4 : (4:ℝ)^k = 2^k*2^k := by rw [← mul_pow]; norm_num
    ext i
    fin_cases i
    · simp [F, pow_succ]; ring
    · simp [F, pow_succ, h4]; field_simp; ring
    · simp [F, pow_succ]; field_simp

lemma small {x y z δ : ℝ} (hd : 0 ≤ δ) (hx : |x| ≤ δ) (hy : |y| ≤ δ) (hz : |z| ≤ δ) :
    ‖(![x,y,z] : E)‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hd]
  intro i; fin_cases i <;> simpa

section
variable {g : E → ℝ} {δ K : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
  (conj : ∀ v, ‖v‖ ≤ δ → ‖F v‖ ≤ δ → g (F v) = 2 * g v)
  (lip : ∀ v w, ‖v‖ ≤ δ → ‖w‖ ≤ δ → |g v - g w| ≤ K * ‖v - w‖) (g0 : g 0 = 0)

include conj in
lemma along (k : ℕ) (v : E) (h : ∀ i ≤ k, ‖F^[i] v‖ ≤ δ) : g (F^[k] v) = 2^k * g v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', conj _ (h k (by omega))
      (by rw [← iterate_succ_apply' F]; exact h _ le_rfl), ih fun i hi => h i (by omega)]
    ring

private lemma shrink {a b : ℝ} (h : ∀ k : ℕ, |a| ≤ b * (1/2)^k) : a = 0 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).const_mul b
  rw [mul_zero] at t
  exact abs_nonpos_iff.mp (ge_of_tendsto' t h)

include hd conj lip g0 in
/-- Step 2: `h₂` vanishes on the first axis. -/
lemma axis1 {x : ℝ} (hx : |x| ≤ δ) : g ![x,0,0] = 0 := by
  apply shrink (b := K * |x|)
  intro k
  have q1 (i : ℕ) (hi : i ≤ k) : |4^i*(x/4^k)| ≤ |x| := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4^i),
      abs_of_pos (by positivity : (0:ℝ) < 4^k), ← mul_div_assoc, div_le_iff₀ (by positivity),
      mul_comm]
    gcongr; norm_num
  have h := along conj k ![x/4^k,0,0] fun i hi => by
    rw [iter]; exact small hd.le ((q1 i hi).trans hx) (by simp [hd.le]) (by simp [hd.le])
  rw [iter] at h
  have e : (![4^k*(x/4^k), 2^k*(0+k*(x/4^k*0)), 0/2^k] : E) = ![x,0,0] := by
    ext i; fin_cases i <;> simp; field_simp
  rw [e] at h
  have q0 := q1 0 (by omega)
  simp only [pow_zero, one_mul] at q0
  have b := lip ![x/4^k,0,0] 0 (small hd.le (q0.trans hx) (by simp [hd.le]) (by simp [hd.le]))
    (by simp [hd.le])
  rw [g0, sub_zero, sub_zero] at b
  have n : ‖(![x/4^k,0,0] : E)‖ ≤ |x|/4^k :=
    small (by positivity) (by rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4^k)])
      (by simp; positivity) (by simp; positivity)
  have Kp : 0 ≤ K := by
    have := (abs_nonneg _).trans (lip ![δ,0,0] 0 (small hd.le (abs_of_pos hd).le
      (by simp [hd.le]) (by simp [hd.le])) (by simp [hd.le]))
    refine nonneg_of_mul_nonneg_left this ?_
    rw [norm_pos_iff]
    intro h0
    have := congrFun h0 0
    simp at this
    exact hd.ne' this
  rw [h, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  calc 2^k * |g ![x/4^k,0,0]| ≤ 2^k * (K * (|x|/4^k)) := by gcongr; exact b.trans (by gcongr)
    _ = _ := by
      have h4 : (4:ℝ)^k = 2^k*2^k := by rw [← mul_pow]; norm_num
      rw [h4, one_div, inv_pow]; field_simp

include hd conj lip g0 in
/-- Step 2: `h₂` vanishes on the last axis. -/
lemma axis3 {z : ℝ} (hz : |z| ≤ δ) : g ![0,0,z] = 0 := by
  have q (i : ℕ) : |z/2^i| ≤ |z| := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^i)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
  have h (k : ℕ) := along conj k ![0,0,z] fun i hi => by
    rw [iter]; exact small hd.le (by simp [hd.le]) (by simp [hd.le]) ((q i).trans hz)
  have lim : Tendsto (fun k : ℕ => (![0,0,z/2^k] : E)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp
    · simp
    · simpa using (tendsto_const_nhds (x := z)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have n := (lim.norm.const_mul K)
  simp only [norm_zero, mul_zero] at n
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto' n fun k => ?_
  have hk := h k
  rw [iter] at hk
  have e : (![4^k*0, 2^k*(0+k*(0*z)), z/2^k] : E) = ![0,0,z/2^k] := by
    ext i; fin_cases i <;> simp
  rw [e] at hk
  have b := lip ![0,0,z/2^k] 0 (small hd.le (by simp [hd.le]) (by simp [hd.le]) ((q k).trans hz))
    (by simp [hd.le])
  rw [g0, sub_zero, sub_zero, hk, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans b

include hd hd1 conj lip g0 in
/-- Step 3: the derivative in the second direction vanishes on the first axis. -/
lemma second {x : ℝ} (hx : 0 < x) (hx' : x ≤ δ) {D : E →L[ℝ] ℝ}
    (hD : HasFDerivAt g D ![x,0,0]) : D ![0,1,0] = 0 := by
  have ax : |x| ≤ δ := (abs_of_pos hx).trans_le hx'
  have ad : |δ| ≤ δ := (abs_of_pos hd).le
  have h4 (k : ℕ) : (4:ℝ)^k = 2^k*2^k := by rw [← mul_pow]; norm_num
  have small2 (i : ℕ) : (i:ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self).le
  let w (k : ℕ) : E := ![0, k/2^k*(x*δ), δ/2^k]
  let c (k : ℕ) : ℝ := 2^k/k
  have cinf : Tendsto c atTop atTop := by
    have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2))
    have pos : ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ)^1/2^k := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      positivity
    have := (tendsto_nhdsWithin_iff.mpr ⟨t, pos⟩).inv_tendsto_nhdsGT_zero
    refine this.congr fun k => ?_
    simp [c]
  have cd : Tendsto (fun k => c k • w k) atTop (𝓝 ![0,x*δ,0]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [w]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp [w, c]; field_simp
    · have t : Tendsto (fun k : ℕ => δ/(k:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp [w, c]
  have wd : Tendsto w atTop (𝓝 0) := by
    have t := cinf.inv_tendsto_atTop.smul cd
    rw [zero_smul] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : c k ≠ 0 := by simp only [c]; positivity
    exact inv_smul_smul₀ this _
  have key := (hasFDerivWithinAt_univ.2 hD).lim wd (.of_forall fun _ => Set.mem_univ _) cd
  have p0 := axis1 hd conj lip g0 ax
  have zero : Tendsto (fun k => c k • (g (![x,0,0] + w k) - g ![x,0,0])) atTop (𝓝 0) := by
    have t : Tendsto (fun k : ℕ => (K*x)/(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_gt_atTop 0] with k hk
    have bd (i : ℕ) (hi : i ≤ k) : ‖F^[i] ![x/4^k,0,δ]‖ ≤ δ := by
      have two : (4:ℝ)^i ≤ 4^k := pow_le_pow_right₀ (by norm_num) hi
      rw [iter]
      refine small hd.le ?_ ?_ ?_
      · rw [abs_of_pos (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [show (0:ℝ) < 4^i by positivity]
      · rw [abs_of_nonneg (by positivity), zero_add]
        calc 2^i*(i*(x/4^k*δ)) ≤ 2^i*(2^i*(x/4^k*δ)) := by gcongr; exact small2 i
          _ = (4^i/4^k)*(x*δ) := by rw [h4 i]; field_simp
          _ ≤ 1*(x*δ) := by gcongr; exact (div_le_one (by positivity)).mpr two
          _ ≤ δ := by nlinarith
      · rw [abs_of_pos (by positivity)]
        exact div_le_self hd.le (one_le_pow₀ (by norm_num))
    have h := along conj k ![x/4^k,0,δ] bd
    rw [iter] at h
    have e : (![4^k*(x/4^k), 2^k*(0+k*(x/4^k*δ)), δ/2^k] : E) = ![x,0,0] + w k := by
      ext i; fin_cases i
      · simp [w]; field_simp
      · simp [w, h4]; field_simp
      · simp [w]
    rw [e] at h
    have b := lip ![x/4^k,0,δ] ![0,0,δ] (by simpa using bd 0 (by omega))
      (small hd.le (by simp [hd.le]) (by simp [hd.le]) ad)
    have Kp : 0 ≤ K := by
      have := (abs_nonneg _).trans (lip ![x,0,0] 0 (small hd.le ax
        (by simp [hd.le]) (by simp [hd.le])) (by simp [hd.le]))
      refine nonneg_of_mul_nonneg_left this ?_
      rw [norm_pos_iff]
      intro h0
      have := congrFun h0 0
      simp at this
      exact hx.ne' this
    have n : ‖(![x/4^k,0,δ] : E) - ![0,0,δ]‖ ≤ x/4^k := by
      have : (![x/4^k,0,δ] : E) - ![0,0,δ] = ![x/4^k,0,0] := by
        ext i; fin_cases i <;> simp
      rw [this]
      exact small (by positivity) (abs_of_pos (by positivity)).le (by simp; positivity)
        (by simp; positivity)
    rw [axis3 hd conj lip g0 ad, sub_zero] at b
    rw [p0, sub_zero, h, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < c k), abs_of_pos (by positivity : (0:ℝ) < 2^k)]
    calc c k * (2^k * |g ![x/4^k,0,δ]|) ≤ c k * (2^k * (K * (x/4^k))) := by
          gcongr; exact b.trans (by gcongr)
      _ = _ := by simp only [c]; rw [h4]; field_simp
  have r := tendsto_nhds_unique key zero
  have : (![0,x*δ,0] : E) = (x*δ) • ![0,1,0] := by ext i; fin_cases i <;> simp
  rw [this, map_smul, smul_eq_mul] at r
  exact (mul_eq_zero.mp r).resolve_left (by positivity)
end

/-- top.hyperbolic-dynamics.false-smooth.witness. Hartman's map refutes the claim: for it `Dh₂(0)`
is zero for every continuously differentiable `h` that satisfies the equation near `0`. -/
theorem witness : ¬ Claim := by
  intro claim
  obtain ⟨V,h,hV,V0,hC,h0,hb,eq⟩ := claim 3 F A smooth (by ext i; fin_cases i <;> simp [F]) deriv hyp
  let g (v : E) := h v 1
  have at' (v) (hv : v ∈ V) : ContDiffAt ℝ 1 h v := hC.contDiffAt (hV.mem_nhds hv)
  obtain ⟨K,t,ht,hK⟩ := (at' 0 V0).exists_lipschitzOnWith
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (inter_mem (hV.mem_nhds V0) ht)
  let δ := min (r/2) (1/2)
  have hd : 0 < δ := by positivity
  have hd1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have sub (v : E) (hv : ‖v‖ ≤ δ) : v ∈ V ∩ t := by
    apply hrV
    rw [mem_ball_zero_iff]
    exact hv.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have conj (v) (hv : ‖v‖ ≤ δ) (hv' : ‖F v‖ ≤ δ) : g (F v) = 2 * g v := by
    have := congrFun (eq v (sub v hv).1 (sub _ hv').1) 1
    rw [A_apply] at this
    simpa [d, mul_comm] using this
  have lip (v w) (hv : ‖v‖ ≤ δ) (hw : ‖w‖ ≤ δ) : |g v - g w| ≤ K * ‖v-w‖ := by
    refine (norm_le_pi_norm (h v - h w) 1).trans ?_
    have := hK.dist_le_mul v (sub v hv).2 w (sub w hw).2
    rwa [dist_eq_norm, dist_eq_norm] at this
  have g0 : g 0 = 0 := congrFun h0 1
  let P : E →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hg (v) (hv : v ∈ V) : HasFDerivAt g (P.comp (fderiv ℝ h v)) v :=
    P.hasFDerivAt.comp v ((at' v hv).differentiableAt (by norm_num)).hasFDerivAt
  let D := P.comp (fderiv ℝ h 0)
  have axisD (e : E) (he : ∀ᶠ s in 𝓝[≠] (0:ℝ), g (s • e) = 0) : D e = 0 := by
    have hl := (hg 0 V0).hasLineDerivAt e
    have := hl.tendsto_slope_zero
    refine tendsto_nhds_unique this ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with s hs
    simp [hs, g0]
  have near : ∀ᶠ s in 𝓝[≠] (0:ℝ), |s| ≤ δ := by
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with s hs
    rw [mem_ball_zero_iff] at hs
    exact hs.le
  have D0 : D ![1,0,0] = 0 := axisD _ (by
    filter_upwards [near] with s hs
    convert axis1 hd conj lip g0 hs using 2
    ext i; fin_cases i <;> simp)
  have D2 : D ![0,0,1] = 0 := axisD _ (by
    filter_upwards [near] with s hs
    convert axis3 hd conj lip g0 hs using 2
    ext i; fin_cases i <;> simp)
  have D1 : D ![0,1,0] = 0 := by
    have cont : ContinuousAt (fun v => P (fderiv ℝ h v ![0,1,0])) 0 :=
      P.continuous.continuousAt.comp
        (((at' 0 V0).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)
    have path : Tendsto (fun x : ℝ => (![x,0,0] : E)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun x : ℝ => (![x,0,0] : E)) := by fun_prop
      convert this.tendsto 0 using 2
      ext i; fin_cases i <;> simp
    refine tendsto_nhds_unique (cont.tendsto.comp path) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT hd] with x hx
    have m : (![x,0,0] : E) ∈ V := (sub _ (small hd.le ((abs_of_pos hx.1).trans_le hx.2)
      (by simp [hd.le]) (by simp [hd.le]))).1
    exact (second hd hd1 conj lip g0 hx.1 hx.2 (hg _ m)).symm
  obtain ⟨v,hv⟩ := hb.2 ![0,1,0]
  have dec : v = v 0 • ![1,0,0] + v 1 • ![0,1,0] + v 2 • ![0,0,1] := by
    ext i; fin_cases i <;> simp
  have z : D v = 0 := by
    rw [dec]
    simp only [map_add, map_smul, D0, D1, D2, smul_zero, add_zero]
  have o : D v = 1 := by
    change (fderiv ℝ h 0 v) 1 = 1
    rw [hv]; simp
  exact zero_ne_one (z.symm.trans o)

end
end Arche.Lessons.HyperbolicDynamics.FalseSmooth
