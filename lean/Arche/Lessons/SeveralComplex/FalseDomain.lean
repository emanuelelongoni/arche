import Mathlib
import Arche.Lessons.SeveralComplex.Hartogs

namespace Arche.Lessons.SeveralComplex.FalseDomain
noncomputable section
open Metric Set Filter Topology Function Complex
open Arche.Lessons.SeveralComplex.Cauchy
open Arche.Lessons.SeveralComplex.Hartogs

variable {n : ℕ}

/-- f is not the restriction of a holomorphic function on a larger open connected set. -/
def maximal (Ω : Set (Point n)) (f : Point n → ℂ) :=
  ∀ Ω' : Set (Point n), IsOpen Ω' → IsConnected Ω' → Ω ⊂ Ω' →
    ¬ ∃ F, holomorphic Ω' F ∧ EqOn F f Ω

/-- The refuted claim ana.several-complex.false-domain. -/
def Claim := ∀ (n : ℕ) (Ω : Set (Point n)), IsOpen Ω → IsConnected Ω →
  ∃ f, holomorphic Ω f ∧ maximal Ω f

/-! ### The shell -/

/-- The Euclidean absolute value on ℂⁿ. -/
def eucl (z : Point n) : ℝ := √(∑ j, ‖z j‖ ^ 2)

lemma eucl_eq (z : Point n) : eucl z = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma eucl_continuous : Continuous (eucl : Point n → ℝ) := by unfold eucl; fun_prop

lemma eucl_image (J : Set ℝ) : {z : Point 2 | eucl z ∈ J} =
    EuclideanSpace.equiv (Fin 2) ℂ '' {y | ‖y‖ ∈ J} := by
  ext z
  constructor
  · intro hz
    refine ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm z, ?_,
      (EuclideanSpace.equiv (Fin 2) ℂ).apply_symm_apply z⟩
    change ‖_‖ ∈ J
    rw [← eucl_eq]; exact hz
  · rintro ⟨y, hy, rfl⟩
    change eucl _ ∈ J
    rw [eucl_eq, ContinuousLinearEquiv.symm_apply_apply]
    exact hy

def shell : Set (Point 2) := {z | 1 < eucl z ∧ eucl z < 2}
def outer : Set (Point 2) := {z | eucl z < 2}
def core : Set (Point 2) := {z | eucl z ≤ 1}

lemma shell_connected : IsConnected shell := by
  have hd : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2))]
    norm_num [Complex.finrank_real_complex]
  have h := (Shared.radial_connected hd (isConnected_Ioo (by norm_num : (1:ℝ) < 2))
    fun _ h => one_pos.trans h.1).image (EuclideanSpace.equiv (Fin 2) ℂ)
    (EuclideanSpace.equiv (Fin 2) ℂ).continuous.continuousOn
  rw [← eucl_image] at h
  exact h

lemma outer_connected : IsConnected outer := by
  have h := (isConnected_ball (x := (0 : EuclideanSpace ℂ (Fin 2))) (by norm_num : (0:ℝ) < 2)).image
    _ (EuclideanSpace.equiv (Fin 2) ℂ).continuous.continuousOn
  rw [show ball (0 : EuclideanSpace ℂ (Fin 2)) 2 = {y | ‖y‖ ∈ Iio 2} by ext; simp,
    ← eucl_image] at h
  exact h

lemma core_compact : IsCompact core := by
  have h := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1).image
    (EuclideanSpace.equiv (Fin 2) ℂ).continuous
  rw [show closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1 = {y | ‖y‖ ∈ Iic 1} by ext; simp,
    ← eucl_image] at h
  exact h

lemma outer_open : IsOpen outer := isOpen_lt eucl_continuous continuous_const

lemma sdiff_core : outer \ core = shell := by
  ext z
  simp only [outer, core, shell, Set.mem_sdiff, mem_ofPred_eq, not_le, and_comm]

lemma shell_ssubset : shell ⊂ outer := by
  refine ⟨fun z hz => hz.2, fun h => ?_⟩
  have z0 : (0 : Point 2) ∈ outer := by simp [outer, eucl]
  have := (h z0).1
  norm_num [eucl] at this

/-- Every holomorphic function on the shell is the restriction of one on the ball. -/
theorem shell_extends {f : Point 2 → ℂ} (hf : holomorphic shell f) :
    ∃ F, holomorphic outer F ∧ EqOn F f shell := by
  obtain ⟨F, hF, _⟩ := (hartogs le_rfl).1 outer core outer_open outer_connected core_compact
    (fun z hz => lt_of_le_of_lt (show eucl z ≤ 1 from hz) one_lt_two) (sdiff_core ▸ shell_connected) f
    (sdiff_core ▸ hf)
  rw [sdiff_core] at hF
  exact ⟨F, hF⟩

theorem claim_false : ¬ Claim := by
  intro h
  obtain ⟨f, hf, m⟩ := h 2 shell (sdiff_core ▸ outer_open.sdiff core_compact.isClosed)
    shell_connected
  exact m outer outer_open outer_connected shell_ssubset (shell_extends hf)

/-! ### What is true: convex sets -/

/-- A point of the larger set on the border of Ω, near which a continuation would be bounded. -/
lemma maximal_of_unbounded {Ω : Set (Point n)} (hΩ : IsOpen Ω) (nΩ : Ω.Nonempty)
    {f : Point n → ℂ} (hf : ∀ b ∈ frontier Ω, ∀ V ∈ 𝓝 b, ∀ M : ℝ, ∃ z ∈ V ∩ Ω, M < ‖f z‖) :
    maximal Ω f := by
  rintro Ω' oΩ' cΩ' ⟨sub, ne⟩ ⟨F, hF, e⟩
  have : ∃ b ∈ Ω', b ∈ frontier Ω := by
    by_contra h
    push Not at h
    apply ne
    refine cΩ'.isPreconnected.subset_of_closure_inter_subset hΩ
      (by rwa [inter_eq_right.mpr sub]) fun b hb => ?_
    by_contra hb'
    exact h b hb.2 (by rw [hΩ.frontier_eq]; exact ⟨hb.1, hb'⟩)
  obtain ⟨b, hb, hb'⟩ := this
  have c := (hF.1.continuousAt (oΩ'.mem_nhds hb)).norm
  obtain ⟨z, ⟨hz, hzΩ⟩, big⟩ := hf b hb' _
    (c.eventually_lt continuousAt_const (lt_add_one ‖F b‖)) (‖F b‖ + 1)
  have hz : ‖F z‖ < ‖F b‖ + 1 := hz
  rw [e hzΩ] at hz
  exact lt_asymm hz big

/-- The complex linear function of norm 1 that separates Ω from a border point. -/
lemma support {Ω : Set (Point n)} (hΩ : IsOpen Ω) (cΩ : Convex ℝ Ω) (nΩ : Ω.Nonempty)
    {b : Point n} (hb : b ∉ Ω) :
    ∃ l : Point n →L[ℂ] ℂ, ‖l‖ = 1 ∧ ∀ z ∈ Ω, (l z).re < (l b).re := by
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) cΩ hΩ hb
  obtain ⟨z, hz⟩ := nΩ
  have l0 : 0 < ‖l‖ := by
    rw [norm_pos_iff]
    rintro rfl
    exact lt_irrefl _ (hl z hz)
  refine ⟨((‖l‖⁻¹ : ℝ) : ℂ) • l, ?_, fun z hz => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ l0.ne']
  · simp only [smul_apply, smul_eq_mul, re_ofReal_mul]
    exact mul_lt_mul_of_pos_left (hl z hz) (inv_pos.mpr l0)

/-- Re(ℓ(b)-ℓ(z)) is at least the distance of z from the border. -/
lemma distance {Ω : Set (Point n)} {b z : Point n} {l : Point n →L[ℂ] ℂ} (h1 : ‖l‖ = 1)
    (hl : ∀ z ∈ Ω, (l z).re < (l b).re) {d : ℝ} (hd : 0 < d) (hz : ball z d ⊆ Ω) :
    d ≤ (l b - l z).re := by
  have c0 : 0 ≤ (l b - l z).re := by
    rw [sub_re]; linarith [hl z (hz (mem_ball_self hd))]
  have bd (w : Point n) (hw : ‖w‖ < d) : ‖l w‖ ≤ (l b - l z).re := by
    obtain ⟨c, hc, e⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * l w = ‖l w‖ := by
      by_cases h : l w = 0
      · exact ⟨1, by simp, by simp [h]⟩
      · refine ⟨‖l w‖ / l w, ?_, div_mul_cancel₀ _ h⟩
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
    have m : z + c • w ∈ ball z d := by simpa [norm_smul, hc] using hw
    have := hl _ (hz m)
    rw [map_add, map_smul, smul_eq_mul, e, add_re, ofReal_re] at this
    rw [sub_re]; linarith
  have : ‖l‖ ≤ (l b - l z).re / d := by
    refine l.opNorm_le_of_unit_norm (div_nonneg c0 hd.le) fun x hx => ?_
    rw [le_div_iff₀ hd]
    by_contra! h
    have pos : 0 < ‖l x‖ := by
      rcases (norm_nonneg (l x)).eq_or_lt with e | e
      · rw [← e, zero_mul] at h; exact absurd c0 (not_le.mpr h)
      · exact e
    obtain ⟨s, h1, h2⟩ := exists_between ((div_lt_iff₀' pos).mpr h)
    have s0 : 0 ≤ s := (div_nonneg c0 pos.le).trans h1.le
    have := bd ((s : ℂ) • x) (by rwa [norm_smul, hx, mul_one, Complex.norm_real,
      Real.norm_of_nonneg s0])
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg s0] at this
    exact absurd ((div_lt_iff₀ pos).mp h1) (not_lt.mpr this)
  rw [h1, le_div_iff₀ hd, one_mul] at this
  exact this

/-- ana.several-complex.false-domain.witness, "What is true": for convex Ω the sum of
2⁻ᵐ/(ℓₘ(bₘ)-ℓₘ(z)) is holomorphic and unbounded near every border point. -/
theorem convex {Ω : Set (Point n)} (hΩ : IsOpen Ω) (cΩ : Convex ℝ Ω) (nΩ : Ω.Nonempty) :
    ∃ f, holomorphic Ω f ∧ (∀ b ∈ frontier Ω, ∀ V ∈ 𝓝 b, ∀ M : ℝ, ∃ z ∈ V ∩ Ω, M < ‖f z‖) ∧
      maximal Ω f := by
  suffices h : ∃ f, holomorphic Ω f ∧
      ∀ b ∈ frontier Ω, ∀ V ∈ 𝓝 b, ∀ M : ℝ, ∃ z ∈ V ∩ Ω, M < ‖f z‖ by
    obtain ⟨f, h1, h2⟩ := h
    exact ⟨f, h1, h2, maximal_of_unbounded hΩ nΩ h2⟩
  rcases (frontier Ω).eq_empty_or_nonempty with e | ne
  · exact ⟨fun _ => 0, (analytic_iff hΩ).mpr analyticOnNhd_const, by simp [e]⟩
  have : Nonempty (frontier Ω) := ne.to_subtype
  let b := TopologicalSpace.denseSeq (frontier Ω)
  have off (m) : (b m : Point n) ∉ Ω := by
    have h (x) (hx : x ∈ frontier Ω) : x ∉ Ω := by
      rw [hΩ.frontier_eq] at hx; exact hx.2
    exact h _ (b m).2
  choose l l1 hl using fun m => support hΩ cΩ nΩ (off m)
  let h := fun (m : ℕ) (z : Point n) => (l m (b m) - l m z)⁻¹
  have re_pos (m) (z) (hz : z ∈ Ω) : 0 < (l m (b m) - l m z).re := by
    rw [sub_re]; linarith [hl m z hz]
  have ne0 (m) (z) (hz : z ∈ Ω) : l m (b m) - l m z ≠ 0 := fun e => by
    have := re_pos m z hz
    rw [e] at this; exact lt_irrefl _ this
  have h_pos (m) (z) (hz : z ∈ Ω) : 0 < (h m z).re := by
    rw [inv_re]; exact div_pos (re_pos m z hz) (normSq_pos.mpr (ne0 m z hz))
  have h_bound (m) (z) (d : ℝ) (hd : 0 < d) (hz : ball z d ⊆ Ω) : ‖h m z‖ ≤ d⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hd ((distance (l1 m) (hl m) hd hz).trans (re_le_norm _))
  let t := fun (m : ℕ) (z : Point n) => ((1/2 : ℝ) ^ m : ℝ) * h m z
  have t_bound (m) (z) (d : ℝ) (hd : 0 < d) (hz : ball z d ⊆ Ω) :
      ‖t m z‖ ≤ (1/2 : ℝ) ^ m * d⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h_bound m z d hd hz) (by positivity)
  have geo (d : ℝ) : Summable fun m : ℕ => (1/2 : ℝ) ^ m * d⁻¹ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have t_an (m) : holomorphic Ω (t m) := (analytic_iff hΩ).mpr fun z hz =>
    analyticAt_const.mul ((analyticAt_const.sub ((l m).analyticAt z)).inv (ne0 m z hz))
  have sm (z) (hz : z ∈ Ω) : Summable fun m => t m z := by
    obtain ⟨d, hd, sub⟩ := Metric.isOpen_iff.mp hΩ z hz
    exact Summable.of_norm_bounded (geo d) fun m => t_bound m z d hd sub
  -- the series converges locally uniformly
  have hol : holomorphic Ω fun z => ∑' m, t m z := by
    have loc (z) (hz : z ∈ Ω) : ∃ V : Set (Point n), IsOpen V ∧ z ∈ V ∧
        holomorphic V fun z => ∑' m, t m z := by
      obtain ⟨d, hd, sub⟩ := Metric.isOpen_iff.mp hΩ z hz
      have small (y) (hy : y ∈ ball z (d/2)) : ball y (d/2) ⊆ Ω := by
        refine (ball_subset_ball' ?_).trans sub
        have := mem_ball.mp hy; linarith
      have sub' : ball z (d/2) ⊆ Ω := (ball_subset_ball (by linarith)).trans sub
      refine ⟨ball z (d/2), isOpen_ball, mem_ball_self (half_pos hd),
        continuousOn_tsum (fun m => (t_an m).1.mono sub') (geo (d/2))
          fun m y hy => t_bound m y _ (half_pos hd) (small y hy), fun x hx j => ?_⟩
      have o : IsOpen {s : ℂ | update x j s ∈ ball z (d/2)} := isOpen_ball.preimage (by fun_prop)
      refine (Complex.differentiableOn_tsum_of_summable_norm
        (F := fun m s => t m (update x j s)) (geo (d/2)) (fun m s hs => ?_) o
        fun m s hs => t_bound m _ _ (half_pos hd) (small _ hs)).differentiableAt
          (o.mem_nhds (by simpa using hx))
      have := (t_an m).2 _ (sub' hs) j
      simp only [update_self, update_idem] at this
      exact this.differentiableWithinAt
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨V, oV, zV, hV⟩ := loc z hz
      exact (hV.1.continuousAt (oV.mem_nhds zV)).continuousWithinAt
    · obtain ⟨V, oV, zV, hV⟩ := loc z hz
      exact hV.2 z zV
  refine ⟨_, hol, fun c hc V hV M => ?_⟩
  -- a point bₘ in V, and the segment to it from a point of Ω
  obtain ⟨V', sV, oV, cV⟩ := _root_.mem_nhds_iff.mp hV
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (frontier Ω)).exists_mem_open
    (oV.preimage continuous_subtypeVal) ⟨⟨c, hc⟩, cV⟩
  have hm : (b m : Point n) ∈ V' := hm
  obtain ⟨z₀, hz₀⟩ := nΩ
  let p := fun s : ℝ => (b m : Point n) + s • (z₀ - b m)
  have cp : Tendsto p (𝓝[>] 0) (𝓝 (b m)) := by
    have : Continuous p := by unfold p; fun_prop
    have h := this.tendsto 0
    simp only [p, zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have pΩ (s : ℝ) (h0 : 0 < s) (h1 : s < 1) : p s ∈ Ω := by
    have h := cΩ.combo_interior_closure_mem_interior (by rwa [hΩ.interior_eq] : z₀ ∈ interior Ω)
      (frontier_subset_closure (b m).2) h0 (by linarith : 0 ≤ 1 - s) (by ring)
    rw [hΩ.interior_eq] at h
    convert h using 1
    simp only [p]; module
  let w := h m z₀
  have w0 : 0 < w.re := h_pos m z₀ hz₀
  have value (s : ℝ) : h m (p s) = ((s⁻¹ : ℝ) : ℂ) * w := by
    simp only [h, p, w, map_add, ofReal_inv]
    have e : l m (s • (z₀ - b m)) = s * (l m z₀ - l m (b m)) := by
      rw [← map_sub]
      have := (l m).map_smul (s : ℂ) (z₀ - b m)
      simp
    rw [e, ← mul_inv]; congr 1; ring
  have big : Tendsto (fun s : ℝ => (1/2 : ℝ) ^ m * (s⁻¹ * w.re)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.atTop_mul_const w0).const_mul_atTop (by positivity)
  obtain ⟨s, hsV, hsM, s0, s1⟩ := ((cp.eventually (oV.mem_nhds hm)).and
    ((big.eventually_gt_atTop M).and (Ioo_mem_nhdsGT one_pos))).exists
  have hs := pΩ s s0 s1
  refine ⟨p s, ⟨sV hsV, hs⟩, hsM.trans_le ?_⟩
  have S := sm _ hs
  calc (1/2 : ℝ) ^ m * (s⁻¹ * w.re) = (t m (p s)).re := by
        simp only [t, re_ofReal_mul, value]
    _ ≤ ∑' m, (t m (p s)).re := (reCLM.summable S).le_tsum m fun k _ => by
        simp only [t, reCLM_apply, re_ofReal_mul]
        exact mul_nonneg (by positivity) (h_pos k _ hs).le
    _ = (∑' m, t m (p s)).re := (reCLM.map_tsum S).symm
    _ ≤ _ := re_le_norm _

/-- ana.several-complex.false-domain.witness: every holomorphic function on the shell in ℂ²
extends to the ball, so the claim is false; it holds for convex domains. -/
theorem witness :
    (IsOpen shell ∧ IsConnected shell ∧ IsOpen outer ∧ IsConnected outer ∧ shell ⊂ outer ∧
      ∀ f, holomorphic shell f → ∃ F, holomorphic outer F ∧ EqOn F f shell) ∧ ¬ Claim ∧
    ∀ (n : ℕ) (Ω : Set (Point n)), IsOpen Ω → Convex ℝ Ω → Ω.Nonempty →
      ∃ f, holomorphic Ω f ∧
        (∀ b ∈ frontier Ω, ∀ V ∈ 𝓝 b, ∀ M : ℝ, ∃ z ∈ V ∩ Ω, M < ‖f z‖) ∧ maximal Ω f :=
  ⟨⟨sdiff_core ▸ outer_open.sdiff core_compact.isClosed, shell_connected, outer_open,
    outer_connected, shell_ssubset, fun _ hf => shell_extends hf⟩, claim_false,
    fun _ _ hΩ cΩ nΩ => convex hΩ cΩ nΩ⟩

end
end Arche.Lessons.SeveralComplex.FalseDomain
