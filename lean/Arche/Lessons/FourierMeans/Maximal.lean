import Arche.Lessons.FourierMeans.Shared

/-!
# A bound for the largest partial sum gives convergence almost everywhere

Functions with the period `1` are functions on `T = AddCircle 1`, and `μ₁` is the length on a period.
Measures and norms are in `[0, ∞]`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.FourierMeans.Maximal
noncomputable section

/-- `S^* f (x) = sup_N |S_N f(x)|`, with values in `[0, ∞]`. -/
def Smax (f : T → ℂ) (x : T) : ℝ≥0∞ := ⨆ N, ‖S N f x‖ₑ

/-- `λ(S^* f > t) ≤ (C ‖f‖_p / t)^p` for all `t > 0`. -/
def Weak (p : ℝ) (C : ℝ≥0) (f : T → ℂ) : Prop := ∀ t : ℝ, 0 < t →
  μ₁ {x | ENNReal.ofReal t < Smax f x} ≤
    (C * eLpNorm f (ENNReal.ofReal p) μ₁ / ENNReal.ofReal t) ^ p

lemma Smax_meas (f : T → ℂ) : Measurable (Smax f) :=
  .iSup fun N => (S_cont N f).eNorm.measurable

variable {p : ℝ} {C : ℝ≥0}

/-- If `u_j → f` in the norm, then `S_N u_j → S_N f` uniformly. -/
lemma S_tendsto (hp : 1 ≤ p) {f : T → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ₁) {u : ℕ → C(T, ℂ)}
    (hu : Tendsto (fun j => eLpNorm (f - ⇑(u j)) (ENNReal.ofReal p) μ₁) atTop (𝓝 0)) (N : ℕ) (x : T) :
    Tendsto (fun j => S N (u j) x) atTop (𝓝 (S N f x)) := by
  have p1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [tendsto_iff_edist_tendsto_0]
  have lim : Tendsto (fun j => ((2 * N + 1 : ℕ) : ℝ≥0∞) * eLpNorm (f - ⇑(u j)) (ENNReal.ofReal p) μ₁)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hu (Or.inr (ENNReal.natCast_ne_top (2 * N + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun j => ?_
  have e : edist (S N (u j) x) (S N f x) = ‖S N (f - ⇑(u j)) x‖ₑ := by
    rw [edist_comm, eDist_eq_eNorm_sub, S_sub (hf.integrable p1) (cont_int _)]; rfl
  change edist (S N (u j) x) (S N f x) ≤ _
  rw [e]
  exact (S_le N _ x).trans (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le p1) _)

/-- Step 1. The bound passes from the trigonometric polynomials to all functions. -/
theorem step_one (hp : 1 ≤ p) (h : ∀ u ∈ Trig, Weak p C u) {f : T → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ₁) : Weak p C f := by
  have p1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have p0 : 0 < p := by linarith
  intro t ht
  -- polynomials `u_j → f`
  choose u ut hu using fun j : ℕ => trig_dense p1 ENNReal.ofReal_ne_top hf
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top j))
  have lim : Tendsto (fun j => eLpNorm (f - ⇑(u j)) (ENNReal.ofReal p) μ₁) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => zero_le) fun j => (hu j).le
  -- the sets `A` for the partial sums up to `M`
  let A (M : ℕ) : Set T := {x | ∃ N ≤ M, ENNReal.ofReal t < ‖S N f x‖ₑ}
  have union : {x | ENNReal.ofReal t < Smax f x} = ⋃ M, A M := by
    ext x
    simp only [Smax, mem_ofPred_eq, lt_iSup_iff, A, mem_iUnion]
    exact ⟨fun ⟨N, h⟩ => ⟨N, N, le_rfl, h⟩, fun ⟨_, N, _, h⟩ => ⟨N, h⟩⟩
  have mono : Monotone A := fun M M' hM x ⟨N, hN, h⟩ => ⟨N, hN.trans hM, h⟩
  rw [union, mono.measure_iUnion]
  refine iSup_le fun M => ?_
  let E (j : ℕ) : Set T := {x | ENNReal.ofReal t < Smax (u j) x}
  have mE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const (Smax_meas _)
  have mA : MeasurableSet (A M) := by
    have : A M = ⋃ N ∈ Iic M, {x | ENNReal.ofReal t < ‖S N f x‖ₑ} := by ext; simp [A]
    rw [this]
    exact .biUnion (to_countable _) fun N _ =>
      measurableSet_lt measurable_const (S_cont N f).eNorm.measurable
  -- each point of `A` is in `{S^* u_j > t}` for all large `j`
  have ev : ∀ x ∈ A M, ∀ᶠ j in atTop, x ∈ E j := by
    rintro x ⟨N, -, hN⟩
    filter_upwards [(S_tendsto hp hf lim N x).eNorm.eventually (lt_mem_nhds hN)] with j hj
    exact lt_of_lt_of_le hj (le_iSup (fun N => ‖S N (u j) x‖ₑ) N)
  -- Fatou's lemma for the functions that are 1 on these sets
  have fatou : μ₁ (A M) ≤ liminf (fun j => μ₁ (E j)) atTop := by
    calc μ₁ (A M) = ∫⁻ x, (A M).indicator 1 x ∂μ₁ := (lintegral_indicator_one mA).symm
      _ ≤ ∫⁻ x, liminf (fun j => (E j).indicator (1 : T → ℝ≥0∞) x) atTop ∂μ₁ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ A M
        · rw [indicator_of_mem hx]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [ev x hx] with j hj
          rw [indicator_of_mem hj]
        · rw [indicator_of_notMem hx]; exact zero_le
      _ ≤ liminf (fun j => ∫⁻ x, (E j).indicator 1 x ∂μ₁) atTop :=
        lintegral_liminf_le fun j => measurable_one.indicator (mE j)
      _ = _ := by simp_rw [lintegral_indicator_one (mE _)]
  -- the norms of the `u_j` tend to the norm of `f`
  let P := ENNReal.ofReal p
  let R (a : ℝ≥0∞) : ℝ≥0∞ := (C * (eLpNorm f P μ₁ + a) / ENNReal.ofReal t) ^ p
  have bound (j : ℕ) : μ₁ (E j) ≤ R (eLpNorm (f - ⇑(u j)) P μ₁) := by
    refine (h _ (ut j) t ht).trans ?_
    have : eLpNorm (u j) P μ₁ ≤ eLpNorm f P μ₁ + eLpNorm (f - ⇑(u j)) P μ₁ := by
      conv_lhs => rw [show ⇑(u j) = f - (f - ⇑(u j)) by simp]
      exact eLpNorm_sub_le p1
    unfold R
    gcongr
  have t0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have Rlim : Tendsto (fun j => R (eLpNorm (f - ⇑(u j)) P μ₁)) atTop (𝓝 (R 0)) := by
    refine Tendsto.ennrpow_const p (ENNReal.Tendsto.div_const ?_ (Or.inr t0))
    exact ENNReal.Tendsto.const_mul (tendsto_const_nhds.add lim) (Or.inr ENNReal.coe_ne_top)
  calc _ ≤ _ := fatou
    _ ≤ liminf (fun j => R (eLpNorm (f - ⇑(u j)) P μ₁)) atTop := liminf_le_liminf (.of_forall bound)
    _ = R 0 := Rlim.liminf_eq
    _ = _ := by simp only [R, add_zero]; rfl

/-- `Ω f = limsup |S_N f - f|`. -/
def Ω (f : T → ℂ) (x : T) : ℝ≥0∞ := limsup (fun N => ‖S N f x - f x‖ₑ) atTop

/-- `Ω f ≤ S^*(f - ⇑u) + |f - u|` for a trigonometric polynomial `u`. -/
lemma Ω_le {f : T → ℂ} (hf : Integrable f μ₁) {u : C(T, ℂ)} (hu : u ∈ Trig) (x : T) :
    Ω f x ≤ Smax (f - ⇑u) x + ‖(f - ⇑u) x‖ₑ := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [S_trig hu] with N hN
  have : S N f x - f x = S N (f - ⇑u) x - (f - ⇑u) x := by
    rw [S_sub hf (cont_int u), hN]; simp
  rw [this]
  exact eNorm_sub_le.trans (add_le_add (le_iSup (fun N => ‖S N (f - ⇑u) x‖ₑ) N) le_rfl)

/-- Step 2. Convergence almost everywhere. -/
theorem step_two (hp : 1 ≤ p) (h : ∀ f : T → ℂ, MemLp f (ENNReal.ofReal p) μ₁ → Weak p C f)
    {f : T → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ₁) :
    ∀ᵐ x ∂μ₁, Tendsto (fun N => S N f x) atTop (𝓝 (f x)) := by
  have p1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have p0 : 0 < p := by linarith
  have zero (t : ℝ) (ht : 0 < t) : μ₁ {x | ENNReal.ofReal t < Ω f x} = 0 := by
    let s := ENNReal.ofReal (t / 2)
    have s0 : s ≠ 0 := by simpa [s] using ht
    have st : s + s = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    let R (a : ℝ≥0∞) : ℝ≥0∞ := (C * a / s) ^ p + s⁻¹ ^ p * a ^ p
    have key (ε : ℝ≥0∞) (hε : ε ≠ 0) : μ₁ {x | ENNReal.ofReal t < Ω f x} ≤ R ε := by
      obtain ⟨u, ut, hu⟩ := trig_dense p1 ENNReal.ofReal_ne_top hf hε
      have hd : MemLp (f - ⇑u) (ENNReal.ofReal p) μ₁ :=
        hf.sub (u.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have sub : {x | ENNReal.ofReal t < Ω f x} ⊆
          {x | s < Smax (f - ⇑u) x} ∪ {x | s ≤ ‖(f - ⇑u) x‖ₑ} := by
        intro x hx
        by_contra hn
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hn
        exact absurd ((Ω_le (hf.integrable p1) ut x).trans (add_le_add hn.1 hn.2.le))
          (by rw [st]; exact not_le.mpr hx)
      have cheb := meas_ge_le_mul_pow_eLpNorm_eNorm μ₁ (f := f - ⇑u) (zero_lt_one.trans_le p1).ne'
        ENNReal.ofReal_ne_top s0 (fun h => absurd h ENNReal.ofReal_ne_top)
      rw [ENNReal.toReal_ofReal p0.le] at cheb
      refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · refine (h _ hd (t / 2) (by positivity)).trans ?_
        gcongr
      · refine cheb.trans ?_
        gcongr
    have lim : Tendsto R (𝓝[>] 0) (𝓝 0) := by
      have i : Tendsto (fun a : ℝ≥0∞ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have a1 := (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul i
        (Or.inr (ENNReal.coe_ne_top (r := C)))) (Or.inr s0)).ennrpow_const p
      have a2 := ENNReal.Tendsto.const_mul (a := s⁻¹ ^ p) (i.ennrpow_const p)
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg p0.le (ENNReal.inv_ne_top.mpr s0)))
      simpa [ENNReal.zero_rpow_of_pos p0] using a1.add a2
    refine le_antisymm (ge_of_tendsto lim ?_) (zero_le)
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε (ne_of_gt hε)
  have all : ∀ᵐ x ∂μ₁, ∀ k : ℕ, Ω f x ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    refine ae_all_iff.mpr fun k => ?_
    simpa [ae_iff] using zero (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [all] with x hx
  have z : Ω f x = 0 := by
    have lim := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at lim
    exact le_antisymm (ge_of_tendsto' lim hx) zero_le
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub]
  exact tendsto_of_le_liminf_of_limsup_le (zero_le) z.le

/-- ana.fourier-mean.maximal.proof. If the bound for the largest partial sum holds for all
trigonometric polynomials, then it holds for all functions in `L^p`, and their Fourier series converge
almost everywhere. -/
theorem maximal (hp : 1 ≤ p) (h : ∀ u ∈ Trig, Weak p C u) :
    (∀ f : T → ℂ, MemLp f (ENNReal.ofReal p) μ₁ → Weak p C f) ∧
    ∀ f : T → ℂ, MemLp f (ENNReal.ofReal p) μ₁ →
      ∀ᵐ x ∂μ₁, Tendsto (fun N => S N f x) atTop (𝓝 (f x)) :=
  ⟨fun _ => step_one hp h, fun _ => step_two hp fun _ => step_one hp h⟩

end
end Arche.Lessons.FourierMeans.Maximal
