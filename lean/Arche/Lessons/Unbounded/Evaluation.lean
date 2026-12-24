import Arche.Lessons.Unbounded.Derivative

/-!
# The value at zero

Certificate for `ana.unbounded.eg-evaluation`: an operator that is not closable, and whose adjoint
is not densely defined.
-/

open MeasureTheory Set Filter Topology ComplexConjugate Complex

noncomputable section

namespace Arche.Lessons.Unbounded.Evaluation

open LinearPMap Basics Arche.Lessons.Unbounded.Interval Derivative

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The Hilbert space `L²(0,1)`. -/
abbrev H := L2 (Ioo (0 : ℝ) 1)

/-- The constant function `1`. -/
def one : H := (memLp_const (1 : ℂ)).toLp fun _ => 1

theorem one_ae : one =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => 1 := MemLp.coeFn_toLp _

/-- The pairs `(f, f(0))` for the continuous functions `f` on `[0,1]`. -/
def graphE : Submodule ℂ (H × H) where
  carrier := {p | ∃ F : ℝ → ℂ, ContinuousOn F (Icc 0 1) ∧
    p.1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] F ∧ p.2 = F 0 • one}
  zero_mem' := ⟨fun _ => 0, continuousOn_const, Lp.coeFn_zero _ _ _, by simp⟩
  add_mem' := by
    rintro p q ⟨F, hF, h, e⟩ ⟨G, hG, h', e'⟩
    refine ⟨fun x => F x + G x, hF.add hG, ?_, by rw [Prod.snd_add, e, e', add_smul]⟩
    filter_upwards [Lp.coeFn_add p.1 q.1, h, h'] with t h1 h2 h3
    rw [Prod.fst_add, h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro c p ⟨F, hF, h, e⟩
    refine ⟨fun x => c * F x, continuousOn_const.mul hF, ?_, by rw [Prod.smul_snd, e, smul_smul]⟩
    filter_upwards [Lp.coeFn_smul c p.1, h] with t h1 h2
    rw [Prod.smul_fst, h1, Pi.smul_apply, h2, smul_eq_mul]

/-- The operator `E`: it maps a continuous function on `[0,1]` to the constant `f(0)`. -/
def E : H →ₗ.[ℂ] H := graphE.toLinearPMap

/-- Two continuous functions on `[0,1]` in the same class are equal. -/
theorem eqOn_of_ae {F G : ℝ → ℂ} (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1))
    (h : F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] G) : EqOn F G (Icc 0 1) := by
  rw [restrict_Ioo_eq_restrict_Icc] at h
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h hF hG

theorem mem_E {f h : H} : (f, h) ∈ E.graph ↔ ∃ F : ℝ → ℂ, ContinuousOn F (Icc 0 1) ∧
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] F ∧ h = F 0 • one := by
  rw [E, Submodule.toLinearPMap_graph_eq]
  · rfl
  rintro ⟨f, h⟩ ⟨F, hF, ha, e⟩ (rfl : f = 0)
  have h0 := eqOn_of_ae hF continuousOn_const (ha.symm.trans (Lp.coeFn_zero ℂ 2 _))
    (left_mem_Icc.2 zero_le_one)
  change h = F 0 • one at e
  change h = 0
  rw [e, h0]
  exact zero_smul ℂ one

/-- `E` is densely defined: its domain contains the functions of `W₀(0,1)`. -/
theorem E_dense : Dense (E.domain : Set H) := by
  refine (P_dense openInterval_unit).mono fun f hf => ?_
  obtain ⟨F, -, g, h⟩ := (mem_op_domain _).1 hf
  exact mem_domain_iff.2 ⟨_, mem_E.2 ⟨F, by rw [← closure_unit]; exact h.cont, h.ae, rfl⟩⟩

/-- The function `f_n(x) = max(1 - n x, 0)`, for `n ≥ 1`. -/
def peak (n : ℕ) (x : ℝ) : ℂ := (max (1 - ((n : ℝ) + 1) * x) 0 : ℝ)

theorem peak_continuous (n : ℕ) : Continuous (peak n) := by
  unfold peak
  fun_prop

theorem peak_zero (n : ℕ) : peak n 0 = 1 := by simp [peak]

theorem norm_peak {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ‖peak n x‖ ^ 2 ≤ (Icc 0 ((n : ℝ) + 1)⁻¹).indicator (fun _ => 1) x := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h0 : 0 ≤ max (1 - ((n : ℝ) + 1) * x) 0 := le_max_right _ _
  rw [peak, norm_real, Real.norm_of_nonneg h0]
  by_cases h : x ∈ Icc 0 ((n : ℝ) + 1)⁻¹
  · rw [indicator_of_mem h]
    exact pow_le_one₀ h0 (max_le (sub_le_self _ (by positivity)) zero_le_one)
  · rw [indicator_of_notMem h]
    have h1 : ((n : ℝ) + 1)⁻¹ < x := not_le.1 fun h' => h ⟨hx, h'⟩
    have h2 : 1 < ((n : ℝ) + 1) * x := by
      have := mul_lt_mul_of_pos_left h1 hn
      rwa [mul_inv_cancel₀ hn.ne'] at this
    rw [max_eq_right (by linarith)]
    simp

theorem peak_memLp (n : ℕ) : MemLp (peak n) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine MemLp.of_bound (peak_continuous n).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := (norm_peak (n := n) hx.1.le).trans (indicator_le_self' (fun _ _ => zero_le_one) x)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-- The class of `f_n`. -/
def peakLp (n : ℕ) : H := (peak_memLp n).toLp _

theorem peak_mem (n : ℕ) : (peakLp n, one) ∈ E.graph :=
  mem_E.2 ⟨peak n, (peak_continuous n).continuousOn, MemLp.coeFn_toLp _, by
    rw [peak_zero, one_smul]⟩

/-- `‖f_n‖² ≤ 1/n`. -/
theorem norm_peakLp (n : ℕ) : ‖peakLp n‖ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by
  have h1 : ((‖peakLp n‖ ^ 2 : ℝ) : ℂ) = ((∫ t in Ioo (0 : ℝ) 1, ‖peak n t‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← integral_complex_ofReal]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (peakLp n)).symm.trans ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(peak_memLp n).coeFn_toLp] with t ht
    rw [show (peakLp n) t = peak n t from ht, inner_self_eq_norm_sq_to_K, ofReal_pow]
    rfl
  have hn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hi : IntegrableOn ((Icc 0 ((n : ℝ) + 1)⁻¹).indicator fun _ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    (integrable_const _).indicator measurableSet_Icc
  rw [ofReal_injective h1]
  calc ∫ t in Ioo (0 : ℝ) 1, ‖peak n t‖ ^ 2
      ≤ ∫ t in Ioo (0 : ℝ) 1, (Icc 0 ((n : ℝ) + 1)⁻¹).indicator (fun _ => 1) t := by
        refine integral_mono_ae (peak_memLp n).norm.integrable_sq hi ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact norm_peak ht.1.le
    _ = (volume.real (Ioo (0 : ℝ) 1 ∩ Icc 0 ((n : ℝ) + 1)⁻¹)) := by
        rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ volume.real (Icc 0 ((n : ℝ) + 1)⁻¹) :=
        measureReal_mono inter_subset_right (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    _ = ((n : ℝ) + 1)⁻¹ := by rw [Real.volume_real_Icc_of_le hn, sub_zero]

theorem peak_tendsto : Tendsto peakLp atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n => ‖peakLp n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) norm_peakLp (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 := h.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2

theorem norm_one_ne : one ≠ 0 := by
  intro h
  have h1 : (fun _ : ℝ => (1 : ℂ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => 0 :=
    one_ae.symm.trans (h ▸ Lp.coeFn_zero ℂ 2 _)
  exact one_ne_zero (eqOn_of_ae continuousOn_const continuousOn_const h1
    (left_mem_Icc.2 zero_le_one))

/-- `E` is not closable, by (a) of `ana.unbounded.closed`: `f_n → 0`, but `E f_n = 1`. -/
theorem not_closable : ¬∃ B : H →ₗ.[ℂ] H, B.IsClosed ∧ E ≤ B := by
  intro h
  choose hd e using fun n => Basics.mem_graph.1 (peak_mem n)
  refine norm_one_ne (((Closed.closed E).1.1.1 h) (fun n => ⟨peakLp n, hd n⟩) one peak_tendsto ?_)
  exact tendsto_const_nhds.congr fun n => (e n).symm

theorem inner_one (g : H) : ⟪one, g⟫ = ∫ t in Ioo (0 : ℝ) 1, g t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [one_ae] with t ht
  rw [ht, RCLike.inner_apply, map_one, mul_one]

/-- The adjoint of `E` is `0` on the functions with integral `0`. -/
theorem mem_adjoint {g h : H} :
    (g, h) ∈ E†.graph ↔ ∫ t in Ioo (0 : ℝ) 1, g t = 0 ∧ h = 0 := by
  rw [mem_graph_adjoint E_dense, ← inner_one]
  constructor
  · intro hg
    -- for `f = f_n` the right side tends to `0`
    have h1 : ⟪one, g⟫ = 0 := by
      have hl : Tendsto (fun n => ⟪peakLp n, h⟫) atTop (𝓝 ⟪(0 : H), h⟫) :=
        peak_tendsto.inner tendsto_const_nhds
      rw [inner_zero_left] at hl
      refine tendsto_nhds_unique tendsto_const_nhds (hl.congr fun n => ?_)
      obtain ⟨hd, e⟩ := Basics.mem_graph.1 (peak_mem n)
      rw [← hg ⟨_, hd⟩, e]
    -- so `h` is perpendicular to all continuous functions
    refine ⟨h1, E_dense.eq_zero_of_inner_right (𝕜 := ℂ) fun f => ?_⟩
    intro hf
    obtain ⟨F, -, -, e⟩ := mem_E.1 (E.mem_graph ⟨f, hf⟩)
    rw [← hg ⟨f, hf⟩, e, inner_smul_left, h1, mul_zero]
  · rintro ⟨h1, rfl⟩ f
    obtain ⟨F, -, -, e⟩ := mem_E.1 (E.mem_graph f)
    rw [e, inner_smul_left, h1, mul_zero, inner_zero_right]

/-- **ana.unbounded.eg-evaluation.** The operator `E` on `L²(0,1)` with `E f = f(0)` on the
continuous functions is densely defined and not closable; its adjoint is `0` on the functions with
integral `0`, which are the vectors perpendicular to `1`, and this domain is not dense. -/
theorem evaluation :
    ((E.domain : Set H) = {f : H | ∃ F : ℝ → ℂ, ContinuousOn F (Icc 0 1) ∧
      f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] F}) ∧
    (∀ (f : E.domain) (F : ℝ → ℂ), ContinuousOn F (Icc 0 1) →
      (f : H) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] F →
      E f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => F 0) ∧
    Dense (E.domain : Set H) ∧
    (¬∃ B : H →ₗ.[ℂ] H, B.IsClosed ∧ E ≤ B) ∧
    (E†.domain : Set H) = {g | ∫ t in Ioo (0 : ℝ) 1, g t = 0} ∧
    (∀ g : E†.domain, E† g = 0) ∧
    E†.domain = (Submodule.span ℂ {one})ᗮ ∧
    ¬Dense (E†.domain : Set H) := by
  have hdom : ∀ g : H, g ∈ E†.domain ↔ ∫ t in Ioo (0 : ℝ) 1, g t = 0 := fun g => by
    rw [mem_domain_iff]
    exact ⟨fun ⟨_, h⟩ => (mem_adjoint.1 h).1, fun h => ⟨0, mem_adjoint.2 ⟨h, rfl⟩⟩⟩
  refine ⟨?_, fun f F hF hf => ?_, E_dense, not_closable, Set.ext hdom,
    fun g => (mem_adjoint.1 (E†.mem_graph g)).2, ?_, fun hd => ?_⟩
  · ext f
    refine mem_domain_iff.trans ⟨fun ⟨_, h⟩ => ?_, fun ⟨F, hF, h⟩ => ⟨_, mem_E.2 ⟨F, hF, h, rfl⟩⟩⟩
    obtain ⟨F, hF, h, -⟩ := mem_E.1 h
    exact ⟨F, hF, h⟩
  · have e : E f = F 0 • one :=
      mem_graph_snd_inj E (E.mem_graph f) (mem_E.2 ⟨F, hF, hf, rfl⟩) rfl
    rw [e]
    filter_upwards [Lp.coeFn_smul (F 0) one, one_ae] with t h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  · ext g
    rw [hdom, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_one]
  · refine norm_one_ne (hd.eq_zero_of_inner_right (𝕜 := ℂ) fun g => ?_)
    intro hg
    rw [← inner_conj_symm, inner_one, (hdom g).1 hg, _root_.map_zero]

end Arche.Lessons.Unbounded.Evaluation
