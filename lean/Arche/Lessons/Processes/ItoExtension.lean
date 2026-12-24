import Arche.Lessons.Processes.SimpleIntegral
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

/-!
Parts (a) and (b) of `prob.processes.ito`: the integral on the closure of the simple processes, and
bounded processes with continuous paths.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.ItoExtension
open Brownian.Shared Brownian.StoppingTimes SimpleIntegral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### Step 1: the integral is linear -/

/-- By a common refinement `c H + K` is simple, and all sums over the partitions are linear. -/
theorem combine (c : ℝ) (H K : Simple B P T) :
    ∃ L : Simple B P T, ∀ G ω, L.sum G ω = c * H.sum G ω + K.sum G ω := by
  have le (H : Simple B P T) (k) : H.t k ≤ T := by
    have := H.mono.monotone (Fin.le_last k); rwa [H.last] at this
  obtain ⟨L, hL⟩ := exists_simple (B := B) (P := P) (T := T) (ι := Fin H.m ⊕ Fin K.m)
    (Sum.elim (fun i => H.t i.castSucc) fun i => K.t i.castSucc)
    (Sum.elim (fun i => H.t i.succ) fun i => K.t i.succ)
    (by rintro (i | i); exacts [(H.mono i.castSucc_lt_succ).le, (K.mono i.castSucc_lt_succ).le])
    (by rintro (i | i); exacts [le H _, le K _])
    (Sum.elim (fun i ω => c * H.ξ i ω) K.ξ)
    (by rintro (i | i); exacts [(H.meas i).const_mul c, K.meas i]) (by
      rintro (i | i)
      · obtain ⟨C, hC⟩ := H.bdd i
        exact ⟨|c| * C, fun ω => by
          simp only [Sum.elim_inl, abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)⟩
      · exact K.bdd i)
  refine ⟨L, fun G ω => ?_⟩
  rw [hL, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Simple.sum, Finset.mul_sum, mul_assoc]

theorem int_eq (H : Simple B P T) (ω : Ω) : H.int ω = H.sum (fun u => B u ω) ω := rfl

/-- If two simple processes are equal almost everywhere, then so are their integrals. -/
theorem int_congr (h : IsBrownian B P) {H K : Simple B P T} (e : H.fn =ᵐ[space T P] K.fn) :
    H.int =ᵐ[P] K.int := by
  obtain ⟨L, hL⟩ := combine (-1) H K
  have h0 : ∫ ω, L.int ω ^ 2 ∂P = 0 := by
    rw [L.isometry h, ← integral_zero (ℝ × Ω) ℝ (μ := space T P)]
    refine integral_congr_ae ?_
    filter_upwards [e] with z hz
    rw [L.fn_eq, hL, ← H.fn_eq, ← K.fn_eq, hz]; ring
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (L.memLp_int h).integrable_sq] at h0
  filter_upwards [h0] with ω hω
  have : L.int ω = 0 := by simpa using hω
  rw [int_eq, hL, ← int_eq, ← int_eq] at this
  linarith

/-- The classes of the simple processes in `L²([0,T] × Ω)`. -/
noncomputable def simples (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 (space T P)) where
  carrier := {f | ∃ H : Simple B P T, f =ᵐ[space T P] H.fn}
  add_mem' := by
    rintro f g ⟨H, hH⟩ ⟨K, hK⟩
    obtain ⟨L, hL⟩ := combine 1 H K
    refine ⟨L, ?_⟩
    filter_upwards [hH, hK, Lp.coeFn_add f g] with z h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2, L.fn_eq, hL, ← H.fn_eq, ← K.fn_eq, one_mul]
  zero_mem' := by
    obtain ⟨L, hL⟩ := exists_simple (B := B) (P := P) (T := T) (ι := Empty) nofun nofun nofun nofun
      nofun nofun nofun
    refine ⟨L, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (space T P)] with z hz
    rw [hz, L.fn_eq, hL]; simp
  smul_mem' := by
    rintro c f ⟨H, hH⟩
    obtain ⟨L, hL⟩ := combine (c - 1) H H
    refine ⟨L, ?_⟩
    filter_upwards [hH, Lp.coeFn_smul c f] with z h1 h3
    rw [h3, Pi.smul_apply, h1, L.fn_eq, hL, ← H.fn_eq, smul_eq_mul]; ring

/-- `𝓗`: the closure of the simple processes in `L²([0,T] × Ω)`. -/
noncomputable abbrev closed (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) : Submodule ℝ (Lp ℝ 2 (space T P)) :=
  (simples B P T).topologicalClosure

/-- The class of a simple process in `𝓗`. -/
noncomputable def cls (h : IsBrownian B P) (H : Simple B P T) : closed B P T :=
  ⟨(H.memLp_fn h).toLp, Submodule.le_topologicalClosure _ ⟨H, (H.memLp_fn h).coeFn_toLp⟩⟩

theorem norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun z => by simp [sq])

theorem norm_sq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]

/-- The integral as a linear map on the simple processes. -/
noncomputable def simpleInt (h : IsBrownian B P) (T : ℝ≥0) : simples B P T →ₗ[ℝ] Lp ℝ 2 P where
  toFun f := (f.2.choose.memLp_int h).toLp
  map_add' f g := by
    obtain ⟨L, hL⟩ := combine 1 f.2.choose g.2.choose
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    have e : (f + g).2.choose.fn =ᵐ[space T P] L.fn := by
      filter_upwards [f.2.choose_spec, g.2.choose_spec, (f + g).2.choose_spec,
        Lp.coeFn_add f.1 g.1] with z h1 h2 h3 h4
      rw [← h3, L.fn_eq, hL, ← Simple.fn_eq, ← Simple.fn_eq, ← h1, ← h2, one_mul]
      exact h4
    filter_upwards [int_congr h e] with ω hω
    rw [hω, Pi.add_apply, int_eq, hL, ← int_eq, ← int_eq, one_mul]
  map_smul' c f := by
    obtain ⟨L, hL⟩ := combine (c - 1) f.2.choose f.2.choose
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    have e : (c • f).2.choose.fn =ᵐ[space T P] L.fn := by
      filter_upwards [f.2.choose_spec, (c • f).2.choose_spec, Lp.coeFn_smul c f.1] with z h1 h3 h4
      rw [← h3, L.fn_eq, hL, ← Simple.fn_eq, ← h1]
      refine h4.trans ?_
      rw [Pi.smul_apply, smul_eq_mul]; ring
    filter_upwards [int_congr h e] with ω hω
    rw [hω, Pi.smul_apply, int_eq, hL, ← int_eq, smul_eq_mul]; ring

/-! ### Step 2: extension to the closure -/

/-- The simple processes inside their closure. -/
noncomputable def incl (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) :
    simples B P T →ₗ[ℝ] closed B P T :=
  Submodule.inclusion (Submodule.le_topologicalClosure _)

theorem denseRange_incl : DenseRange (incl B P T) :=
  (denseRange_inclusion_iff (Submodule.le_topologicalClosure _)).2 le_rfl

theorem norm_simpleInt (h : IsBrownian B P) (f : simples B P T) :
    ‖simpleInt h T f‖ = ‖incl B P T f‖ := by
  have e : ‖simpleInt h T f‖ ^ 2 = ‖f.1‖ ^ 2 := by
    rw [norm_sq]
    refine (integral_congr_ae ?_).trans ((f.2.choose.isometry h).trans ?_)
    · filter_upwards [(f.2.choose.memLp_int h).coeFn_toLp] with ω hω
      exact congrArg (· ^ 2) hω
    · rw [norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [f.2.choose_spec] with z hz
      rw [hz]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

/-- The integral `∫₀ᵀ H dB` for `H ∈ 𝓗`. -/
noncomputable def integral (h : IsBrownian B P) (T : ℝ≥0) : closed B P T →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (simpleInt h T).extendOfIsometry (e := incl B P T) denseRange_incl (norm_simpleInt h)

theorem cls_eq (h : IsBrownian B P) (H : Simple B P T) :
    cls h H = incl B P T ⟨(H.memLp_fn h).toLp, ⟨H, (H.memLp_fn h).coeFn_toLp⟩⟩ := rfl

/-- For simple processes the integral is the sum. -/
theorem integral_cls (h : IsBrownian B P) (H : Simple B P T) :
    integral h T (cls h H) = (H.memLp_int h).toLp := by
  rw [cls_eq, integral, LinearMap.extendOfIsometry_eq]
  have hm : (H.memLp_fn h).toLp ∈ simples B P T := ⟨H, (H.memLp_fn h).coeFn_toLp⟩
  refine (MemLp.toLp_eq_toLp_iff (hm.choose.memLp_int h) _).2 (int_congr h ?_)
  exact hm.choose_spec.symm.trans (H.memLp_fn h).coeFn_toLp

theorem denseRange_cls (h : IsBrownian B P) : DenseRange (cls h : Simple B P T → closed B P T) := by
  refine denseRange_incl.mono ?_
  rintro _ ⟨⟨f, H, hH⟩, rfl⟩
  refine ⟨H, Subtype.ext ?_⟩
  exact Lp.ext ((H.memLp_fn h).coeFn_toLp.trans hH.symm)

/-- The values of the integral have the mean `0`. -/
theorem mean_integral (h : IsBrownian B P) (f : closed B P T) : ∫ ω, integral h T f ω ∂P = 0 := by
  have := h.isProbabilityMeasure
  have c : Continuous fun f : closed B P T => ∫ ω, integral h T f ω ∂P := by
    have e (g : Lp ℝ 2 P) : ∫ ω, g ω ∂P =
        inner ℝ ((memLp_const (1 : ℝ)).toLp : Lp ℝ 2 P) g := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 P).coeFn_toLp] with ω hω
      rw [hω]; simp
    simp_rw [e]
    exact continuous_const.inner (integral h T).continuous
  refine (denseRange_cls h).induction_on (p := fun f => ∫ ω, integral h T f ω ∂P = 0) f
    (isClosed_eq c continuous_const) fun H => ?_
  rw [integral_cls, ← H.mean_int h]
  exact integral_congr_ae (H.memLp_int h).coeFn_toLp

/-- There is only one linear map with these two properties. -/
theorem integral_unique (h : IsBrownian B P) (J : closed B P T →ₗ[ℝ] Lp ℝ 2 P)
    (h1 : ∀ H : Simple B P T, J (cls h H) = (H.memLp_int h).toLp)
    (h2 : ∀ f : closed B P T, ∫ ω, J f ω ^ 2 ∂P = ∫ z, (f : Lp ℝ 2 (space T P)) z ^ 2 ∂space T P) :
    J = (integral h T).toLinearMap := by
  have n (f) : ‖J f‖ = ‖f‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq, h2 f, ← norm_sq]; rfl
  let J' : closed B P T →ₗᵢ[ℝ] Lp ℝ 2 P := ⟨J, n⟩
  have e : (J' : closed B P T → Lp ℝ 2 P) = integral h T :=
    (denseRange_cls h).equalizer J'.continuous (integral h T).continuous
      (funext fun H => (h1 H).trans (integral_cls h H).symm)
  exact LinearMap.ext fun f => congrFun e f

end Arche.Lessons.Processes.ItoExtension
