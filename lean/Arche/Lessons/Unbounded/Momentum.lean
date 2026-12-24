import Arche.Lessons.Unbounded.Derivative
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The operator of the derivative on three intervals

Certificate for `ana.unbounded.momentum.proof`: boundary terms decide. The first three steps are in
`Derivative.lean`, for every open interval; here are the last three and the theorem.
-/

open MeasureTheory Set Filter Topology ComplexConjugate Complex

noncomputable section

namespace Arche.Lessons.Unbounded.Momentum

open LinearPMap Basics Arche.Lessons.Unbounded.Interval Derivative Deficiency

local notation "⟪" x ", " y "⟫" => inner ℂ x y

section Exponentials

variable {S : Set ℝ} (hS : OpenInterval S)

theorem hasDerivAt_exp (μ : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (μ * t)) (μ * cexp (μ * x)) x := by
  have h := ((hasDerivAt_id (x : ℂ)).const_mul μ).cexp.comp_ofReal
  simpa [mul_comm] using h

theorem continuous_exp (μ : ℂ) : Continuous fun t : ℝ => cexp (μ * t) := by fun_prop

include hS in
/-- If the function `e^{μ x}` is square-integrable, it is in `W(S)`, with the derivative
`μ e^{μ x}`. -/
theorem prim_exp {μ : ℂ} (hm : MemLp (fun t : ℝ => cexp (μ * t)) 2 (volume.restrict S)) :
    Prim S (fun t : ℝ => cexp (μ * t)) (hm.toLp _) (μ • hm.toLp _) := by
  refine ⟨(continuous_exp μ).continuousOn, hm.coeFn_toLp, fun x hx y hy _ => ?_⟩
  have e : ∫ t in x..y, (μ • hm.toLp _ : L2 S) t = ∫ t in x..y, μ * cexp (μ * t) := by
    refine integral_congr hS ?_ hx hy
    filter_upwards [Lp.coeFn_smul μ (hm.toLp _), hm.coeFn_toLp] with t h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  rw [e]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_exp μ t)
    ((continuous_const.mul (continuous_exp μ)).intervalIntegrable x y)).symm

include hS in
/-- Step 4. The equation `f' = μ f`: then `(e^{-μ x} f)' = 0`, so `f = c e^{μ x}`. -/
theorem solve_ode {μ : ℂ} {F : ℝ → ℂ} {f : L2 S} (h : Prim S F f (μ • f)) {x y : ℝ}
    (hx : x ∈ closure S) (hy : y ∈ closure S) :
    F y * cexp (-μ * y) = F x * cexp (-μ * x) := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (not_le.1 hxy).le).symm
  have hsub : Icc x y ⊆ closure S := hS.closure_conn.out hx hy
  have hmem : MemLp (fun t => μ * F t) 2 (volume.restrict S) :=
    ((memLp_congr_ae h.ae).1 (Lp.memLp f)).const_mul μ
  have hp := Interval.parts hxy (F := F) (f := fun t => μ * F t)
    (G := fun t : ℝ => cexp (-μ * t)) (g := fun t : ℝ => -μ * cexp (-μ * t))
    (intervalIntegrable hS hmem hx hy)
    ((continuous_const.mul (continuous_exp (-μ))).intervalIntegrable x y)
    (fun t ht => by
      rw [h.eq_le hx (hsub ht) ht.1]
      refine integral_congr hS ?_ hx (hsub ht)
      filter_upwards [Lp.coeFn_smul μ f, h.ae] with s h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul])
    (fun t _ => (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_exp (-μ) s)
      ((continuous_const.mul (continuous_exp (-μ))).intervalIntegrable x t)).symm)
  have hz : ∀ t : ℝ, μ * F t * cexp (-μ * t) + F t * (-μ * cexp (-μ * t)) = 0 := fun t => by ring
  simp only [hz, intervalIntegral.integral_zero] at hp
  exact sub_eq_zero.1 hp.symm

include hS in
theorem solve_ode' {μ : ℂ} {F : ℝ → ℂ} {f : L2 S} (h : Prim S F f (μ • f)) {x y : ℝ}
    (hx : x ∈ closure S) (hy : y ∈ closure S) :
    F y = F x * cexp (-μ * x) * cexp (μ * y) := by
  rw [← solve_ode hS h hx hy, mul_assoc, ← Complex.exp_add]
  simp

/-- The equation `Q f = c f` says `f' = i c f`. -/
theorem mem_eigen_op {L : Submodule ℂ (ℝ → ℂ)} {c : ℂ} {f : L2 S} :
    f ∈ eigen (op hS L) c ↔ ∃ F ∈ L, Prim S F f ((I * c) • f) := by
  refine (mem_op hS).trans ⟨?_, fun ⟨F, hF, h⟩ => ⟨F, hF, _, h, ?_⟩⟩
  · rintro ⟨F, hF, g, h, e⟩
    refine ⟨F, hF, ?_⟩
    have : g = (I * c) • f := by
      have e' : c • f = (-I) • g := e
      rw [mul_smul, e', smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    rwa [← this]
  · change c • f = _
    rw [smul_smul, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

/-- Step 4. If `e^{icx}` is square-integrable, the solutions of `Q f = c f` have dimension one. -/
theorem rank_eq_one {c : ℂ}
    (hm : MemLp (fun t : ℝ => cexp (I * c * t)) 2 (volume.restrict S)) :
    Module.rank ℂ (eigen (Q hS) c) = 1 := by
  have hp := prim_exp hS hm
  have hv : hm.toLp _ ∈ eigen (Q hS) c := (mem_eigen_op hS).2 ⟨_, trivial, hp⟩
  obtain ⟨x, hx⟩ := hS.nonempty
  have hx' := subset_closure hx
  rw [Module.rank_eq_one_iff_finrank_eq_one, finrank_eq_one_iff_of_ne_zero' (⟨_, hv⟩ :
    eigen (Q hS) c) ?_]
  · rintro ⟨f, hf⟩
    obtain ⟨F, -, hF⟩ := (mem_eigen_op hS).1 hf
    refine ⟨F x * cexp (-(I * c) * x), Subtype.ext (Lp.ext ?_)⟩
    change ((F x * cexp (-(I * c) * x)) • hm.toLp _ : L2 S) =ᵐ[volume.restrict S] f
    filter_upwards [Lp.coeFn_smul (F x * cexp (-(I * c) * x)) (hm.toLp _), hm.coeFn_toLp, hF.ae,
      ae_restrict_mem hS.isOpen.measurableSet] with t h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul, solve_ode' hS hF hx' (subset_closure h4)]
  · intro h0
    have h1 : hm.toLp _ = 0 := congrArg Subtype.val h0
    rw [h1, smul_zero] at hp
    have h2 := hp.eqOn hS (Prim.zero hS) hx'
    exact Complex.exp_ne_zero _ h2

end Exponentials

/-! ### The half-line and the unit interval -/

theorem openInterval_real : OpenInterval (univ : Set ℝ) :=
  ⟨isOpen_univ, ordConnected_univ, univ_nonempty⟩

theorem openInterval_half : OpenInterval (Ioi (0 : ℝ)) :=
  ⟨isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi⟩

/-- `e^{μ x}` is square-integrable on the half-line if the real part of `μ` is negative. -/
theorem memLp_exp_half {μ : ℂ} (hμ : μ.re < 0) :
    MemLp (fun t : ℝ => cexp (μ * t)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_exp μ).aestronglyMeasurable]
  have h := exp_neg_integrableOn_Ioi 0 (b := -(2 * μ.re)) (by linarith)
  refine h.congr (Eventually.of_forall fun t => ?_)
  change Real.exp (- -(2 * μ.re) * t) = ‖cexp (μ * t)‖ ^ 2
  rw [Complex.norm_exp, ← Real.exp_natCast_mul]
  congr 1
  simp
  ring

/-- Continuous functions are square-integrable on `(0,1)`. -/
theorem memLp_unit {u : ℝ → ℂ} (hu : Continuous u) :
    MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hu.continuousOn
  refine MemLp.of_bound hu.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

/-- Step 4. On the half-line `Q f = -i f` has only the solution `0`: the function `c e^x` is not
square-integrable for `c ≠ 0`. -/
theorem eigen_half : eigen (Q openInterval_half) (-I) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨F, -, hF⟩ := (mem_eigen_op _).1 hf
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
  have hF' : ∀ t ∈ Ioi (0 : ℝ), F t = F 0 * cexp t := by
    intro t ht
    have h := solve_ode' openInterval_half hF h0 (subset_closure ht)
    rw [h, mul_neg, I_mul_I, neg_neg]
    simp
  have hm : MemLp (fun _ : ℝ => F 0) 2 (volume.restrict (Ioi 0)) := by
    refine ((memLp_congr_ae hF.ae).1 (Lp.memLp f)).mono aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hF' t ht, norm_mul, Complex.norm_exp, ofReal_re]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (le_of_lt ht))
  rw [memLp_const_iff ENNReal.ofNat_ne_top] at hm
  have hF0 : F 0 = 0 := hm.resolve_right (by simp)
  refine Lp.ext ?_
  filter_upwards [hF.ae, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ))),
    ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3
  rw [h1, h2, hF' t h3, hF0, zero_mul]
  rfl

/-- The condition `F(1) = θ F(0)`. -/
def twisted (θ : ℂ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {F | F 1 = θ * F 0}
  zero_mem' := by simp
  add_mem' {F G} hF hG := by
    change F 1 + G 1 = θ * (F 0 + G 0)
    rw [show F 1 = θ * F 0 from hF, show G 1 = θ * G 0 from hG]; ring
  smul_mem' c F hF := by
    change c * F 1 = θ * (c * F 0)
    rw [show F 1 = θ * F 0 from hF]; ring

/-- `P_θ f = -i f'` on the functions in `W(0,1)` with `f(1) = θ f(0)`. -/
def Pθ (θ : ℂ) : L2 (Ioo (0 : ℝ) 1) →ₗ.[ℂ] L2 (Ioo (0 : ℝ) 1) := op openInterval_unit (twisted θ)

/-- Step 1 on the unit interval. -/
theorem step_one_unit {F G : ℝ → ℂ} {f f' g g' : L2 (Ioo (0 : ℝ) 1)}
    (hF : Prim (Ioo 0 1) F f f') (hG : Prim (Ioo 0 1) G g g') :
    ⟪(-I) • f', g⟫ - ⟪f, (-I) • g'⟫ = I * (conj (F 1) * G 1 - conj (F 0) * G 0) := by
  rw [← boundary_unit hF hG, inner_smul_left, inner_smul_right, _root_.map_neg, conj_I]
  ring

theorem conj_mul_of_norm {θ : ℂ} (h : ‖θ‖ = 1) : conj θ * θ = 1 := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, h]; simp

theorem P_le_Pθ (θ : ℂ) : P openInterval_unit ≤ Pθ θ := by
  refine op_mono _ fun F hF => ?_
  have h : ∀ x ∈ ({0, 1} : Set ℝ), F x = 0 := frontier_unit ▸ hF
  change F 1 = θ * F 0
  rw [h 0 (by simp), h 1 (by simp), mul_zero]

/-- Step 5. `P_θ` is self-adjoint for `|θ| = 1`. -/
theorem Pθ_isSelfAdjoint {θ : ℂ} (hθ : ‖θ‖ = 1) : IsSelfAdjoint (Pθ θ) := by
  have hc := conj_mul_of_norm hθ
  have hd : Dense ((Pθ θ).domain : Set (L2 (Ioo (0 : ℝ) 1))) :=
    (P_dense openInterval_unit).mono (P_le_Pθ θ).1
  -- the boundary terms cancel, so `P_θ` is symmetric
  have hs : Symmetric (Pθ θ) := by
    refine ⟨hd, fun f g => ?_⟩
    obtain ⟨F, hF, f', h, e⟩ := (mem_op _).1 ((Pθ θ).mem_graph f)
    obtain ⟨G, hG, g', h', e'⟩ := (mem_op _).1 ((Pθ θ).mem_graph g)
    rw [e, e', ← sub_eq_zero, step_one_unit h h', show F 1 = θ * F 0 from hF,
      show G 1 = θ * G 0 from hG, _root_.map_mul]
    linear_combination (I * conj (F 0) * G 0) * hc
  refine isSelfAdjoint_of_domain hs fun g hg => ?_
  -- the function `1 + (θ - 1) x` shows the condition for `g ∈ D(P_θ*)`
  have h1 : (g, (Pθ θ)† ⟨g, hg⟩) ∈ (Pθ θ)†.graph := (Pθ θ)†.mem_graph ⟨g, hg⟩
  have h2 : (g, (Pθ θ)† ⟨g, hg⟩) ∈ (Q openInterval_unit).graph := by
    rw [← P_adjoint]
    exact le_graph_of_le (adjoint_anti (P_dense openInterval_unit) (P_le_Pθ θ)) h1
  obtain ⟨G, g', hG, e⟩ := (mem_Q _).1 h2
  obtain ⟨f, f', hF, -⟩ := prim_of_hasDerivAt (F := fun x : ℝ => 1 + (θ - 1) * x)
    (F' := fun _ => θ - 1) (fun x => by
      have := (((hasDerivAt_id (x : ℂ)).const_mul (θ - 1)).const_add 1).comp_ofReal
      simpa using this) continuous_const
  obtain ⟨hf, e1⟩ := Basics.mem_graph.1 ((mem_op openInterval_unit (L := twisted θ)).2
    ⟨_, by change 1 + (θ - 1) * ((1 : ℝ) : ℂ) = θ * (1 + (θ - 1) * ((0 : ℝ) : ℂ)); simp,
      f', hF, rfl⟩)
  have h3 := (mem_graph_adjoint hd).1 h1 ⟨f, hf⟩
  have e1' : Pθ θ ⟨f, hf⟩ = (-I) • f' := e1
  rw [e1', e, ← sub_eq_zero, step_one_unit hF hG] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left I_ne_zero
  simp only [ofReal_one, ofReal_zero, mul_one, mul_zero, add_zero, add_sub_cancel, map_one,
    one_mul] at h4
  refine (mem_op_domain _).2 ⟨G, ?_, g', hG⟩
  change G 1 = θ * G 0
  linear_combination θ * h4 - G 1 * hc

/-- Step 5. Every self-adjoint extension of `P` on `(0,1)` is one of the operators `P_θ`. -/
theorem eq_Pθ {B : L2 (Ioo (0 : ℝ) 1) →ₗ.[ℂ] L2 (Ioo (0 : ℝ) 1)} (hB : IsSelfAdjoint B)
    (hPB : P openInterval_unit ≤ B) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ B = Pθ θ := by
  have hPd := P_dense openInterval_unit
  have hBe : B† = B := isSelfAdjoint_def.1 hB
  have hBs := symmetric_of_isSelfAdjoint hB
  have hBQ : B ≤ Q openInterval_unit := by
    have h := adjoint_anti hPd hPB
    rwa [hBe, P_adjoint] at h
  have hB' : ∀ f : B.domain, ∃ F f', Prim (Ioo 0 1) F f f' ∧ B f = (-I) • f' := fun f =>
    (mem_Q _).1 (le_graph_of_le hBQ (B.mem_graph f))
  -- `B ≠ P`, because `P* ≠ P`
  obtain ⟨f, F, f', hF, e, hne⟩ : ∃ (f : B.domain) (F : ℝ → ℂ) (f' : _), Prim (Ioo 0 1) F f f' ∧
      B f = (-I) • f' ∧ ¬(F 0 = 0 ∧ F 1 = 0) := by
    by_contra hcon
    have hle : B ≤ P openInterval_unit := by
      rw [← le_graph_iff]
      rintro ⟨f, h⟩ hf
      obtain ⟨hd, rfl⟩ := Basics.mem_graph.1 hf
      obtain ⟨F, f', hF, e⟩ := hB' ⟨f, hd⟩
      have h0 : F 0 = 0 ∧ F 1 = 0 := by
        by_contra hn
        exact hcon ⟨⟨f, hd⟩, F, f', hF, e, hn⟩
      refine (mem_P _).2 ⟨F, fun x hx => ?_, f', hF, e⟩
      rw [frontier_unit] at hx
      rcases hx with rfl | rfl
      exacts [h0.1, h0.2]
    have hBP : B = P openInterval_unit := le_antisymm hle hPB
    have hPQ : P openInterval_unit = Q openInterval_unit := by
      rw [← P_adjoint, ← hBP, hBe]
    obtain ⟨g, g', hG, -⟩ := prim_of_hasDerivAt (F := fun _ => 1) (F' := fun _ => 0)
      (fun x => hasDerivAt_const x 1) continuous_const
    have h1 : (g, (-I) • g') ∈ (P openInterval_unit).graph := by
      rw [hPQ]; exact (mem_Q _).2 ⟨_, g', hG, rfl⟩
    obtain ⟨G, hG0, g'', hG', -⟩ := (mem_P _).1 h1
    have h2 := hG.eqOn openInterval_unit hG' (x := 0)
      (by rw [closure_unit]; exact left_mem_Icc.2 zero_le_one)
    rw [hG0 0 (by rw [frontier_unit]; simp)] at h2
    exact one_ne_zero h2
  have pair : ∀ (g : B.domain) (G : ℝ → ℂ) (g' : _), Prim (Ioo 0 1) G g g' → B g = (-I) • g' →
      conj (F 1) * G 1 = conj (F 0) * G 0 := by
    intro g G g' hG e'
    have h := hBs.inner_eq f g
    rw [e, e', ← sub_eq_zero, step_one_unit hF hG] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left I_ne_zero)
  have hnorm : ‖F 1‖ = ‖F 0‖ := by
    have h := pair f F f' hF e
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, ofReal_inj, normSq_eq_norm_sq,
      normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have h0 : F 0 ≠ 0 := fun h => hne ⟨h, norm_eq_zero.1 (by rw [hnorm, h, norm_zero])⟩
  have hθ : ‖F 1 / F 0‖ = 1 := by
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.2 h0)]
  refine ⟨F 1 / F 0, hθ, ?_⟩
  have hc := conj_mul_of_norm hθ
  have hF1 : F 1 = F 1 / F 0 * F 0 := (div_mul_cancel₀ _ h0).symm
  have hle : B ≤ Pθ (F 1 / F 0) := by
    rw [← le_graph_iff]
    rintro ⟨g, h⟩ hg
    obtain ⟨hd, rfl⟩ := Basics.mem_graph.1 hg
    obtain ⟨G, g', hG, e'⟩ := hB' ⟨g, hd⟩
    refine (mem_op _).2 ⟨G, ?_, g', hG, e'⟩
    have h1 := pair ⟨g, hd⟩ G g' hG e'
    rw [hF1, _root_.map_mul] at h1
    have h2 : conj (F 0) ≠ 0 := (_root_.map_ne_zero _).2 h0
    have h3 : conj (F 1 / F 0) * G 1 = G 0 := mul_left_cancel₀ h2 (by linear_combination h1)
    change G 1 = F 1 / F 0 * G 0
    linear_combination F 1 / F 0 * h3 - G 1 * hc
  refine le_antisymm hle ?_
  have h := adjoint_anti hB.dense_domain hle
  rwa [hBe, isSelfAdjoint_def.1 (Pθ_isSelfAdjoint hθ)] at h

/-! ### Step 6. The eigenvalues -/

/-- The function `e^{i(α + 2πk)x}` in `L²(0,1)`. -/
def wave (α : ℝ) (k : ℤ) : L2 (Ioo (0 : ℝ) 1) :=
  (memLp_unit (continuous_exp (I * ((α : ℂ) + 2 * Real.pi * k)))).toLp _

theorem wave_ae (α : ℝ) (k : ℤ) : wave α k =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
    fun x : ℝ => cexp (I * ((α : ℂ) + 2 * Real.pi * k) * x) := MemLp.coeFn_toLp _

theorem exp_period (α : ℝ) (k : ℤ) :
    cexp (I * ((α : ℂ) + 2 * Real.pi * k)) = cexp (I * α) :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by ring⟩

/-- Step 6. These functions are eigenvectors. -/
theorem wave_mem (α : ℝ) (k : ℤ) :
    wave α k ∈ eigen (Pθ (cexp (I * α))) ((α : ℂ) + 2 * Real.pi * k) := by
  refine (mem_eigen_op _).2 ⟨_, ?_, prim_exp openInterval_unit _⟩
  change cexp (_ * ((1 : ℝ) : ℂ)) = _ * cexp (_ * ((0 : ℝ) : ℂ))
  rw [ofReal_one, ofReal_zero, mul_one, mul_zero, Complex.exp_zero, mul_one, exp_period]

/-- Step 6. There are no other eigenvalues. -/
theorem eigenvalue {α : ℝ} {l : ℂ} {f : L2 (Ioo (0 : ℝ) 1)} (hf : f ≠ 0)
    (h : f ∈ eigen (Pθ (cexp (I * α))) l) : ∃ k : ℤ, l = (α : ℂ) + 2 * Real.pi * k := by
  obtain ⟨F, hF1, hF⟩ := (mem_eigen_op _).1 h
  have m0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_unit]; exact left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_unit]; exact right_mem_Icc.2 zero_le_one
  have hs : ∀ t ∈ closure (Ioo (0 : ℝ) 1), F t = F 0 * cexp (I * l * t) := fun t ht => by
    rw [solve_ode' openInterval_unit hF m0 ht]; simp
  have h0 : F 0 ≠ 0 := by
    intro h0
    refine hf (Lp.ext ?_)
    filter_upwards [hF.ae, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
    rw [h1, h2, hs t (subset_closure h3), h0, zero_mul]
    rfl
  have h2 : cexp (I * l) = cexp (I * α) := by
    have h3 := hs 1 m1
    rw [show F 1 = cexp (I * α) * F 0 from hF1, ofReal_one, mul_one] at h3
    exact mul_left_cancel₀ h0 (by linear_combination -h3)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  exact ⟨k, mul_left_cancel₀ I_ne_zero (by linear_combination hk)⟩

theorem inner_wave (α : ℝ) (k : ℤ) (h : L2 (Ioo (0 : ℝ) 1)) :
    ⟪wave α k, h⟫ = ∫ t in Ioo (0 : ℝ) 1, cexp (-(I * ((α : ℂ) + 2 * Real.pi * k)) * t) * h t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wave_ae α k] with t ht
  rw [ht, RCLike.inner_apply, mul_comm, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofNat]

/-- Step 6. The functions are orthonormal. -/
theorem wave_orthonormal (α : ℝ) : Orthonormal ℂ (wave α) := by
  rw [orthonormal_iff_ite]
  intro j k
  have e : ⟪wave α j, wave α k⟫ =
      ∫ t in (0 : ℝ)..1, cexp (2 * Real.pi * I * ((k - j : ℤ) : ℂ) * t) := by
    rw [inner_wave, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [wave_ae α k] with t ht
    rw [ht, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  split_ifs with hjk
  · subst hjk
    simp
  · have hne : (2 * Real.pi * I * ((k - j : ℤ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hjk)))
    rw [integral_exp_mul_complex hne, ofReal_one, ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero, mul_comm, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Step 6. A function perpendicular to all of them is `0`: multiply by `e^{-iαx}` and use that the
functions `e^{2πikx}` span a dense subspace, here in the form of Parseval's identity. -/
theorem wave_complete (α : ℝ) : (Submodule.span ℂ (range (wave α)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro h hh
  let u : ℝ → ℂ := fun t => cexp (-(I * α) * t) * h t
  have hnorm : ∀ t : ℝ, ‖cexp (-(I * α) * t)‖ = 1 := fun t => by
    rw [Complex.norm_exp]; simp
  have hu : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine (Lp.memLp h).of_le ((continuous_exp _).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable h)) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, hnorm, one_mul]
  have hc : ∀ n : ℤ, AddCircle.fourierCoeffOn zero_lt_one u n = 0 := by
    intro n
    have h1 : ⟪wave α n, h⟫ = 0 := hh _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, smul_eq_zero]
    right
    rw [← h1, inner_wave]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 := AddCircle.tsum_sq_fourierCoeffOn zero_lt_one hu
  simp only [hc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero,
    sub_zero, inv_one, one_smul] at h2
  rw [intervalIntegral.integral_of_le zero_le_one, eq_comm, integral_eq_zero_iff_of_nonneg
    (fun t => sq_nonneg _) hu.norm.integrable_sq, ← restrict_Ioo_eq_restrict_Ioc] at h2
  refine Lp.ext ?_
  filter_upwards [h2, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t h3 h4
  have h5 : ‖u t‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
  rw [norm_mul, hnorm, one_mul] at h5
  rw [h4, norm_eq_zero.1 h5]
  rfl

/-- **ana.unbounded.momentum.proof.** The operators `P` and `Q` on `L²(I)` for the three intervals
`ℝ`, `(0,∞)`, `(0,1)`: parts (a) to (d). -/
theorem momentum :
    -- the operators, for each of the three intervals
    (∀ (S : Set ℝ) (hS : OpenInterval S), (S = univ ∨ S = Ioi 0 ∨ S = Ioo 0 1) →
      ((P hS).domain : Set (L2 S)) =
        {f | ∃ F g, Prim S F f g ∧ ∀ x ∈ frontier S, F x = 0} ∧
      ((Q hS).domain : Set (L2 S)) = {f | ∃ F g, Prim S F f g} ∧
      (∀ F f g, Prim S F f g → ∃ h, Q hS ⟨f, h⟩ = (-I) • g) ∧
      (∀ F f g, Prim S F f g → (∀ x ∈ frontier S, F x = 0) → ∃ h, P hS ⟨f, h⟩ = (-I) • g) ∧
      -- (a)
      (P hS).IsClosed ∧ Symmetric (P hS) ∧ (P hS)† = Q hS) ∧
    -- (b)
    (P openInterval_real = Q openInterval_real ∧ IsSelfAdjoint (P openInterval_real)) ∧
    -- (c)
    (Module.rank ℂ (Kplus (P openInterval_half)) = 1 ∧
      Module.rank ℂ (Kminus (P openInterval_half)) = 0 ∧
      ¬∃ B, IsSelfAdjoint B ∧ P openInterval_half ≤ B) ∧
    -- (d)
    (Module.rank ℂ (Kplus (P openInterval_unit)) = 1 ∧
      Module.rank ℂ (Kminus (P openInterval_unit)) = 1 ∧
      (∀ θ : ℂ, ‖θ‖ = 1 →
        ((Pθ θ).domain : Set (L2 (Ioo (0 : ℝ) 1))) =
          {f | ∃ F g, Prim (Ioo 0 1) F f g ∧ F 1 = θ * F 0} ∧
        ∀ F f g, Prim (Ioo 0 1) F f g → F 1 = θ * F 0 → ∃ h, Pθ θ ⟨f, h⟩ = (-I) • g) ∧
      (∀ B, IsSelfAdjoint B ∧ P openInterval_unit ≤ B ↔ ∃ θ : ℂ, ‖θ‖ = 1 ∧ B = Pθ θ) ∧
      ∀ α : ℝ,
        (∀ l : ℂ, (∃ f : (Pθ (cexp (I * α))).domain, (f : L2 (Ioo (0 : ℝ) 1)) ≠ 0 ∧
            Pθ (cexp (I * α)) f = l • (f : L2 (Ioo (0 : ℝ) 1))) ↔
          ∃ k : ℤ, l = (α : ℂ) + 2 * Real.pi * k) ∧
        ∃ b : HilbertBasis ℤ ℂ (L2 (Ioo (0 : ℝ) 1)), ∀ k : ℤ,
          b k =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            (fun x : ℝ => cexp (I * ((α : ℂ) + 2 * Real.pi * k) * x)) ∧
          ∃ h : b k ∈ (Pθ (cexp (I * α))).domain,
            Pθ (cexp (I * α)) ⟨b k, h⟩ = ((α : ℂ) + 2 * Real.pi * k) • b k) := by
  have dom : ∀ {S : Set ℝ} (hS : OpenInterval S) (L : Submodule ℂ (ℝ → ℂ)),
      ((op hS L).domain : Set (L2 S)) = {f | ∃ F g, Prim S F f g ∧ F ∈ L} := by
    intro S hS L
    ext f
    exact (mem_op_domain hS).trans ⟨fun ⟨F, h, g, h'⟩ => ⟨F, g, h', h⟩,
      fun ⟨F, g, h', h⟩ => ⟨F, h, g, h'⟩⟩
  have val : ∀ {S : Set ℝ} (hS : OpenInterval S) (L : Submodule ℂ (ℝ → ℂ)) (F f g),
      Prim S F f g → F ∈ L → ∃ h, op hS L ⟨f, h⟩ = (-I) • g := fun hS L F f g h h' =>
    Basics.mem_graph.1 ((mem_op hS).2 ⟨F, h', g, h, rfl⟩)
  have kp : ∀ {S : Set ℝ} (hS : OpenInterval S), Kplus (P hS) = eigen (Q hS) I := fun hS => by
    rw [Kplus, P_adjoint]
  have km : ∀ {S : Set ℝ} (hS : OpenInterval S), Kminus (P hS) = eigen (Q hS) (-I) := fun hS => by
    rw [Kminus, P_adjoint]
  have hc1 : Module.rank ℂ (Kplus (P openInterval_half)) = 1 := by
    rw [kp]; exact rank_eq_one _ (memLp_exp_half (by simp))
  have hc2 : Module.rank ℂ (Kminus (P openInterval_half)) = 0 := by
    rw [km, eigen_half]; exact rank_bot _ _
  have hPQ : P openInterval_real = Q openInterval_real := by
    refine le_antisymm (P_le_Q _) (op_mono _ fun F _ x hx => ?_)
    rw [frontier_univ] at hx
    exact absurd hx (notMem_empty x)
  refine ⟨fun S hS _ => ⟨dom hS _, ?_, fun F f g h => val hS ⊤ F f g h trivial,
      fun F f g h h' => val hS (vanishing S) F f g h h', P_isClosed hS, P_symmetric hS,
      P_adjoint hS⟩,
    ⟨hPQ, isSelfAdjoint_def.2 ((P_adjoint _).trans hPQ.symm)⟩, ⟨hc1, hc2, ?_⟩, ?_, ?_,
    fun θ _ => ⟨dom _ _, fun F f g h h' => val _ (twisted θ) F f g h h'⟩, fun B => ⟨fun h =>
      eq_Pθ h.1 h.2, ?_⟩, fun α => ⟨fun l => ⟨?_, ?_⟩, ?_⟩⟩
  · rw [Q, dom]
    ext f
    exact ⟨fun ⟨F, g, h, _⟩ => ⟨F, g, h⟩, fun ⟨F, g, h⟩ => ⟨F, g, h, trivial⟩⟩
  · have hf1 := Module.rank_eq_one_iff_finrank_eq_one.1 hc1
    have f1 : FiniteDimensional ℂ (Kplus (P openInterval_half)) :=
      Module.finite_of_finrank_pos (by rw [hf1]; exact one_pos)
    have hb := Submodule.rank_eq_zero.1 hc2
    have f2 : FiniteDimensional ℂ (Kminus (P openInterval_half)) := by rw [hb]; infer_instance
    rw [(deficiency _ (P_symmetric _) (P_isClosed _)).2.2.2.1 f1 f2, hf1, hb, finrank_bot]
    exact one_ne_zero
  · rw [kp]; exact rank_eq_one _ (memLp_unit (continuous_exp _))
  · rw [km]; exact rank_eq_one _ (memLp_unit (continuous_exp _))
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨Pθ_isSelfAdjoint hθ, P_le_Pθ θ⟩
  · rintro ⟨f, hf, e⟩
    exact eigenvalue hf (mem_eigen.2 ⟨f.2, e⟩)
  · rintro ⟨k, rfl⟩
    obtain ⟨h, e⟩ := mem_eigen.1 (wave_mem α k)
    exact ⟨⟨_, h⟩, (wave_orthonormal α).ne_zero k, e⟩
  · refine ⟨HilbertBasis.mkOfOrthogonalEqBot (wave_orthonormal α) (wave_complete α), fun k => ?_⟩
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact ⟨wave_ae α k, mem_eigen.1 (wave_mem α k)⟩

end Arche.Lessons.Unbounded.Momentum
