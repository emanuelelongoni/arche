import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.GaussianVectors.Sphere
open Shared
noncomputable section

/-- Euclidean space with its Euclidean length. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The unit sphere `S^(n-1)`. -/
abbrev S (n : ℕ) := Metric.sphere (0 : E n) 1

variable {n : ℕ}

/-- The action of an orthogonal map on the sphere. -/
def rot (O : E n ≃ₗᵢ[ℝ] E n) (x : S n) : S n := ⟨O x,by simp⟩

lemma continuous_rot (O : E n ≃ₗᵢ[ℝ] E n) : Continuous (rot O) :=
  (O.continuous.comp continuous_subtypeVal).subtype_mk _

/-- A probability law on the sphere that is invariant under all orthogonal maps. -/
def Invariant (μ : Measure (S n)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ O : E n ≃ₗᵢ[ℝ] E n, μ.map (rot O) = μ

/-- The law of a standard vector in Euclidean space. -/
def std (n : ℕ) : Measure (E n) := (stdLaw (Fin n)).map (WithLp.toLp 2)

instance : IsProbabilityMeasure (std n) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma inner_dot (x y : E n) : ⟪x,y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

/-- Laws on Euclidean space are determined by the characteristic function (step 1 of
prob.gaussian.vector.proof). -/
lemma determined {μ ν : Measure (E n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t, ∫ x, Complex.exp ((⟪t,x⟫ : ℝ)*Complex.I) ∂μ =
      ∫ x, Complex.exp ((⟪t,x⟫ : ℝ)*Complex.I) ∂ν) : μ = ν := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have pμ : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have pν : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have c (ρ : Measure (E n)) (t : Fin n → ℝ) : cf (ρ.map e) t =
      ∫ x, Complex.exp ((⟪WithLp.toLp 2 t,x⟫ : ℝ)*Complex.I) ∂ρ := by
    rw [cf,integral_map e.measurable.aemeasurable (by fun_prop)]
    simp_rw [inner_dot]; rfl
  exact e.map_measurableEquiv_injective (Vector.determined (funext fun t => by rw [c,c,h]))

/-- Step 1: `OZ` is standard for an orthogonal map `O`. -/
lemma std_rot (O : E n ≃ₗᵢ[ℝ] E n) : (std n).map O = std n := by
  have p : IsProbabilityMeasure ((std n).map O) :=
    (Measure.isProbabilityMeasure_map_iff O.continuous.measurable.aemeasurable).mpr inferInstance
  have c (t : E n) : ∫ x, Complex.exp ((⟪t,x⟫ : ℝ)*Complex.I) ∂std n =
      Complex.exp (-((⟪t,t⟫ : ℝ) : ℂ)/2) := by
    rw [std,integral_map (by fun_prop) (by fun_prop),inner_dot,← cf_std]
    simp_rw [inner_dot]; rfl
  apply determined
  intro t
  rw [integral_map O.continuous.measurable.aemeasurable (by fun_prop)]
  have a (x : E n) : ⟪t,O x⟫ = ⟪O.symm t,x⟫ := by
    rw [← O.inner_map_map (O.symm t) x,O.apply_symm_apply]
  simp_rw [a]
  rw [c,c,O.symm.inner_map_map]

/-- The length of a standard vector is almost surely not 0. -/
lemma nonzero (hn : 1 ≤ n) : ∀ᵐ x ∂std n, x ≠ 0 := by
  let i : Fin n := ⟨0,by omega⟩
  have h : ∀ᵐ z ∂stdLaw (Fin n), z i ≠ 0 := by
    have a := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
      rw [ae_iff]; simp
    exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).quasiMeasurePreserving.ae this
  rw [std,ae_map_iff (p := fun x : E n => x ≠ 0) (by fun_prop) (measurableSet_singleton 0).compl]
  filter_upwards [h] with z hz e
  exact hz (by have := congrArg (fun x : E n => x i) e; simpa using this)

/-- `x/|x|`, and a fixed point of the sphere for `x = 0`. -/
def dir (hn : 1 ≤ n) (x : E n) : S n :=
  ⟨if x = 0 then EuclideanSpace.single ⟨0,by omega⟩ 1 else ‖x‖⁻¹ • x,by
    split_ifs with h
    · simp
    · simp [norm_smul,h]⟩

lemma dir_val (hn : 1 ≤ n) {x : E n} (h : x ≠ 0) : (dir hn x : E n) = ‖x‖⁻¹ • x := by simp [dir,h]

lemma measurable_dir (hn : 1 ≤ n) : Measurable (dir hn) :=
  (Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_norm.inv.smul measurable_id)).subtype_mk

/-- Step 1: the law of `Z/|Z|` is invariant. -/
lemma existence (hn : 1 ≤ n) : Invariant ((std n).map (dir hn)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_dir hn).aemeasurable).mpr
    inferInstance,fun O => ?_⟩
  rw [Measure.map_map (continuous_rot O).measurable (measurable_dir hn)]
  have : rot O ∘ dir hn =ᵐ[std n] dir hn ∘ O := by
    filter_upwards [nonzero hn] with x hx
    apply Subtype.ext
    have hO : O x ≠ 0 := by simpa using hx
    change O (dir hn x : E n) = (dir hn (O x) : E n)
    rw [dir_val hn hx,dir_val hn hO,map_smul,O.norm_map]
  rw [Measure.map_congr this,← Measure.map_map (measurable_dir hn) O.continuous.measurable,std_rot]

/-- The characteristic function of a law on the sphere. -/
def hat (μ : Measure (S n)) (t : E n) : ℂ := ∫ x, Complex.exp ((⟪t,(x : E n)⟫ : ℝ)*Complex.I) ∂μ

/-- Step 2: `μ̂(t)` depends only on `|t|`. -/
lemma radial {μ : Measure (S n)} (h : Invariant μ) {t t' : E n} (e : ‖t‖ = ‖t'‖) :
    hat μ t = hat μ t' := by
  obtain ⟨O,ho⟩ : ∃ O : E n ≃ₗᵢ[ℝ] E n, O t = t' :=
    ⟨(ℝ ∙ (t-t'))ᗮ.reflection,Submodule.reflection_sub e⟩
  rw [hat,hat,← ho]
  conv_rhs => rw [← h.2 O]
  rw [integral_map (continuous_rot O).measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ = Complex.exp ((⟪O t,O (x : E n)⟫ : ℝ)*Complex.I)
  rw [O.inner_map_map]

/-- Step 2: the exchange of the two integrals. -/
lemma exchange (μ ν : Measure (S n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ) :
    ∫ y : S n, hat μ (r • (y : E n)) ∂ν = ∫ x : S n, hat ν (r • (x : E n)) ∂μ := by
  have c : Continuous fun p : S n × S n =>
      Complex.exp ((⟪r • (p.1 : E n),(p.2 : E n)⟫ : ℝ)*Complex.I) := by fun_prop
  have i : Integrable (Function.uncurry fun y x : S n =>
      Complex.exp ((⟪r • (y : E n),(x : E n)⟫ : ℝ)*Complex.I)) (ν.prod μ) :=
    Integrable.of_bound c.aestronglyMeasurable 1
      (Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  refine (integral_integral_swap i).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm]

/-- Step 2: uniqueness, by Fubini. -/
lemma uniqueness {μ ν : Measure (S n)} (hμ : Invariant μ) (hν : Invariant ν) : μ = ν := by
  have pμ := hμ.1
  have pν := hν.1
  have same (t : E n) : hat μ t = hat ν t := by
    have len (y : S n) : ‖‖t‖ • (y : E n)‖ = ‖t‖ := by simp [norm_smul]
    have k := exchange μ ν ‖t‖
    simp_rw [radial hμ (len _),radial hν (len _)] at k
    simpa using k
  have me : MeasurableEmbedding (Subtype.val : S n → E n) :=
    MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet
  have pm : IsProbabilityMeasure (μ.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr inferInstance
  have pn : IsProbabilityMeasure (ν.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr inferInstance
  have maps : μ.map Subtype.val = ν.map Subtype.val := by
    apply determined
    intro t
    rw [integral_map me.measurable.aemeasurable (by fun_prop),
      integral_map me.measurable.aemeasurable (by fun_prop)]
    exact same t
  rw [← me.comap_map μ,maps,me.comap_map]

/-- The coordinate with the number `i`; it is 0 if there is none. -/
def co (i : ℕ) (x : E n) : ℝ := if h : i < n then x ⟨i,h⟩ else 0

lemma continuous_co (i : ℕ) : Continuous (co i : E n → ℝ) := by
  unfold co; split_ifs <;> fun_prop

/-- The mean of the square of a coordinate is `1/n`: the coordinates have one law, and the sum of
their squares is 1. -/
lemma meanSquare {μ : Measure (S n)} (h : Invariant μ) (i : Fin n) :
    ∫ x, (x : E n) i^2 ∂μ = 1/n := by
  have p := h.1
  have same (j : Fin n) : ∫ x, (x : E n) j^2 ∂μ = ∫ x, (x : E n) i^2 ∂μ := by
    let O : E n ≃ₗᵢ[ℝ] E n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    conv_rhs => rw [← h.2 O]
    rw [integral_map (continuous_rot O).measurable.aemeasurable (by
      apply Continuous.aestronglyMeasurable; fun_prop)]
    congr 1; funext x
    change _ = (O (x : E n)) i^2
    simp [O,LinearIsometryEquiv.piLpCongrLeft_apply]
  have int (j : Fin n) : Integrable (fun x : S n => (x : E n) j^2) μ := by
    apply Integrable.of_bound (C := 1) (by apply Continuous.aestronglyMeasurable; fun_prop)
    refine Eventually.of_forall fun x => ?_
    have a := PiLp.norm_apply_le (x : E n) j
    rw [norm_eq_of_mem_sphere] at a
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a
  have total : ∑ j, ∫ x, (x : E n) j^2 ∂μ = 1 := by
    rw [← integral_finsetSum _ fun j _ => int j]
    have (x : S n) : ∑ j, (x : E n) j^2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq,norm_eq_of_mem_sphere]; norm_num
    simp [this]
  rw [Finset.sum_congr rfl fun j _ => same j,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at total
  have : (n:ℝ) ≠ 0 := by have := i.pos; positivity
  field_simp; linarith

/-- Step 3: all standard vectors `(Z_1,…,Z_n)` on one probability space. -/
abbrev seqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

lemma seq_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) seqLaw :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

lemma seq_law (i : ℕ) : seqLaw.map (fun ω => ω i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ i

/-- The vector of the first `n` variables. -/
def first (n : ℕ) (ω : ℕ → ℝ) : E n := WithLp.toLp 2 fun i => ω i

lemma measurable_first : Measurable (first n) := by unfold first; fun_prop

lemma first_law : seqLaw.map (first n) = std n := by
  have ind : iIndepFun (fun (i : Fin n) (ω : ℕ → ℝ) => ω i) seqLaw :=
    seq_indep.precomp Fin.val_injective
  have := (iIndepFun_iff_map_fun_eq_pi_map (μ := seqLaw) (f := fun (i : Fin n) (ω : ℕ → ℝ) => ω i)
      fun i => (measurable_pi_apply (i : ℕ)).aemeasurable).mp ind
  simp_rw [seq_law] at this
  rw [std,stdLaw,← this,Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Step 3: the strong law of large numbers for the squares. -/
lemma lengths : ∀ᵐ ω ∂seqLaw, Tendsto (fun n : ℕ => ‖first n ω‖^2/n) atTop (𝓝 1) := by
  have sq (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ => ω i^2) (fun ω => ω 0^2) seqLaw seqLaw := by
    have : IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) seqLaw seqLaw :=
      ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply 0).aemeasurable,by
        rw [seq_law,seq_law]⟩
    exact this.comp (u := fun x : ℝ => x^2) (by fun_prop)
  have m2 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 seqLaw :=
    (memLp_id_gaussianReal 2).comp_measurePreserving ⟨measurable_pi_apply 0,seq_law 0⟩
  have mean : ∫ ω : ℕ → ℝ, ω 0^2 ∂seqLaw = 1 := by
    rw [← integral_map (f := fun x : ℝ => x^2) (φ := fun ω : ℕ → ℝ => ω 0)
      (measurable_pi_apply 0).aemeasurable (by fun_prop),seq_law]
    have := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    simpa using this.symm
  have law := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → ℝ) => ω i^2) m2.integrable_sq
    (fun i j h => (seq_indep.indepFun h).comp (φ := fun x : ℝ => x^2) (ψ := fun x : ℝ => x^2)
      (by fun_prop) (by fun_prop)) sq
  rw [mean] at law
  filter_upwards [law] with ω hω
  refine hω.congr fun n => ?_
  rw [EuclideanSpace.real_norm_sq_eq,← Fin.sum_univ_eq_sum_range (fun i => ω i^2)]; rfl

/-- Step 3: `√n/ϱ_n · Z_i → Z_i` almost surely. -/
lemma scaled (i : ℕ) : ∀ᵐ ω ∂seqLaw, Tendsto (fun n : ℕ => if h : 1 ≤ n then
    √n*co i (dir h (first n ω) : E n) else 0) atTop (𝓝 (ω i)) := by
  filter_upwards [lengths] with ω hω
  have lim : Tendsto (fun n : ℕ => (√(‖first n ω‖^2/n))⁻¹*ω i) atTop (𝓝 (ω i)) := by
    have := ((Real.continuous_sqrt.tendsto 1).comp hω).inv₀ (by simp)
    simpa using this.mul_const (ω i)
  refine lim.congr' ?_
  filter_upwards [hω.eventually_const_lt one_half_lt_one,eventually_gt_atTop i,
    eventually_ge_atTop 1] with n h1 h2 h3
  have nz : first n ω ≠ 0 := by
    intro e; rw [e] at h1; norm_num at h1
  rw [dite_eq_left h3,dir_val h3 nz,co,dite_eq_left h2,Real.sqrt_div (by positivity),
    Real.sqrt_sq (norm_nonneg _),inv_div]
  change _ = √n*(‖first n ω‖⁻¹*ω i)
  ring

/-- Part (b). -/
lemma limit {k : ℕ} (hk : 1 ≤ k) {μ : ∀ n, Measure (S n)} (h : ∀ n, k ≤ n → Invariant (μ n))
    {g : (Fin k → ℝ) → ℝ} (cg : Continuous g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Tendsto (fun n : ℕ => ∫ x : S n, g (fun i => √n*co i (x : E n)) ∂μ n) atTop
      (𝓝 (∫ z, g z ∂stdLaw (Fin k))) := by
  have goal : ∫ z, g z ∂stdLaw (Fin k) = ∫ ω : ℕ → ℝ, g (fun i : Fin k => ω i) ∂seqLaw := by
    have ind : iIndepFun (fun (i : Fin k) (ω : ℕ → ℝ) => ω i) seqLaw :=
      seq_indep.precomp Fin.val_injective
    have := (iIndepFun_iff_map_fun_eq_pi_map (μ := seqLaw) (f := fun (i : Fin k) (ω : ℕ → ℝ) => ω i)
      fun i => (measurable_pi_apply (i : ℕ)).aemeasurable).mp ind
    simp_rw [seq_law] at this
    have mf : Measurable fun (ω : ℕ → ℝ) (i : Fin k) => ω i := by fun_prop
    rw [stdLaw,← this,integral_map (φ := fun (ω : ℕ → ℝ) (i : Fin k) => ω i)
      mf.aemeasurable
      cg.aestronglyMeasurable]
  let G (n : ℕ) (ω : ℕ → ℝ) : ℝ := g fun i : Fin k => if h : 1 ≤ n then
    √n*co i (dir h (first n ω) : E n) else 0
  have mc (n : ℕ) : Continuous fun x : S n => g (fun i : Fin k => √n*co i (x : E n)) := by
    refine cg.comp (continuous_pi fun i => ?_)
    exact continuous_const.mul ((continuous_co _).comp continuous_subtypeVal)
  have eq (n : ℕ) (hn : k ≤ n) :
      ∫ x : S n, g (fun i => √n*co i (x : E n)) ∂μ n = ∫ ω, G n ω ∂seqLaw := by
    have one : 1 ≤ n := hk.trans hn
    rw [uniqueness (h n hn) (existence one),← first_law,
      Measure.map_map (measurable_dir one) measurable_first,
      integral_map ((measurable_dir one).comp measurable_first).aemeasurable
        (mc n).aestronglyMeasurable]
    simp [G,one]
  rw [goal]
  have lim : Tendsto (fun n => ∫ ω, G n ω ∂seqLaw) atTop
      (𝓝 (∫ ω : ℕ → ℝ, g (fun i : Fin k => ω i) ∂seqLaw)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => c)
    · intro n
      by_cases one : 1 ≤ n
      · have : G n = (fun x : S n => g (fun i : Fin k => √n*co i (x : E n))) ∘ dir one ∘ first n := by
          funext ω; simp [G,one]
        rw [this]
        exact ((mc n).measurable.comp ((measurable_dir one).comp
          measurable_first)).aestronglyMeasurable
      · simp only [G,one,dite_false]; exact aestronglyMeasurable_const
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun ω => hc _
    · filter_upwards [ae_all_iff.mpr scaled] with ω hω
      exact (cg.tendsto _).comp (tendsto_pi_nhds.mpr fun i => hω i)
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (eq n hn).symm

/-- Without the factor `√n` a coordinate tends to 0 in probability, by its mean square. -/
lemma vanish {μ : ∀ n, Measure (S n)} (h : ∀ n, 1 ≤ n → Invariant (μ n)) (i : ℕ) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n => (μ n).real {x | ε ≤ |co i (x : E n)|}) atTop (𝓝 0) := by
  have up : Tendsto (fun n : ℕ => (1/(n:ℝ))/ε^2) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.div_const (ε^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  have inv := h n (by omega)
  have p := inv.1
  have ce : (co i : E n → ℝ) = fun x => x ⟨i,hn⟩ := by funext x; simp [co,hn]
  have int : Integrable (fun x : S n => (x : E n) ⟨i,hn⟩^2) (μ n) := by
    apply Integrable.of_bound (C := 1) (by apply Continuous.aestronglyMeasurable; fun_prop)
    refine Eventually.of_forall fun x => ?_
    have a := PiLp.norm_apply_le (x : E n) ⟨i,hn⟩
    rw [norm_eq_of_mem_sphere] at a
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := μ n)
    (Eventually.of_forall fun x : S n => sq_nonneg ((x : E n) ⟨i,hn⟩)) int (ε^2)
  rw [meanSquare inv] at markov
  rw [le_div_iff₀ (by positivity),mul_comm]
  convert markov using 4
  ext x
  rw [ce]
  change ε ≤ |(x : E n) ⟨i,hn⟩| ↔ ε^2 ≤ (x : E n) ⟨i,hn⟩^2
  rw [← sq_abs ((x : E n) ⟨i,hn⟩)]
  exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero).symm

/-- prob.gaussian.sphere.proof. -/
theorem sphere :
    -- (a)
    (∀ n, 1 ≤ n → (∃! μ : Measure (S n), Invariant μ) ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → E n), Measurable Z →
        P.map (fun ω => (Z ω).ofLp) = stdLaw (Fin n) →
        ∀ μ : Measure (S n), Invariant μ →
          (∀ᵐ ω ∂P, ‖Z ω‖ ≠ 0) ∧ P.map (fun ω => ‖Z ω‖⁻¹ • Z ω) = μ.map Subtype.val) ∧
    -- (b)
    (∀ k, 1 ≤ k → ∀ μ : ∀ n, Measure (S n), (∀ n, k ≤ n → Invariant (μ n)) →
      ∀ g : (Fin k → ℝ) → ℝ, Continuous g → (∃ c, ∀ x, |g x| ≤ c) →
        Tendsto (fun n : ℕ => ∫ x : S n, g (fun i => √n*co i (x : E n)) ∂μ n) atTop
          (𝓝 (∫ z, g z ∂stdLaw (Fin k)))) ∧
    -- without the factor
    (∀ n (μ : Measure (S n)), Invariant μ → ∀ i, ∫ x, (x : E n) i^2 ∂μ = 1/n) ∧
    (∀ μ : ∀ n, Measure (S n), (∀ n, 1 ≤ n → Invariant (μ n)) → ∀ (i : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (μ n).real {x | ε ≤ |co i (x : E n)|}) atTop (𝓝 0)) := by
  refine ⟨fun n hn => ⟨⟨_,existence hn,fun μ h => uniqueness h (existence hn)⟩,?_⟩,
    fun k hk μ h g cg ⟨c,hc⟩ => limit hk h cg hc,fun n μ h i => meanSquare h i,
    fun μ h i ε hε => vanish h i hε⟩
  intro Ω _ P Z mZ law μ hμ
  have lawZ : P.map Z = std n := by
    rw [std,← law,Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have nz : ∀ᵐ ω ∂P, Z ω ≠ 0 := by
    have := nonzero hn
    rw [← lawZ] at this
    exact ae_of_ae_map mZ.aemeasurable this
  refine ⟨by filter_upwards [nz] with ω h; simpa using h,?_⟩
  rw [uniqueness hμ (existence hn),← lawZ,Measure.map_map (measurable_dir hn) mZ,
    Measure.map_map measurable_subtypeVal ((measurable_dir hn).comp mZ)]
  apply Measure.map_congr
  filter_upwards [nz] with ω h
  exact (dir_val hn h).symm
end
end Arche.Lessons.GaussianVectors.Sphere
