import Arche.Lessons.Brownian.Scaling
import Arche.Lessons.Brownian.Restart

/-! Brownian motion in `ℝⁿ`, as in `prob.brownian.motion`; the distribution of the whole process; and
the new start after a fixed time ("The idea" of `prob.brownian.markov.proof`). -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Vector
open GaussianVectors Shared StoppingTimes Restart

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- `prob.brownian.motion`: a Brownian motion in `ℝⁿ` consists of `n` independent Brownian motions as
coordinates. Here `ι` is a finite set of `n` elements, and the coordinates are independent as
processes. -/
structure IsBrownianIn {ι : Type*} (B : ℝ≥0 → Ω → ι → ℝ) (P : Measure Ω) : Prop where
  coord : ∀ i, IsBrownian (fun t ω => B t ω i) P
  indep : iIndepFun (fun i ω (t : ℝ≥0) => B t ω i) P

/-! ### The distribution of the process -/

theorem process_law_eq {T E : Type*} [MeasurableSpace E] [IsFiniteMeasure P] [IsFiniteMeasure P']
    {X : T → Ω → E} {Y : T → Ω' → E} (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (h : ∀ I : Finset T, P.map (fun ω (i : I) => X i ω) = P'.map fun ω (i : I) => Y i ω) :
    P.map (fun ω t => X t ω) = P'.map fun ω t => Y t ω := by
  have h1 := isProjectiveLimit_map (P := P) (X := X) (measurable_pi_iff.2 hX).aemeasurable
  have h2 := isProjectiveLimit_map (P := P') (X := Y) (measurable_pi_iff.2 hY).aemeasurable
  have : ∀ I : Finset T, IsFiniteMeasure (P.map fun ω => I.restrict (X · ω)) := fun _ => inferInstance
  exact h1.unique fun I => (h2 I).trans (h I).symm

/-- Two Brownian motions have the same distribution. -/
theorem law_eq {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} (h : IsBrownian B P) (h' : IsBrownian B' P') :
    P.map (fun ω t => B t ω) = P'.map fun ω t => B' t ω := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine process_law_eq h.measurable h'.measurable fun I => ?_
  exact same_distribution (h.gaussianVector fun i : I => i.1) (h'.gaussianVector fun i : I => i.1)
    fun s t => by rw [h.covariance, h'.covariance]

/-- A process with continuous paths, a start in `0` and the distribution of a Brownian motion is a
Brownian motion. -/
theorem of_law {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ} (h : IsBrownian B P)
    (m : ∀ t, Measurable (W t)) (z : ∀ ω, W 0 ω = 0) (c : ∀ᵐ ω ∂P', Continuous fun t => W t ω)
    (e : P'.map (fun ω t => W t ω) = P.map fun ω t => B t ω) : IsBrownian W P' := by
  have mv {κ : Type} (t : κ → ℝ≥0) : Measurable fun (x : ℝ≥0 → ℝ) i => x (t i) :=
    measurable_coords t
  have ev {κ : Type} (t : κ → ℝ≥0) :
      P'.map (fun ω i => W (t i) ω) = P.map fun ω i => B (t i) ω := by
    have := congrArg (Measure.map fun (x : ℝ≥0 → ℝ) i => x (t i)) e
    rwa [Measure.map_map (mv t) (measurable_pi_iff.2 m),
      Measure.map_map (mv t) (measurable_pi_iff.2 h.measurable)] at this
  refine isBrownian_iff.2 ⟨m, z, c, fun n t => ?_, fun s t => ?_⟩
  · obtain ⟨-, k, A, hA⟩ := h.gaussianVector t
    exact ⟨(measurable_pi_iff.2 fun i => m _).aemeasurable, k, A, (ev t).trans hA⟩
  · rw [← h.covariance]
    have := congrArg (fun μ : Measure (Bool → ℝ) => ∫ x, x true * x false ∂μ)
      (ev fun b => if b then s else t)
    have ms (μ : Measure (Bool → ℝ)) : AEStronglyMeasurable (fun x => x true * x false) μ := by
      fun_prop
    rw [integral_map (measurable_pi_iff.2 fun i => m _).aemeasurable (ms _),
      integral_map (measurable_pi_iff.2 fun i => h.measurable _).aemeasurable (ms _)] at this
    simpa using this

/-! ### Continuous paths for all outcomes -/

/-- A Brownian motion can be changed on a set of outcomes of probability `0` such that all paths are
continuous. -/
theorem exists_continuous {B : ℝ≥0 → Ω → ℝ} (h : IsBrownian B P) :
    ∃ B' : ℝ≥0 → Ω → ℝ, IsBrownian B' P ∧ (∀ ω, Continuous fun t => B' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
  classical
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h.continuous)
  have hN : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 h3
  have hm (t : ℝ≥0) : Measurable fun ω => if ω ∈ N then 0 else B t ω :=
    Measurable.ite h2 measurable_const (h.measurable t)
  have hc (ω : Ω) : Continuous fun t => if ω ∈ N then 0 else B t ω := by
    by_cases hω : ω ∈ N
    · simp only [hω, ite_true]; exact continuous_const
    · simp only [hω, ite_false]
      exact not_not.1 fun h4 => hω (h1 h4)
  refine ⟨fun t ω => if ω ∈ N then 0 else B t ω, of_law h hm (fun ω => by simp [h.zero])
    (ae_of_all _ hc) (Measure.map_congr ?_), hc, ?_⟩
  · filter_upwards [hN] with ω hω
    ext t; simp [hω]
  · filter_upwards [hN] with ω hω t
    simp [hω]

/-! ### The new start after a fixed time, on the line -/

omit [MeasurableSpace Ω] in
theorem comap_pi {T E : Type*} [MeasurableSpace E] (X : T → Ω → E) :
    MeasurableSpace.comap (fun ω t => X t ω) MeasurableSpace.pi =
      ⨆ t, MeasurableSpace.comap (X t) inferInstance := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

omit [MeasurableSpace Ω] in
theorem past_eq {E : Type*} [MeasurableSpace E] (B : ℝ≥0 → Ω → E) (s : ℝ≥0) :
    past B s = MeasurableSpace.comap (fun ω (u : Iic s) => B u ω) MeasurableSpace.pi :=
  (comap_pi fun u : Iic s => B u).symm

/-- `B_{s+t} - B_s` is independent of `F_s`: the vectors are Gaussian and uncorrelated. -/
theorem indep_fixed {B : ℝ≥0 → Ω → ℝ} (h : IsBrownian B P) (s : ℝ≥0) :
    IndepFun (fun ω (u : Iic s) => B u ω) (fun ω (t : ℝ≥0) => B (s + t) ω - B s ω) P := by
  classical
  have := h.isProbabilityMeasure
  refine IndepFun.process_indepFun_process (X := fun u : Iic s => B u)
    (Y := fun t ω => B (s + t) ω - B s ω) (fun u => h.measurable _)
    (fun t => (h.measurable _).sub (h.measurable _)) fun I J => ?_
  refine Gaussian.independent ?_ fun i j => ?_
  · have := Scaling.gaussian_change h (ι := I ⊕ J) (fun _ => 1)
      (Sum.elim (fun i => (i.1 : ℝ≥0)) fun j => s + j) (Sum.elim (fun _ => 0) fun _ => s)
    refine this.congr (ae_of_all _ fun ω => ?_)
    ext (i | j) <;> simp [h.zero]
  · have := Scaling.covariance_change h 1 1 (i.1 : ℝ≥0) 0 (s + j) s
    simp only [one_mul, h.zero, sub_zero] at this
    have hi : (i.1 : ℝ≥0) ≤ s := i.1.2
    rw [this, min_eq_left hi, min_eq_left (hi.trans (le_add_of_nonneg_right zero_le))]
    simp

theorem restarts {B : ℝ≥0 → Ω → ℝ} (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) :
    Restarts B P where
  measurable := h.measurable
  zero := h.zero
  continuous := hc
  indep s := by
    rw [past_eq]
    exact (IndepFun_iff_Indep _ _ _).1 (indep_fixed h s)
  law s := law_eq (Scaling.shift h s) h

/-! ### The same in `ℝⁿ` -/

section
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem measurable_swap {T : Type*} : Measurable fun (x : ι → T → ℝ) t i => x i t :=
  measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun i =>
    (measurable_pi_apply t).comp (measurable_pi_apply i)

/-- If the pairs `(U_i, V_i)` are independent, and `U_i` is independent of `V_i` for each `i`, then
`(U_i)_i` is independent of `(V_i)_i`. -/
theorem indepFun_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [IsProbabilityMeasure P]
    {U : ι → Ω → α} {V : ι → Ω → β} (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (h : iIndepFun (fun i ω => (U i ω, V i ω)) P) (h' : ∀ i, IndepFun (U i) (V i) P) :
    IndepFun (fun ω i => U i ω) (fun ω i => V i ω) P := by
  have pU (i : ι) : IsProbabilityMeasure (P.map (U i)) :=
    (Measure.isProbabilityMeasure_map_iff (hU i).aemeasurable).2 inferInstance
  have pV (i : ι) : IsProbabilityMeasure (P.map (V i)) :=
    (Measure.isProbabilityMeasure_map_iff (hV i).aemeasurable).2 inferInstance
  have mU : Measurable fun ω i => U i ω := measurable_pi_iff.2 hU
  have mV : Measurable fun ω i => V i ω := measurable_pi_iff.2 hV
  have mUV : Measurable fun ω i => (U i ω, V i ω) :=
    measurable_pi_iff.2 fun i => (hU i).prodMk (hV i)
  have e := (iIndepFun_iff_map_fun_eq_pi_map fun i => ((hU i).prodMk (hV i)).aemeasurable).1 h
  simp_rw [fun i => (indepFun_iff_map_prod_eq_prod_map_map (hU i).aemeasurable
    (hV i).aemeasurable).1 (h' i)] at e
  have e2 := (measurePreserving_arrowProdEquivProdArrow α β ι (fun i => P.map (U i))
    fun i => P.map (V i)).map_eq
  rw [← e, Measure.map_map (MeasurableEquiv.measurable _) mUV] at e2
  have eU := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hU i).aemeasurable).1
    (h.comp (fun _ => Prod.fst) fun _ => measurable_fst)
  have eV := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hV i).aemeasurable).1
    (h.comp (fun _ => Prod.snd) fun _ => measurable_snd)
  refine (indepFun_iff_map_prod_eq_prod_map_map mU.aemeasurable mV.aemeasurable).2 ?_
  rw [eU, eV]
  exact e2

variable {B : ℝ≥0 → Ω → ι → ℝ}

namespace IsBrownianIn

omit [Fintype ι] in
theorem isProbabilityMeasure (h : IsBrownianIn B P) : IsProbabilityMeasure P :=
  h.indep.isProbabilityMeasure

omit [Fintype ι] in
theorem measurable (h : IsBrownianIn B P) (t : ℝ≥0) : Measurable (B t) :=
  measurable_pi_iff.2 fun i => (h.coord i).measurable t

omit [Fintype ι] in
theorem zero (h : IsBrownianIn B P) (ω : Ω) : B 0 ω = 0 := funext fun i => (h.coord i).zero ω

/-- The distribution of the coordinates, as processes. -/
theorem law_coords (h : IsBrownianIn B P) : P.map (fun ω i (t : ℝ≥0) => B t ω i) =
    Measure.pi fun i => P.map fun ω t => B t ω i :=
  have := h.isProbabilityMeasure
  (iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (measurable_pi_iff.2 (h.coord i).measurable).aemeasurable).1 h.indep

/-- Two Brownian motions in `ℝⁿ` have the same distribution. -/
theorem law_eq (h : IsBrownianIn B P) {B' : ℝ≥0 → Ω' → ι → ℝ} (h' : IsBrownianIn B' P') :
    P.map (fun ω t => B t ω) = P'.map fun ω t => B' t ω := by
  have e : P.map (fun ω i (t : ℝ≥0) => B t ω i) = P'.map fun ω i (t : ℝ≥0) => B' t ω i := by
    rw [h.law_coords, h'.law_coords]
    congr 1
    ext1 i
    exact Vector.law_eq (h.coord i) (h'.coord i)
  have := congrArg (Measure.map fun (x : ι → ℝ≥0 → ℝ) t i => x i t) e
  rwa [Measure.map_map measurable_swap
      (measurable_pi_iff.2 fun i => measurable_pi_iff.2 (h.coord i).measurable),
    Measure.map_map measurable_swap
      (measurable_pi_iff.2 fun i => measurable_pi_iff.2 (h'.coord i).measurable)] at this

/-- A process in `ℝⁿ` with continuous paths, a start in `0` and the distribution of a Brownian motion
is a Brownian motion. -/
theorem of_law (h : IsBrownianIn B P) {W : ℝ≥0 → Ω' → ι → ℝ} [IsProbabilityMeasure P']
    (m : ∀ t, Measurable (W t)) (z : ∀ ω, W 0 ω = 0) (c : ∀ᵐ ω ∂P', Continuous fun t => W t ω)
    (e : P'.map (fun ω t => W t ω) = P.map fun ω t => B t ω) : IsBrownianIn W P' := by
  have := h.isProbabilityMeasure
  have mi (i : ι) : Measurable fun (x : ℝ≥0 → ι → ℝ) t => x t i :=
    measurable_pi_iff.2 fun t => (measurable_pi_apply i).comp (measurable_pi_apply t)
  have mW (i : ι) (t : ℝ≥0) : Measurable fun ω => W t ω i := (measurable_pi_apply i).comp (m t)
  have ei (i : ι) : P'.map (fun ω t => W t ω i) = P.map fun ω t => B t ω i := by
    have := congrArg (Measure.map fun (x : ℝ≥0 → ι → ℝ) t => x t i) e
    rwa [Measure.map_map (mi i) (measurable_pi_iff.2 m),
      Measure.map_map (mi i) (measurable_pi_iff.2 h.measurable)] at this
  refine ⟨fun i => Vector.of_law (h.coord i) (mW i) (fun ω => by rw [z]; rfl) ?_ (ei i), ?_⟩
  · filter_upwards [c] with ω hω
    exact (continuous_apply i).comp hω
  · refine (iIndepFun_iff_map_fun_eq_pi_map fun i =>
      (measurable_pi_iff.2 (mW i)).aemeasurable).2 ?_
    simp_rw [ei]
    rw [← h.law_coords]
    have ms : Measurable fun (x : ℝ≥0 → ι → ℝ) i t => x t i := measurable_pi_iff.2 mi
    have := congrArg (Measure.map fun (x : ℝ≥0 → ι → ℝ) i t => x t i) e
    rwa [Measure.map_map ms (measurable_pi_iff.2 m),
      Measure.map_map ms (measurable_pi_iff.2 h.measurable)] at this

omit [Fintype ι] in
theorem shift (h : IsBrownianIn B P) (s : ℝ≥0) :
    IsBrownianIn (fun t ω => B (s + t) ω - B s ω) P :=
  ⟨fun i => Scaling.shift (h.coord i) s,
    h.indep.comp (fun _ (x : ℝ≥0 → ℝ) t => x (s + t) - x s) fun _ => measurable_pi_iff.2 fun _ =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)⟩

theorem restarts (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) : Restarts B P where
  measurable := h.measurable
  zero := h.zero
  continuous := hc
  indep s := by
    have := h.isProbabilityMeasure
    have key := indepFun_pi (P := P) (U := fun i ω (u : Iic s) => B u ω i)
      (V := fun i ω (t : ℝ≥0) => B (s + t) ω i - B s ω i)
      (fun i => measurable_pi_iff.2 fun u => (h.coord i).measurable u)
      (fun i => measurable_pi_iff.2 fun t => ((h.coord i).measurable _).sub ((h.coord i).measurable _))
      (h.indep.comp (fun _ (x : ℝ≥0 → ℝ) => ((fun u : Iic s => x u), fun t => x (s + t) - x s))
        fun _ => (measurable_pi_iff.2 fun u => measurable_pi_apply _).prodMk
          (measurable_pi_iff.2 fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)))
      fun i => indep_fixed (h.coord i) s
    rw [past_eq]
    exact (IndepFun_iff_Indep _ _ _).1 (key.comp measurable_swap measurable_swap)
  law s := (h.shift s).law_eq h

end IsBrownianIn
end

end Arche.Lessons.Brownian.Vector
