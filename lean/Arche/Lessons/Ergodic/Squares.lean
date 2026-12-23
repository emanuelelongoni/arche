import Mathlib
import Arche.Lessons.Ergodic.InvariantMean
import Arche.Lessons.Ergodic.VanDerCorput

open Filter Topology Finset
namespace Arche.Lessons.Ergodic.Squares
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (U : E →ₗᵢ[ℝ] E)

private lemma linear (x y : E) (d : ℕ)
    (hx : ∀ z, (U^d) z = z → inner ℝ z x = 0) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ range N,
      inner ℝ ((U^(d*n)) y) x) atTop (𝓝 0) := by
  let V := (U^d).toContinuousLinearMap
  have b : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun z => by simp [V]
  let P := (V.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto y
  have h : inner ℝ (P : E) x = 0 := hx P P.property
  have lim : Tendsto (fun N => inner ℝ (birkhoffAverage ℝ V id N y) x)
      atTop (𝓝 (inner ℝ (P : E) x)) :=
    (V.tendsto_birkhoffAverage_orthogonalProjection b y).inner tendsto_const_nhds
  rw [h] at lim
  simpa only [birkhoffAverage, birkhoffSum, id_eq, real_inner_smul_left, sum_inner,
    smul_eq_mul, pow_mul, LinearIsometry.coe_pow, V, LinearIsometry.coe_toContinuousLinearMap]
    using lim

/-- ana.ergodic.squares.proof, step 1. The index n represents n+1. -/
theorem squareLimit (x : E)
    (hx : ∀ d : ℕ, 0 < d → ∀ z, (U^d) z = z → inner ℝ z x = 0)
    (q : ℕ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ range N,
      (U^((q*(n+1))^2)) x) atTop (𝓝 0) := by
  let u (n : ℕ) := (U^((q*(n+1))^2)) x
  apply VanDerCorput.vanDerCorput (𝕜 := ℝ) u ⟨‖x‖,fun n => by simp [u]⟩
  intro h hh
  let d := 2*q^2*h
  let r := q^2*h^2+d
  have e (n : ℕ) : inner ℝ (u (n+h)) (u n) =
      inner ℝ ((U^(d*n)) ((U^r) x)) x := by
    have a : (q*(n+h+1))^2 = (q*(n+1))^2 + (d*n+r) := by unfold r d; ring
    unfold u
    rw [a, pow_add, pow_add]
    exact (U^((q*(n+1))^2)).inner_map_map _ _
  simp_rw [e]
  exact linear U x _ d (hx d (by unfold d; positivity))

omit [CompleteSpace E] in
lemma multiple {v : E} {d r : ℕ} (h : (U^d) v = v) (hd : d ∣ r) : (U^r) v = v := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul, LinearIsometry.coe_pow]
  exact Function.IsFixedPt.iterate h k

def periodic : Submodule ℝ E where
  carrier := {v | ∃ d : ℕ, 0 < d ∧ (U^d) v = v}
  zero_mem' := ⟨1,by decide,map_zero _⟩
  add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨r,hr,hy⟩
    exact ⟨d*r, Nat.mul_pos hd hr, by rw [map_add, multiple U hx (dvd_mul_right d r),
      multiple U hy (dvd_mul_left r d)]⟩
  smul_mem' := by
    rintro c x ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [map_smul, hx]⟩

/-- ana.ergodic.squares.proof, step 2 in Hilbert space. The periodic
submodule is the union of the factorial fixed spaces by divisibility. -/
theorem positive (f e : E) (hf : ‖f‖ ≤ 1) (he : ‖e‖ = 1) (hu : U e = e)
    (ha : 0 < inner ℝ f e) : ∃ n : ℕ, 0 < n ∧ 0 < inner ℝ ((U^(n^2)) f) f := by
  let K := (periodic U).topologicalClosure
  let y := K.starProjection f
  let x := f-y
  have hx (d : ℕ) (hd : 0 < d) (v : E) (hv : (U^d) v = v) : inner ℝ v x = 0 :=
    (K.mem_orthogonal x).mp (K.sub_starProjection_mem_orthogonal f) v
      (Submodule.le_topologicalClosure _ (show v ∈ periodic U from ⟨d,hd,hv⟩))
  let ε := (inner ℝ f e)^2 / 2
  have hp : 0 < ε := by unfold ε; positivity
  have hy : y ∈ closure (periodic U : Set E) := (K.orthogonalProjectionOnto f).property
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hy ε hp
  obtain ⟨q,hq,hv⟩ := (show ∃ q : ℕ, 0 < q ∧ (U^q) v = v from hv)
  let F := (U^q).toContinuousLinearMap.eqLocus (1 : E →L[ℝ] E)
  let p := F.starProjection y
  have pq : (U^q) p = p := (F.orthogonalProjectionOnto y).property
  have approx : ‖y-p‖ < ε := by
    unfold p
    rw [Submodule.starProjection_minimal]
    rw [dist_eq_norm] at hd
    exact lt_of_le_of_lt (ciInf_le (show BddBelow (Set.range (fun z : F => ‖y - (z:E)‖)) from
      ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨v,hv⟩ : F)) hd
  have project (z : E) (hz : (U^q) z = z) : inner ℝ f z = inner ℝ p z := by
    have a : inner ℝ (y-p) z = 0 := Submodule.starProjection_inner_eq_zero y z (show z ∈ F from hz)
    have b := hx q hq z hz
    rw [real_inner_comm] at b
    unfold x at b
    rw [inner_sub_left] at a b
    linarith
  have big : 2*ε ≤ inner ℝ p f := by
    have h := project e (multiple U (d := 1) (by rwa [pow_one]) (one_dvd q))
    have b := real_inner_le_norm p e
    rw [he,mul_one,← h] at b
    rw [real_inner_comm, project p pq, real_inner_self_eq_norm_sq]
    unfold ε
    linarith [pow_le_pow_left₀ ha.le b 2]
  have small := (squareLimit U x hx q hq).inner (𝕜 := ℝ) (tendsto_const_nhds (x := f))
  rw [inner_zero_left] at small
  obtain ⟨N,hN,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (small.eventually (lt_mem_nhds (neg_neg_of_pos hp)))).exists
  by_contra! no
  have le (i : ℕ) : inner ℝ ((U^((q*(i+1))^2)) x) f ≤ -ε := by
    let V := U^((q*(i+1))^2)
    have vp : V p = p := multiple U pq (dvd_pow (dvd_mul_right q _) (by decide : 2 ≠ 0))
    have b := real_inner_le_norm (V (p-y)) f
    rw [V.norm_map, norm_sub_rev, map_sub, vp, inner_sub_left] at b
    have c := mul_le_mul_of_nonneg_left hf (norm_nonneg (y-p))
    have t : inner ℝ (V f) f ≤ 0 := no (q*(i+1)) (by positivity)
    change inner ℝ (V (f-y)) f ≤ _
    rw [map_sub, inner_sub_left]
    linarith
  have hN' : (0 : ℝ) < N := by positivity
  apply (not_le_of_gt hs)
  rw [real_inner_smul_left, sum_inner, inv_mul_le_iff₀ hN']
  simpa using sum_le_sum (s := range N) (fun i _ => le i)

open MeasureTheory

/-- ana.ergodic.squares.proof (a). Apply the periodic decomposition to
the indicator, with the unit constant function as fixed vector. -/
theorem recurrence {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (ht : MeasurePreserving T μ μ) {A : Set X} (hm : MeasurableSet A)
    (ha : 0 < μ A) : ∃ n : ℕ, 0 < n ∧ 0 < μ (A ∩ (T^[n^2]) ⁻¹' A) := by
  let V : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T ht
  let ind (s : Set X) (h : MeasurableSet s) :=
    indicatorConstLp 2 h (measure_ne_top μ s) (1 : ℝ)
  have it (s : Set X) (h : MeasurableSet s) (n : ℕ) :
      (V^n) (ind s h) = ind ((T^[n]) ⁻¹' s) (h.preimage (ht.iterate n).measurable) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change V ((V^n) _) = _
      rw [ih]
      rfl
  have one : V (ind Set.univ MeasurableSet.univ) = ind Set.univ MeasurableSet.univ := rfl
  have norm (s) (h : MeasurableSet s) : ‖ind s h‖^2 = μ.real s := by
    rw [← real_inner_self_eq_norm_sq]
    unfold ind
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self]
  have un : ‖ind Set.univ MeasurableSet.univ‖ = 1 := by
    have e := norm Set.univ MeasurableSet.univ
    rw [probReal_univ] at e
    nlinarith [norm_nonneg (ind Set.univ MeasurableSet.univ)]
  have b : ‖ind A hm‖ ≤ 1 := by
    have le := measureReal_mono (μ := μ) (Set.subset_univ A)
    rw [probReal_univ] at le
    nlinarith [norm A hm]
  have a : 0 < inner ℝ (ind A hm) (ind Set.univ MeasurableSet.univ) := by
    unfold ind
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_univ]
    exact ENNReal.toReal_pos ha.ne' (measure_ne_top μ A)
  obtain ⟨n,hn,h⟩ := positive V _ _ b un one a
  rw [it, real_inner_comm] at h
  unfold ind at h
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one] at h
  exact ⟨n,hn,(ENNReal.toReal_pos_iff.mp h).1⟩

open InvariantMean

private lemma represent {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : C(X,X)) {I} (hi : Mean T I) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
      ∀ f : C(X,ℝ), (∫ x, f x ∂μ) = I f := by
  let L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ := {
    toFun := fun f => I f.toContinuousMap
    map_add' := fun f g => map_add I f.toContinuousMap g.toContinuousMap
    map_smul' := fun c f => map_smul I c f.toContinuousMap }
  let P := PositiveLinearMap.mk₀ L (fun f hf => hi.2.1 f.toContinuousMap hf)
  let μ := RealRMK.rieszMeasure P
  have rep (f : C(X,ℝ)) : (∫ x, f x ∂μ) = I f :=
    RealRMK.integral_rieszMeasure P ⟨f,HasCompactSupport.of_compactSpace _⟩
  have prob : IsProbabilityMeasure μ := by
    have e := (rep 1).trans hi.1
    simp [measureReal_def] at e
    exact ⟨by simpa using congrArg ENNReal.ofReal e⟩
  refine ⟨μ,prob,⟨T.continuous.measurable,?_⟩,rep⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map T.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact (rep (f.toContinuousMap.comp T)).trans
    ((hi.2.2 f.toContinuousMap).trans (rep f.toContinuousMap).symm)

def Averages {X : Type*} [TopologicalSpace X] (T : C(X,X)) (z : X) (B : Set X) (n : ℕ) :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, B.indicator (fun _ => (1:ℝ)) (T^[i] z)

def density (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact ((range n).filter (fun i => i+1 ∈ S)).card / (n : ℝ)

/-- ana.ergodic.squares.proof (b). Extract the cylinder frequencies
simultaneously and represent the resulting functional by a measure. -/
theorem difference (S : Set ℕ) (hd : 0 < limsup (density S) atTop) :
    ∃ s ∈ S, ∃ t ∈ S, ∃ n : ℕ, 0 < n ∧ s-t = n^2 := by
  classical
  let X := ℕ → Bool
  let : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric _
  let T : C(X,X) := ⟨fun x i => x (i+1), continuous_pi fun i => continuous_apply _⟩
  let z : X := fun i => decide (i+1 ∈ S)
  have it (n : ℕ) (x : X) (i : ℕ) : (T^[n] x) i = x (i+n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change T^[n] x (i+1) = _
      rw [ih, show i+1+n = i+(n+1) by omega]
  have bd (n) : density S n ≤ 1 := by
    unfold density
    by_cases h : n = 0
    · simp [h]
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range n)
  obtain ⟨N,hl,hn⟩ := exists_seq_tendsto_limsup (u := density S) (f := atTop)
    (isCoboundedUnder_le_of_le atTop (x := 0) (f := density S) (by intro n; unfold density; positivity))
    ⟨1,eventually_map.mpr (Eventually.of_forall bd)⟩
  obtain ⟨φ,hφ,I,hi,hc⟩ := extractMean T N hn (fun _ => z)
  obtain ⟨μ,prob,ht,rep⟩ := represent T hi
  let A : Set X := {x | x 0 = true}
  have cl : IsClopen A :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)
  have freq (B : Set X) (hb : IsClopen B) :
      Tendsto (fun k => Averages T z B (N (φ k))) atTop (𝓝 (μ.real B)) := by
    let f : C(X,ℝ) := ⟨B.indicator (fun _ => 1), hb.continuous_indicator continuous_const⟩
    have e : I f = μ.real B := by
      rw [← rep]
      change (∫ x, B.indicator (fun _ => (1:ℝ)) x ∂μ) = _
      rw [integral_indicator hb.isClosed.measurableSet]
      simp
    rw [← e]
    simpa only [InvariantMean.A, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, smul_eq_mul, Averages, pull, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, f] using hc f
  have eq (n) : Averages T z A n = density S n := by
    simp [Averages, density, Set.indicator, A, it, z, div_eq_inv_mul]
  have a := freq A cl
  simp_rw [eq] at a
  have pos : 0 < μ A := by
    have e := tendsto_nhds_unique a (hl.comp hφ.tendsto_atTop)
    exact (ENNReal.toReal_pos_iff.mp (show 0 < μ.real A by rwa [e])).1
  obtain ⟨n,hpos,hb⟩ := recurrence ht cl.isClosed.measurableSet pos
  let B := A ∩ (T^[n^2]) ⁻¹' A
  have b := freq B (cl.inter (cl.preimage (T.continuous.iterate _)))
  have hp : 0 < μ.real B := ENNReal.toReal_pos hb.ne' (measure_ne_top μ _)
  obtain ⟨k,hk⟩ := (b.eventually (lt_mem_nhds hp)).exists
  have ex : ∃ i : ℕ, T^[i] z ∈ B := by
    by_contra! h
    simp [Averages, Set.indicator, h] at hk
  obtain ⟨i,hi⟩ := ex
  simp [B,A,it,z] at hi
  exact ⟨_,hi.2,_,hi.1,n,hpos,by omega⟩


/-- ana.ergodic.squares.proof, both the measure and integer conclusions. -/
theorem squares {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] :
    (∀ {T : X → X}, MeasurePreserving T μ μ → ∀ {A : Set X}, MeasurableSet A →
      0 < μ A → ∃ n : ℕ, 0 < n ∧ 0 < μ (A ∩ (T^[n^2]) ⁻¹' A)) ∧
    (∀ S : Set ℕ, 0 < limsup (density S) atTop →
      ∃ s ∈ S, ∃ t ∈ S, ∃ n : ℕ, 0 < n ∧ s-t = n^2) :=
  by
    constructor
    · intro T ht A hm ha
      exact recurrence ht hm ha
    exact difference

end
end Arche.Lessons.Ergodic.Squares
