import Mathlib

open Filter Topology Finset MeasureTheory
noncomputable section
namespace Arche.Lessons.Ergodic.InvariantMean

variable {X : Type*} [MetricSpace X] [CompactSpace X] (T : C(X,X))

def Mean (I : C(X,ℝ) →ₗ[ℝ] ℝ) :=
  I 1 = 1 ∧ (∀ f, 0 ≤ f → 0 ≤ I f) ∧ ∀ f, I (f.comp T) = I f

def pull (i : ℕ) (f : C(X,ℝ)) : C(X,ℝ) := f.comp ⟨T^[i], T.continuous.iterate i⟩

def A (n : ℕ) : C(X,ℝ) →ₗ[ℝ] C(X,ℝ) where
  toFun f := (n : ℝ)⁻¹ • ∑ i ∈ range n, pull T i f
  map_add' f g := by
    have e (i) : pull T i (f+g) = pull T i f + pull T i g := rfl
    simp [e, sum_add_distrib, smul_add]
  map_smul' c f := by
    have e (i) : pull T i (c • f) = c • pull T i f := rfl
    simp only [e, ← smul_sum, RingHom.id_apply, smul_comm (n : ℝ)⁻¹ c]

lemma contract (n : ℕ) (f : C(X,ℝ)) : ‖A T n f‖ ≤ ‖f‖ := by
  by_cases hn : n = 0
  · simp [hn, A]
  have hp : (0 : ℝ) < n := by positivity
  change ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, pull T i f‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp]
  simpa using norm_sum_le_of_le (range n) (f := fun i => pull T i f)
    (n := fun _ => ‖f‖) (fun i _ => (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      fun x => f.norm_coe_le_norm (T^[i] x))

lemma test (n : ℕ) (x : X) (f g : C(X,ℝ)) :
    dist (A T n f x) (A T n g x) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousMap.sub_apply, ← map_sub]
  exact ((A T n (f-g)).norm_coe_le_norm x).trans (contract T n _)

lemma endpoint (n : ℕ) (f : C(X,ℝ)) (x : X) :
    ‖A T n (f.comp T) x - A T n f x‖ ≤ 2*‖f‖/n := by
  have e : (∑ i ∈ range n, pull T i (f.comp T)) - ∑ i ∈ range n, pull T i f =
      pull T n f - pull T 0 f := by
    have h (i) : pull T i (f.comp T) = pull T (i+1) f := by
      ext y
      exact congrArg f (Function.iterate_succ_apply' T i y).symm
    simp_rw [h, ← sum_sub_distrib]
    exact sum_range_sub (fun i => pull T i f) n
  rw [← ContinuousMap.sub_apply]
  simp only [A, LinearMap.coe_mk, AddHom.coe_mk, ← smul_sub, e, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (f.norm_coe_le_norm (T^[n] x)) (f.norm_coe_le_norm (T^[0] x)))

-- Rational polynomials in the distances to the dense sequence.
lemma distances [Nonempty X] : ∃ d : ℕ → C(X,ℝ), DenseRange d := by
  let v (i : ℕ) : C(X,ℝ) :=
    ⟨fun x => dist x (TopologicalSpace.denseSeq X i), by fun_prop⟩
  let ev : MvPolynomial ℕ ℚ →ₐ[ℚ] C(X,ℝ) := MvPolynomial.aeval v
  let B := ev.range.topologicalClosure
  have consts (c : ℝ) : algebraMap ℝ C(X,ℝ) c ∈ B := by
    have hc : Continuous (ContinuousMap.const X (β := ℝ)) := by fun_prop
    let u := ContinuousMap.const X (β := ℝ)
    have h : Set.MapsTo u (Set.range ((↑) : ℚ → ℝ)) (ev.range : Set C(X,ℝ)) := by
      rintro _ ⟨q,rfl⟩
      exact ev.range.algebraMap_mem q
    exact h.closure hc (Rat.denseRange_cast c)
  let D : Subalgebra ℝ C(X,ℝ) := { B.toSubsemiring with algebraMap_mem' := consts }
  have sep : D.SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
      (half_pos (dist_pos.mpr h))
    have m : v i ∈ D := subset_closure (s := (ev.range : Set C(X,ℝ)))
      ⟨MvPolynomial.X i,MvPolynomial.aeval_X v i⟩
    refine ⟨v i, ⟨v i,m,rfl⟩, ?_⟩
    change dist x (TopologicalSpace.denseSeq X i) ≠ dist y (TopologicalSpace.denseSeq X i)
    linarith [dist_triangle_right x y (TopologicalSpace.denseSeq X i)]
  obtain ⟨p,hp⟩ := exists_surjective_nat (MvPolynomial ℕ ℚ)
  refine ⟨ev ∘ p,fun f => ?_⟩
  rw [Set.range_comp,hp.range_eq,Set.image_univ]
  have e := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints D sep f
  change f ∈ closure (closure (Set.range ev)) at e
  rwa [closure_closure] at e

/-- ana.ergodic.invariant-mean.proof (a). Diagonal extraction on a dense sequence. -/
theorem extractMean (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (x : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ I, Mean T I ∧
      ∀ f, Tendsto (fun k => A T (n (φ k)) f (x (φ k))) atTop (𝓝 (I f)) := by
  let _ : Nonempty X := ⟨x 0⟩
  obtain ⟨d,dense⟩ := distances (X := X)
  let a (k : ℕ) (j : ℕ) : Set.Icc (-‖d j‖) ‖d j‖ :=
    ⟨A T (n k) (d j) (x k), abs_le.mp (by
      rw [← Real.norm_eq_abs]
      exact ((A T (n k) (d j)).norm_coe_le_norm _).trans (contract T _ _))⟩
  obtain ⟨l,φ,hφ,h⟩ := CompactSpace.tendsto_subseq a
  let b (f : C(X,ℝ)) (k : ℕ) := A T (n (φ k)) f (x (φ k))
  have cv (f : C(X,ℝ)) : ∃ t, Tendsto (b f) atTop (𝓝 t) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨j,hj⟩ := dense.exists_dist_lt f
      (show 0 < ε/3 by positivity)
    change dist f (d j) < ε/3 at hj
    have hd : Tendsto (b (d j)) atTop (𝓝 (l j).val) :=
      (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp h j)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hd.cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm k hk => ?_⟩
    have close (i) : dist (b f i) (b (d j) i) < ε/3 := lt_of_le_of_lt (test T _ _ _ _) hj
    linarith [dist_triangle (b f m) (b (d j) m) (b f k),
      dist_triangle (b (d j) m) (b (d j) k) (b f k), hN m hm k hk, close m,
      dist_comm (b f k) (b (d j) k), close k]
  choose L hL using cv
  let I : C(X,ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := fun f g => tendsto_nhds_unique (hL _) (by
      simpa [b] using (hL f).add (hL g))
    map_smul' := fun c f => tendsto_nhds_unique (hL _) (by
      simpa [b] using (hL f).const_smul c) }
  refine ⟨φ,hφ,I,⟨?_,?_,?_⟩,hL⟩
  · apply tendsto_nhds_unique (hL 1)
    apply tendsto_const_nhds.congr'
    filter_upwards [(hn.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with k hk
    have e (i) : pull T i 1 = 1 := rfl
    have hp : (n (φ k) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n (φ k) from hk).ne'
    simp [b, A, e, ← Nat.cast_smul_eq_nsmul ℝ, inv_mul_cancel₀ hp]
  · intro f hf
    apply ge_of_tendsto (hL f)
    filter_upwards with k
    simp only [b, A, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => hf _)
  · intro f
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique ((hL (f.comp T)).sub (hL f))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => endpoint T _ f _)
      ((tendsto_const_div_atTop_nhds_zero_nat (2*‖f‖)).comp (hn.comp hφ.tendsto_atTop))

omit [CompactSpace X] in
lemma fixed {I} (hi : Mean T I) (f : C(X,ℝ)) {n : ℕ} (hn : 0 < n) :
    I (A T n f) = I f := by
  have e (i) : I (pull T i f) = I f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have s : pull T (i+1) f = (pull T i f).comp T := by
        ext x
        exact congrArg f (Function.iterate_succ_apply T i x)
      rw [s, hi.2.2, ih]
  have hp : (n : ℝ) ≠ 0 := by positivity
  simp [A, map_sum, e, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_assoc, inv_mul_cancel₀ hp]
omit [CompactSpace X] in

lemma near {I} (hi : Mean T I) (f : C(X,ℝ)) (c ε : ℝ)
    (h : ∀ x, dist c (f x) < ε) : dist c (I f) ≤ ε := by
  have mono {g k : C(X,ℝ)} (h : g ≤ k) : I g ≤ I k := by
    simpa using hi.2.1 (k-g) (sub_nonneg.mpr h)
  have bd (x) := abs_lt.mp (show |c - f x| < ε by simpa [Real.dist_eq] using h x)
  have lo : (c-ε) • (1 : C(X,ℝ)) ≤ f := fun x => by
    change (c-ε)*1 ≤ f x
    linarith [bd x]
  have up : f ≤ (c+ε) • (1 : C(X,ℝ)) := fun x => by
    change f x ≤ (c+ε)*1
    linarith [bd x]
  have a := mono lo
  have b := mono up
  simp [hi.1] at a b
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- ana.ergodic.invariant-mean.proof (b). A failure of uniform convergence
produces a second invariant mean along a sequence of bad points. -/
theorem unique_iff [Nonempty X] : (∃! I, Mean T I) ↔
    ∀ f, ∃ c, TendstoUniformly (fun n x => A T n f x) (fun _ => c) atTop := by
  constructor
  · rintro ⟨I,_,hu⟩ f
    refine ⟨I f, Metric.tendstoUniformly_iff.mpr ?_⟩
    intro ε he
    by_contra bad
    obtain ⟨n,hn,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
    push Not at h
    choose x hx using h
    obtain ⟨φ,_,J,hj,hc⟩ := extractMean T n hn x
    rw [hu J hj] at hc
    obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (hc f) ε he).exists
    exact (hx (φ k)).not_gt (by rwa [dist_comm])
  · intro h
    obtain ⟨_,_,I,hi,_⟩ := extractMean T id tendsto_id (fun _ => Classical.arbitrary X)
    refine ⟨I,hi,fun J hj => ?_⟩
    ext f
    obtain ⟨c,hc⟩ := h f
    have eq (K) (hk : Mean T K) : c = K f := by
      by_contra hne
      have hp := dist_pos.mpr hne
      obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (Metric.tendstoUniformly_iff.mp hc _ (half_pos hp))).exists
      have b := near T hk (A T n f) c _ hs
      rw [fixed T hk f hn] at b
      linarith
    exact (eq J hj).symm.trans (eq I hi)

open AddCircle

local notation "S" => AddCircle (1 : ℝ)
def rot (a : ℝ) : C(S,S) := ⟨fun x => x + (a : S), by fun_prop⟩
def part (c : ℂ) (f : C(S,ℂ)) : C(S,ℝ) := ⟨fun x => (c*f x).re, by fun_prop⟩

lemma wave {a : ℝ} (ha : Irrational a) {I} (hi : Mean (rot a) I)
    (m : ℤ) (hm : m ≠ 0) (c : ℂ) : I (part c (AddCircle.fourier m)) = 0 := by
  let z := AddCircle.fourier m (a : S)
  have hz : z ≠ 1 := by
    intro h
    have e : m • (a : S) = 0 := by
      apply injective_toCircle one_ne_zero
      apply Subtype.ext
      rw [toCircle_zero]
      exact h
    rw [← AddCircle.coe_zsmul, coe_eq_zero_iff] at e
    obtain ⟨k,hk⟩ := e
    exact (ha.intCast_mul hm).ne_int k (by simpa [zsmul_eq_mul] using hk.symm)
  have mul (i : ℕ) (x : S) : AddCircle.fourier m ((rot a)^[i] x) = AddCircle.fourier m x * z^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc, ← ih]
      change AddCircle.fourier m (_ + (a : S)) = _
      simp only [z, AddCircle.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
  have unit (x : S) : ‖AddCircle.fourier m x‖ = 1 := by rw [AddCircle.fourier_apply]; simp
  by_contra h
  have hp := dist_pos.mpr (Ne.symm h)
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (‖c‖*(2/‖z-1‖))).eventually
      (gt_mem_nhds (half_pos hp)))).exists
  have b := near (rot a) hi (A (rot a) n (part c (AddCircle.fourier m))) 0 _ (fun x => by
    rw [dist_zero_left]
    have eq : A (rot a) n (part c (AddCircle.fourier m)) x =
        (n : ℝ)⁻¹ * (c * AddCircle.fourier m x * ∑ i ∈ range n, z^i).re := by
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.smul_apply,
        ContinuousMap.sum_apply, smul_eq_mul, mul_sum, Complex.re_sum]
      apply sum_congr rfl
      intro i _
      change (n : ℝ)⁻¹ * (c * AddCircle.fourier m ((rot a)^[i] x)).re = _
      rw [mul, ← mul_assoc c]
    rw [eq, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    apply lt_of_le_of_lt _ hs
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_mul, unit, mul_one, geom_sum_eq hz, norm_div]
    have uz : ‖z‖ = 1 := unit _
    gcongr
    exact (norm_sub_le _ _).trans (by simp [norm_pow, uz]; norm_num))
  rw [fixed _ hi _ hn] at b
  linarith

def haar : C(S,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂haarAddCircle
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_smul c f

/-- ana.ergodic.invariant-mean.proof (c). Compare invariant means on real
parts of trigonometric polynomials, then approximate in the supremum norm. -/
theorem rotation {a : ℝ} (ha : Irrational a) :
    (∃! I, Mean (rot a) I) ∧ ∀ I, Mean (rot a) I → ∀ f,
      I f = ∫ x in Set.Ioc (0 : ℝ) 1, f (x : S) := by
  have hh : Mean (rot a) haar := by
    refine ⟨by simp [haar], fun f hf => integral_nonneg (fun x => hf x),
      fun f => integral_add_right_eq_self (μ := haarAddCircle) f (a : S)⟩
  have uniq (I) (hi : Mean (rot a) I) : I = haar := by
    have agree (p : C(S,ℂ)) (h : p ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier 1))) :
        ∀ c, I (part c p) = haar (part c p) := by
      induction h using Submodule.span_induction with
      | mem p h =>
        obtain ⟨m,rfl⟩ := h
        intro c
        by_cases hm : m = 0
        · subst m
          have e : part c (AddCircle.fourier 0) = c.re • (1 : C(S,ℝ)) := by
            ext x
            simp [part]
          rw [e, map_smul, map_smul, hi.1, hh.1]
        rw [wave ha hi m hm, wave ha hh m hm]
      | zero =>
        intro c
        have e : part c 0 = 0 := by ext; simp [part]
        rw [e, map_zero, map_zero]
      | add p q _ _ hp hq =>
        intro c
        have e : part c (p+q) = part c p + part c q := by ext; simp [part, mul_add]
        rw [e, map_add, map_add, hp, hq]
      | smul r p _ hp =>
        intro c
        have e : part c (r • p) = part (c*r) p := by ext; simp [part, mul_assoc]
        rw [e, hp]
    ext f
    by_contra h
    have hd := dist_pos.mpr h
    let ε := dist (I f) (haar f) / 3
    have mem : f.realToRCLike ℂ ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier 1))).topologicalClosure :=
      by rw [AddCircle.span_fourier_closure_eq_top]; trivial
    obtain ⟨p,hp,he⟩ := Metric.mem_closure_iff.mp mem ε (by unfold ε; positivity)
    have close (K) (hk : Mean (rot a) K) : dist (K f) (K (part 1 p)) ≤ ε := by
      rw [dist_eq_norm, ← map_sub, ← dist_zero_left]
      apply near _ hk
      intro x
      rw [dist_zero_left, ContinuousMap.sub_apply, Real.norm_eq_abs]
      have b := ((f.realToRCLike ℂ - p).norm_coe_le_norm x)
      rw [dist_eq_norm] at he
      simpa [part] using lt_of_le_of_lt (Complex.abs_re_le_norm _) (b.trans_lt he)
    have b := close I hi
    rw [agree p hp] at b
    have d := close haar hh
    unfold ε at b d
    linarith [dist_triangle_right (I f) (haar f) (haar (part 1 p))]
  refine ⟨⟨haar,hh,uniq⟩, fun I hi f => ?_⟩
  rw [uniq I hi]
  change (∫ x, f x ∂haarAddCircle) = _
  rw [integral_haarAddCircle, ← AddCircle.integral_preimage 1 0 f]
  simp

/-- ana.ergodic.invariant-mean.proof, parts (a) through (c). -/
theorem invariantMean [Nonempty X] :
    (∀ (n : ℕ → ℕ) (_hn : Tendsto n atTop atTop) (x : ℕ → X),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ I, Mean T I ∧
      ∀ f, Tendsto (fun k => A T (n (φ k)) f (x (φ k))) atTop (𝓝 (I f))) ∧
    ((∃! I, Mean T I) ↔
    ∀ f, ∃ c, TendstoUniformly (fun n x => A T n f x) (fun _ => c) atTop) ∧
    (∀ a : ℝ, Irrational a →
    (∃! I, Mean (rot a) I) ∧ ∀ I, Mean (rot a) I → ∀ f,
      I f = ∫ x in Set.Ioc (0 : ℝ) 1, f (x : S)) :=
  ⟨extractMean T, unique_iff T, fun _ ha => rotation ha⟩

end Arche.Lessons.Ergodic.InvariantMean

