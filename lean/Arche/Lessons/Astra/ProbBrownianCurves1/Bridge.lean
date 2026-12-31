import Arche.Lessons.Astra.ProbBrownianCurves1.Shared

namespace Arche.Lessons.Astra.ProbBrownianCurves1.Bridge
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Arche.Lessons.Brownian
open Arche.Lessons.Brownian.Shared (IsBrownian integral_sub_mul_sub)
open Arche.Lessons.Brownian.GaussianVectors (IsGaussianVector)
open Arche.Lessons.Brownian.UnitInterval (IsBrownianOnUnit)
open Arche.Lessons.Astra.ProbBrownianCurves1.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B b : ℝ≥0 → Ω → ℝ} {Z : Cell → Ω → ℝ} {G : Ω → ℝ}

section Heights

omit [MeasurableSpace Ω] in
/-- Linear functions drop out. This is the normalized difference of the
two increments on the halves of d. -/
lemma halves (B : ℝ≥0 → Ω → ℝ) (d : Cell) :
    Y B d = fun ω => root d.1 *
      ((B (mid d) ω - B (p d) ω) - (B (q d) ω - B (mid d) ω)) := by
  ext ω
  rw [Y,coefficient]
  simp only [pin,mid_eq]
  ring

lemma lpY (h : IsBrownian B P) (d : Cell) : MemLp (Y B d) 2 P := by
  rw [halves]
  exact (((h.memLp _).sub (h.memLp _)).sub ((h.memLp _).sub (h.memLp _))).const_mul _

lemma crossY (h : IsBrownian B P) (d : Cell) {V : Ω → ℝ} (hv : MemLp V 2 P) :
    cross P (Y B d) V = root d.1 *
      ((cross P (B (mid d)) V - cross P (B (p d)) V) -
        (cross P (B (q d)) V - cross P (B (mid d)) V)) := by
  rw [halves, scale]
  congr 1
  exact (sub ((h.memLp _).sub (h.memLp _)) ((h.memLp _).sub (h.memLp _)) hv).trans
    (congrArg₂ (· - ·) (sub (h.memLp _) (h.memLp _) hv) (sub (h.memLp _) (h.memLp _) hv))

/-- If t is outside the open cell, the two halves contribute equally
to the covariance with B_t, including at a shared endpoint. -/
lemma exterior_zero (h : IsBrownian B P) (d : Cell) {t : ℝ≥0}
    (ht : t ≤ p d ∨ q d ≤ t) : cross P (Y B d) (B t) = 0 := by
  rw [crossY h d (h.memLp t)]
  simp only [cross_B h]
  rcases ht with l|u
  · rw [min_eq_right (l.trans (pm d).le), min_eq_right l,
      min_eq_right (l.trans (pos_point d).le)]
    ring
  · rw [min_eq_left ((mq d).le.trans u), min_eq_left ((pos_point d).le.trans u),
      min_eq_left u,mid_eq]
    ring

lemma unit_variance (h : IsBrownian B P) (d : Cell) : cross P (Y B d) (Y B d) = 1 := by
  have e : cross P (Y B d) (B (mid d)) = root d.1 * (1/2^d.1/2) := by
    rw [crossY h d (h.memLp _)]
    simp only [cross_B h, min_self, min_eq_left (pm d).le, min_eq_right (mq d).le]
    congr 1
    linarith [mid_eq d,width d]
  rw [crossY h d (lpY h d), swap P (B (mid d)), e, swap P (B (p d)), swap P (B (q d)),
    exterior_zero h d (.inl le_rfl), exterior_zero h d (.inr le_rfl)]
  have he := root_sq d.1
  field_simp
  linarith

lemma mid_outside (d e : Cell) (le : e.1 ≤ d.1) (ne : d ≠ e) :
    mid e ≤ p d ∨ q d ≤ mid e := by
  rcases le.eq_or_lt with k|k
  · rcases d with ⟨n,i⟩
    rcases e with ⟨m,j⟩
    change m = n at k
    subst m
    have ij : i ≠ j := by rintro rfl; exact ne rfl
    have mono : Monotone (point n) := fun _ _ ht =>
      div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    rcases lt_or_gt_of_ne ij with hi|hi
    · exact Or.inr ((mono (show i.val+1 ≤ j.val from hi)).trans (pm ⟨n,j⟩).le)
    · exact Or.inl ((mq ⟨n,j⟩).le.trans (mono (show j.val+1 ≤ i.val from hi)))
  · exact exterior d k _

lemma orthogonal (h : IsBrownian B P) (d e : Cell) (ne : d ≠ e) :
    cross P (Y B d) (Y B e) = 0 := by
  wlog le : e.1 ≤ d.1 generalizing d e
  · rw [swap]
    exact this e d ne.symm (le_of_not_ge le)
  rw [swap, crossY h e (lpY h d), swap P (B (mid e)), swap P (B (p e)), swap P (B (q e)),
    exterior_zero h d (mid_outside d e le ne),
    exterior_zero h d (t := p e) (exterior d le _),exterior_zero h d (t := q e) (exterior d le _)]
  ring

/-- Include the endpoint as the extra coordinate. -/
def joint (B : ℝ≥0 → Ω → ℝ) : Option Cell → Ω → ℝ
  | none => B 1
  | some d => Y B d

lemma measurable_joint (h : IsBrownian B P) (i : Option Cell) : Measurable (joint B i) := by
  cases i with
  | none => exact h.measurable _
  | some d =>
    rw [joint,halves]
    exact measurable_const.mul (((h.measurable _).sub (h.measurable _)).sub
      ((h.measurable _).sub (h.measurable _)))

lemma gaussian_joint (h : IsBrownian B P) {ι : Type*} [Fintype ι] (f : ι → Option Cell) :
    IsGaussianVector (fun ω i => joint B (f i) ω) P := by
  refine (rows h (fun i => (f i).elim 1 mid) (fun i => (f i).elim 1 p)
    (fun i => (f i).elim 1 q) (fun i => (f i).elim 1 (fun d => 2*root d.1))
    (fun i => (f i).elim 0 (fun d => -root d.1))
    (fun i => (f i).elim 0 (fun d => -root d.1))).congr (ae_of_all _ fun ω => ?_)
  ext i
  cases e : f i <;> simp [e,joint,halves]
  ring

end Heights

lemma diag (h : IsBrownian B P) (i : Option Cell) : cross P (joint B i) (joint B i) = 1 := by
  cases i with
  | none => simpa [joint,cross] using h.square 1
  | some d => exact unit_variance h d

lemma offdiag (h : IsBrownian B P) (i j : Option Cell) (ne : i ≠ j) :
    cross P (joint B i) (joint B j) = 0 := by
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some d => rw [swap]; exact exterior_zero h d (.inr (q_le d))
  | some d =>
    cases j with
    | none => exact exterior_zero h d (.inr (q_le d))
    | some e => exact orthogonal h d e (fun he => ne (congrArg some he))

/-- Step 1, applied simultaneously to any finite subset. -/
lemma standard (h : IsBrownian B P) :
    iIndepFun (joint B) P ∧ ∀ i, P.map (joint B i) = gaussianReal 0 1 := by
  constructor
  · rw [iIndepFun_iff_finset]
    intro s
    exact (Gaussian.law_of_uncorrelated (gaussian_joint h (fun i : s => i.val))
      (fun _ => 1) (fun i => by rw [NNReal.coe_one]; exact diag h i.val)
      (fun i j ne => offdiag h _ _ (fun he => ne (Subtype.ext he)))).1
  · intro i
    exact Gaussian.law_coord (gaussian_joint h (fun _ : Unit => i)) () 1
      (by rw [NNReal.coe_one]; exact diag h i)

lemma normals (h : IsBrownian B P) : Normals (Y B) P :=
  ⟨fun i => measurable_joint h (some i), (standard h).1.precomp (g := some) (fun _ _ => Option.some.inj),
    fun i => (standard h).2 (some i)⟩

lemma indep_end (h : IsBrownian B P) : IndepFun (vector (Y B)) (B 1) P := by
  let S := Set.range (@some Cell)
  let T : Set (Option Cell) := {none}
  have dis : Disjoint S T := by simp [S,T,Set.disjoint_singleton_right]
  have hi := (standard h).1.indepFun_set S T dis (measurable_joint h)
  let v : Cell → S := fun i => ⟨some i,i,rfl⟩
  let w : T := ⟨none,rfl⟩
  exact hi.comp (GaussianVectors.measurable_coords v) (measurable_pi_apply w)

lemma pin_zero (h : IsBrownian B P) (ω : Ω) : pin B 0 ω = 0 := by simp [pin,h.zero]
omit [MeasurableSpace Ω] in
lemma pin_one (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : pin B 1 ω = 0 := by simp [pin]

lemma pin_cont (h : IsBrownian B P) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t => pin B t ω) Time := by
  filter_upwards [h.continuous] with ω hw
  exact (hw.sub (NNReal.continuous_coe.mul continuous_const)).continuousOn

/-- Step 2 and its pathwise identity, with one common exceptional set. -/
lemma reconstruct (h : IsBrownian B P) :
    ∀ᵐ ω ∂P, Good (vector (Y B) ω) ∧
      TendstoUniformlyOn (sums (vector (Y B) ω)) (fun t => pin B t ω) atTop Time ∧
      (result (vector (Y B) ω) : Time → ℝ) = path (pin B) ω := by
  filter_upwards [pin_cont h] with ω hc
  let x := fun t => pin B t ω
  have hh : vector (Y B) ω = coefficient x := rfl
  rw [hh]
  obtain ⟨hg,he⟩ := expansion x (pin_zero h ω) (pin_one B ω) hc
  exact ⟨hg,uniform x (pin_zero h ω) (pin_one B ω) hc,funext he⟩

lemma pinned (h : IsBrownian B P) : IsBridge (pin B) P where
  measurable t _ := (h.measurable t).sub (measurable_const.mul (h.measurable 1))
  zero := pin_zero h
  one := pin_one B
  continuous := pin_cont h
  gaussian m t _ := by
    refine (rows h t (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun i => -(t i:ℝ))
      (fun _ => 0)).congr (ae_of_all _ fun ω => ?_)
    ext i
    simp [pin,sub_eq_add_neg]
  covariance s t hs ht := by
    change cross P (fun ω => B s ω - (s:ℝ)*B 1 ω) (fun ω => B t ω - (t:ℝ)*B 1 ω) = _
    have ls := (h.memLp 1).const_mul (s:ℝ)
    have lt := (h.memLp 1).const_mul (t:ℝ)
    have lx : MemLp (fun ω => B t ω - (t:ℝ)*B 1 ω) 2 P := (h.memLp t).sub lt
    rw [sub (h.memLp s) ls lx, scale,
      swap P (B s),swap P (B 1)]
    rw [sub (h.memLp t) lt (h.memLp s),sub (h.memLp t) lt (h.memLp 1),scale,scale]
    simp only [cross_B h, min_eq_left ht,min_eq_right hs,min_self,NNReal.coe_one]
    rw [min_comm t s]
    ring

section Transport

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {b' : ℝ≥0 → Ω' → ℝ}

/-- Transfer all finite vectors and their second moments along equality
of the process laws. Continuity and boundary values are handled pathwise. -/
lemma transport (h : IsBridge b P) (m : ∀ t ≤ 1, Measurable (b' t))
    (h0 : ∀ ω, b' 0 ω = 0) (h1 : ∀ ω, b' 1 ω = 0)
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (fun t => b' t ω) Time)
    (e : Q.map (path b') = P.map (path b)) : IsBridge b' Q := by
  have mp : Measurable (path b') := measurable_pi_iff.mpr fun t => m _ t.property
  refine ⟨m,h0,h1,hc,?_,?_⟩
  · intro n t ht
    let T : Fin n → Time := fun i => ⟨t i,ht i⟩
    obtain ⟨_,k,A,hA⟩ := h.gaussian n t ht
    refine ⟨(measurable_pi_iff.mpr (fun i => m (t i) (ht i))).aemeasurable,k,A,?_⟩
    have law := congrArg (Measure.map fun x : Time → ℝ => fun i => x (T i)) e
    rw [Measure.map_map (GaussianVectors.measurable_coords T) mp,
      Measure.map_map (GaussianVectors.measurable_coords T) h.measurable_path] at law
    exact law.trans hA
  · intro s t hs ht
    let F (x : Time → ℝ) := x ⟨s,hs⟩ * x ⟨t,ht⟩
    have mf : Measurable F := (measurable_pi_apply _).mul (measurable_pi_apply _)
    change ∫ ω, F (path b' ω) ∂Q = _
    rw [← integral_map mp.aemeasurable mf.aestronglyMeasurable, e,
      integral_map h.measurable_path.aemeasurable mf.aestronglyMeasurable]
    exact h.covariance s t hs ht

lemma result_meas : Measurable (fun z : Cell → ℝ => (result z : Time → ℝ)) :=
  measurable_pi_iff.mpr fun t =>
    (ContinuousMap.evalCLM ℝ t : C(Time,ℝ) →L[ℝ] ℝ).continuous.measurable.comp measurable_result

lemma transfer (h : Normals Z P) {W : ℝ≥0 → Ω' → ℝ} (hw : IsBrownian W Q) :
    (∀ᵐ ω ∂P, Good (vector Z ω)) ∧ P.map (path (limit Z)) = Q.map (path (pin W)) := by
  have law : P.map (vector Z) = Q.map (vector (Y W)) := h.law_vec.trans (normals hw).law_vec.symm
  have e := (reconstruct hw).mono (fun _ hω => hω.1)
  have eg : ∀ᵐ z ∂Q.map (vector (Y W)), Good z :=
    (ae_map_iff (normals hw).measurable_vec.aemeasurable good_meas).mpr e
  rw [← law] at eg
  refine ⟨ae_of_ae_map h.measurable_vec.aemeasurable eg,?_⟩
  let F := fun z : Cell → ℝ => (result z : Time → ℝ)
  have hp : path (limit Z) = F ∘ vector Z := funext fun ω => funext fun t => on_unit Z t ω
  have hq : F ∘ vector (Y W) =ᵐ[Q] path (pin W) :=
    (reconstruct hw).mono fun _ hω => hω.2.2
  rw [hp, ← Measure.map_map result_meas h.measurable_vec, law,
    Measure.map_map result_meas (normals hw).measurable_vec]
  exact Measure.map_congr hq

end Transport

/-- Part (a). Transfer the measurable event of uniform convergence and the
law of the limit from the roofs of an existing Brownian motion. -/
theorem series (hz : Normals Z P) :
    (∀ᵐ ω ∂P, TendstoUniformlyOn (sums (vector Z ω)) (fun t => limit Z t ω) atTop Time) ∧
    IsBridge (limit Z) P := by
  obtain ⟨S,ms,Q,W,_,hw⟩ := Construction.construction
  obtain ⟨hg,he⟩ := transfer hz hw
  exact ⟨hg.mono (fun _ z => uniform_result z),
    transport (pinned hw) (fun t _ => hz.measurable_limit t)
      (limit_zero Z) (limit_one Z) (ae_of_all _ (limit_cont Z)) he⟩

lemma independent (h : IsBrownian B P) : IndepFun (path (pin B)) (B 1) P := by
  have he := (indep_end h).comp result_meas (measurable_id (α := ℝ))
  exact he.congr ((reconstruct h).mono fun _ e => e.2.2) EventuallyEq.rfl

def event (B : ℝ≥0 → Ω → ℝ) (η : ℝ) := {ω | |B 1 ω| ≤ η}

omit [MeasurableSpace Ω] in
lemma event_eq (B : ℝ≥0 → Ω → ℝ) (η : ℝ) : event B η = B 1 ⁻¹' Icc (-η) η := by
  ext ω
  change |B 1 ω| ≤ η ↔ -η ≤ B 1 ω ∧ B 1 ω ≤ η
  exact abs_le

lemma positive (h : IsBrownian B P) {η : ℝ} (he : 0 < η) : 0 < P (event B η) := by
  rw [event_eq, ← Measure.map_apply (h.measurable _) measurableSet_Icc,
    h.law_pos zero_lt_one]
  by_contra! hz
  have e := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0) (nonpos_iff_eq_zero.mp hz)
  rw [Real.volume_Icc] at e
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < η - -η)).ne' e

lemma conditional_law (h : IsBrownian B P) {η : ℝ} (he : 0 < η) :
    (cond P (event B η)).map (path (pin B)) = P.map (path (pin B)) := by
  have := h.isProbabilityMeasure
  have m := (pinned h).measurable_path
  have nz := (positive h he).ne'
  rw [event_eq] at nz ⊢
  ext s hs
  rw [Measure.map_apply m hs, Measure.map_apply m hs,
    cond_apply (measurableSet_Icc.preimage (h.measurable _)),
    (independent h).symm.measure_inter_preimage_eq_mul _ _ measurableSet_Icc hs,
    ENNReal.inv_mul_cancel_left nz (measure_ne_top P _)]

omit [MeasurableSpace Ω] in
lemma close (B : ℝ≥0 → Ω → ℝ) {η : ℝ} {ω : Ω} (h : ω ∈ event B η) (t : ℝ≥0)
    (ht : t ≤ 1) : |B t ω - pin B t ω| ≤ η := by
  rw [pin,sub_sub_cancel,abs_mul,abs_of_nonneg t.coe_nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ht)).trans h

/-- Part (b), including the probability and path law under the condition. -/
theorem conditional (h : IsBrownian B P) {η : ℝ} (he : 0 < η) :
    0 < P (event B η) ∧ IsProbabilityMeasure (cond P (event B η)) ∧
    IsBridge (pin B) (cond P (event B η)) ∧
    (cond P (event B η)).map (path (pin B)) = P.map (path (pin B)) ∧
    ∀ᵐ ω ∂cond P (event B η), ∀ t ≤ 1, |B t ω - pin B t ω| ≤ η := by
  have := h.isProbabilityMeasure
  have m : MeasurableSet (event B η) := by rw [event_eq]; exact measurableSet_Icc.preimage (h.measurable _)
  have law := conditional_law h he
  refine ⟨positive h he, cond_isProbabilityMeasure (positive h he).ne',?_,law,?_⟩
  · exact transport (pinned h) (pinned h).measurable (pin_zero h) (pin_one B)
      ((pin_cont h).filter_mono cond_absolutelyContinuous.ae_le) law
  · exact (ae_cond_mem m).mono fun _ hw => close B hw

section Release

/-- Only use b on its stated domain, also when filling in the values of
the auxiliary process after time one. -/
def release (b : ℝ≥0 → Ω → ℝ) (G : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  b (min t 1) ω + (t:ℝ)*G ω

lemma normal_vector [IsProbabilityMeasure P] (mg : Measurable G)
    (lg : P.map G = gaussianReal 0 1) : IsGaussianVector (fun ω (_ : Unit) => G ω) P :=
  Gaussian.isGaussianVector_of_iIndepFun (X := fun _ : Unit => G)
    (fun _ => mg.aemeasurable) iIndepFun.of_subsingleton (fun _ => 1) (fun _ => lg)

lemma release_gaussian (h : IsBridge b P) (mg : Measurable G)
    (lg : P.map G = gaussianReal 0 1) (hi : IndepFun (path b) G P)
    (m : ℕ) (t : Fin m → ℝ≥0) (ht : ∀ i, t i ≤ 1) :
    IsGaussianVector (fun ω i => release b G (t i) ω) P := by
  have := h.probability
  let T (i : Fin m) : Time := ⟨t i,ht i⟩
  let L (x : ℝ) (i : Fin m) := (t i:ℝ)*x
  have l : Measurable L := measurable_pi_iff.mpr fun _ => measurable_const.mul measurable_id
  have g : IsGaussianVector (fun ω => L (G ω)) P := by
    refine ((normal_vector mg lg).mulVec
      (Matrix.of fun (i : Fin m) (_ : Unit) => (t i:ℝ))).congr (ae_of_all _ fun ω => ?_)
    ext i
    simp [Matrix.mulVec, dotProduct, L]
  have ind : IndepFun (fun ω i => b (t i) ω) (fun ω => L (G ω)) P :=
    hi.comp (GaussianVectors.measurable_coords T) l
  exact (Construction.add_of_indepFun (h.gaussian m t ht) g ind).congr
    (ae_of_all _ fun ω => by ext i; simp [release,min_eq_left (ht i),L])

lemma release_cov (h : IsBridge b P) (mg : Measurable G)
    (lg : P.map G = gaussianReal 0 1) (hi : IndepFun (path b) G P)
    {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) :
    cross P (release b G s) (release b G t) = (min s t:ℝ≥0) := by
  have := h.probability
  have mv : MemLp G 2 P := (normal_vector mg lg).memLp ()
  have v : cross P G G = 1 := by
    have e := GaussianVectors.second_moment 1
    rw [← lg, integral_map mg.aemeasurable (by fun_prop),NNReal.coe_one] at e
    exact e
  have e (u : ℝ≥0) (hu : u ≤ 1) : cross P (b u) G = 0 := by
    have ind : IndepFun (b u) G P := hi.comp (measurable_pi_apply (⟨u,hu⟩ : Time)) measurable_id
    rw [cross, ind.integral_fun_mul_eq_mul_integral (h.measurable u hu).aestronglyMeasurable
      mg.aestronglyMeasurable,h.mean hu,zero_mul]
  have mt : MemLp (fun ω => b t ω + (t:ℝ)*G ω) 2 P := (h.lp ht).add (mv.const_mul _)
  have hc : cross P (b t) (b s) = (min t s:ℝ≥0) - (t:ℝ)*s := h.covariance t s ht hs
  unfold release
  rw [min_eq_left hs,min_eq_left ht, add (h.lp hs) (mv.const_mul _) mt, scale,
      swap P (b s),swap P G,add (h.lp ht) (mv.const_mul _) (h.lp hs),
      add (h.lp ht) (mv.const_mul _) mv, scale,scale, v, hc, e t ht, swap P G, e s hs, min_comm t s]
  ring

lemma released (h : IsBridge b P) (mg : Measurable G)
    (lg : P.map G = gaussianReal 0 1) (hi : IndepFun (path b) G P) :
    IsBrownianOnUnit (release b G) P where
  measurable t := (h.measurable _ (min_le_right t 1)).add (measurable_const.mul mg)
  zero ω := by simp [release,h.zero]
  continuous := by
    filter_upwards [h.continuous] with ω hw
    exact (hw.congr (f := fun t => b t ω) (g := fun t => b (min t 1) ω)
      (fun t ht => by simp only [min_eq_left (show t ≤ 1 from ht)])).add
      (NNReal.continuous_coe.mul continuous_const).continuousOn
  gaussian := release_gaussian h mg lg hi
  covariance _ _ hs ht := release_cov h mg lg hi hs ht

/-- The increments condition in the definition of Brownian motion, with
times in the closed unit interval. -/
def Increments (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (m : ℕ) (t : Fin (m+1) → ℝ≥0), t 0 = 0 → StrictMono t → (∀ i, t i ≤ 1) →
    iIndepFun (fun (j : Fin m) ω => W (t j.succ) ω - W (t j.castSucc) ω) P ∧
    ∀ j : Fin m, P.map (fun ω => W (t j.succ) ω - W (t j.castSucc) ω) =
      gaussianReal 0 (t j.succ - t j.castSucc)

lemma increments (h : IsBrownianOnUnit B P) : Increments B P := by
  intro m t _ ht hu
  let a (i : Fin m) := t i.castSucc
  let b (i : Fin m) := t i.succ
  let s := Sum.elim a b
  have hs (i : Fin m ⊕ Fin m) : s i ≤ 1 := by cases i <;> exact hu _
  have g : IsGaussianVector (fun ω i => B (s i) ω) P := by
    refine ((h.gaussian _ (s ∘ finSumFinEquiv.symm) (fun _ => hs _)).comp
      finSumFinEquiv).congr (ae_of_all _ fun ω => ?_)
    ext i; simp
  have gv : IsGaussianVector (fun ω i => B (b i) ω - B (a i) ω) P := by
    refine (g.mulVec (Matrix.fromCols (-1) 1 : Matrix (Fin m) (Fin m ⊕ Fin m) ℝ)).congr
      (ae_of_all _ fun ω => ?_)
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, s, neg_add_eq_sub]
  have l (i : Fin m) : MemLp (B (a i)) 2 P := g.memLp (.inl i)
  have r (i : Fin m) : MemLp (B (b i)) 2 P := g.memLp (.inr i)
  have cov (i j : Fin m) :
      ∫ ω, (B (b i) ω - B (a i) ω) * (B (b j) ω - B (a j) ω) ∂P =
        (min (b i) (b j):ℝ≥0) - (min (b i) (a j):ℝ≥0) -
        ((min (a i) (b j):ℝ≥0) - (min (a i) (a j):ℝ≥0) : ℝ) := by
    rw [integral_sub_mul_sub (r i) (l i) (r j) (l j)]
    simp only [a,b,h.covariance _ _ (hu _) (hu _)]
  have ab (i : Fin m) : a i ≤ b i := ht.monotone Fin.castSucc_lt_succ.le
  refine Gaussian.law_of_uncorrelated gv (fun i => b i - a i) (fun i => ?_) fun i j hij => ?_
  · rw [cov,NNReal.coe_sub (ab i),min_self,min_self,min_eq_left (ab i),min_eq_right (ab i)]
    ring
  · rw [cov]
    rcases lt_or_gt_of_ne hij with lt|lt
    · have h : b i ≤ a j := ht.monotone (Fin.succ_le_castSucc_iff.mpr lt)
      rw [min_eq_left h,min_eq_left (h.trans (ab j)),min_eq_left ((ab i).trans h),
        min_eq_left ((ab i).trans (h.trans (ab j)))]
      ring
    · have h : b j ≤ a i := ht.monotone (Fin.succ_le_castSucc_iff.mpr lt)
      rw [min_eq_right h,min_eq_right (h.trans (ab i)),min_eq_right ((ab j).trans h),
        min_eq_right ((ab j).trans (h.trans (ab i)))]
      ring

end Release

section Roughness

/-- No finite right derivative anywhere before time one. Values outside
the unit interval are irrelevant to this condition. -/
def RoughRight (b : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ t : ℝ≥0, t < 1 → ∀ d : ℝ,
    ¬ HasDerivWithinAt (fun s : ℝ => b s.toNNReal ω) d (Ici (t:ℝ)) t

def replaceFirst (z : Ω × (ℕ → Ω)) (i : ℕ) := if i = 0 then z.1 else z.2 i

open Construction (glue glue_eq copies isBrownian_glue)

/-- Make the first sample explicit. This permits Fubini even for the
conclusion about all times at once, without assuming that the exceptional
set defined by the existence of a derivative is measurable. -/
lemma replace_law (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving replaceFirst (P.prod (copies P)) (copies P) := by
  have m : Measurable (@replaceFirst Ω) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i = 0
    · simpa only [replaceFirst,ite_eq_left h] using
        (measurable_fst : Measurable (Prod.fst : Ω × (ℕ → Ω) → Ω))
    · simpa only [replaceFirst,ite_eq_right h,Function.comp_def] using (measurable_pi_apply i
        (X := fun _ : ℕ => Ω)).comp (measurable_snd (α := Ω))
  refine ⟨m,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet ht)]
  by_cases h : 0 ∈ s
  · have eq : replaceFirst ⁻¹' Set.pi (↑s) t =
        t 0 ×ˢ Set.pi (↑(s.erase 0)) t := by
      ext z
      simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_erase,replaceFirst]
      constructor
      · intro hz
        exact ⟨by simpa using hz 0 h, fun i hi => by
          simpa only [ite_eq_right hi.1] using hz i hi.2⟩
      · rintro ⟨l,r⟩ i hi
        split_ifs with he
        · exact he.symm ▸ l
        · exact r i ⟨he,hi⟩
    rw [eq,Measure.prod_prod]
    have hm : ∀ i ∈ s.erase 0, MeasurableSet (t i) := fun i hi => ht i (Finset.mem_erase.mp hi).2
    rw [copies,Measure.infinitePi_pi _ hm]
    exact Finset.mul_prod_erase s (fun i => P (t i)) h
  · have eq : replaceFirst ⁻¹' Set.pi (↑s) t = univ ×ˢ Set.pi (↑s) t := by
      ext z
      simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,mem_univ,true_and,replaceFirst]
      exact forall_congr' fun i => forall_congr' fun hi =>
        by rw [ite_eq_right (show i ≠ 0 by rintro rfl; exact h hi)]
    rw [eq,Measure.prod_prod,measure_univ,one_mul,copies,Measure.infinitePi_pi _ ht]

/-- On the product the motion agrees through time one with the supplied
sample. The remaining independent copies form its Brownian continuation. -/
lemma unit_rough [IsProbabilityMeasure P] (h : IsBrownianOnUnit B P) :
    ∀ᵐ ω ∂P, RoughRight B ω := by
  have hp := (replace_law P).quasiMeasurePreserving.ae (Rough.rough (isBrownian_glue h))
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with ω ho
  obtain ⟨v,hv⟩ := ho.exists
  intro t ht d hd
  refine hv ⟨t,d,hd.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici⟩
  have lt : (t:ℝ) < 1 := by exact_mod_cast ht
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds lt)] with s hs
  have hs' : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using
    (show s < 1 from hs).le)
  simpa [replaceFirst] using
    glue_eq h (t := s.toNNReal) (k := 0) (by simp) (by simpa using hs') (replaceFirst (ω,v))

def lifted (b : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω × ℝ) := b t ω.1

lemma lifted_bridge (h : IsBridge b P) : IsBridge (lifted b) (P.prod (gaussianReal 0 1)) := by
  have := h.probability
  have mp : MeasurePreserving Prod.fst (P.prod (gaussianReal 0 1)) P := measurePreserving_fst
  refine transport h (fun t ht => (h.measurable t ht).comp measurable_fst)
    (fun ω => h.zero ω.1) (fun ω => h.one ω.1) (mp.quasiMeasurePreserving.ae h.continuous) ?_
  change (P.prod _).map (path b ∘ Prod.fst) = _
  rw [← Measure.map_map h.measurable_path measurable_fst, mp.map_eq]

/-- Adjoin a fresh standard normal on a separate coordinate. Adding its
linear path preserves existence of a right derivative, a contradiction. -/
lemma right (h : IsBridge b P) : ∀ᵐ ω ∂P, RoughRight b ω := by
  have := h.probability
  let Q := P.prod (gaussianReal 0 1)
  have lg : Q.map Prod.snd = gaussianReal 0 1 := measurePreserving_snd.map_eq
  have hi : IndepFun (path (lifted b)) Prod.snd Q :=
    indepFun_prod h.measurable_path (measurable_id (α := ℝ))
  have hw := released (lifted_bridge h) measurable_snd lg hi
  filter_upwards [Measure.ae_ae_of_ae_prod (unit_rough hw)] with ω ho
  obtain ⟨z,hz⟩ := ho.exists
  intro t ht d hd
  have linear : HasDerivAt (fun s : ℝ => s*z) z (t:ℝ) := by
    simpa using (hasDerivAt_id' (t:ℝ)).mul_const z
  apply hz t ht (d+z)
  refine (hd.add linear.hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  have lt : (t:ℝ) < 1 := by exact_mod_cast ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds lt)] with s hs hs'
  have l : 0 ≤ s := t.coe_nonneg.trans hs
  have u : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using
    (show s < 1 from hs').le)
  simp [release,lifted,min_eq_left u,Real.coe_toNNReal _ l]

end Roughness

def reverse (b : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) := b (1-t)

lemma reversed (h : IsBridge b P) : IsBridge (reverse b) P where
  measurable _ _ := h.measurable _ tsub_le_self
  zero ω := by simp [reverse,h.one]
  one ω := by simp [reverse,h.zero]
  continuous := by
    filter_upwards [h.continuous] with ω hw
    have c : Continuous (fun t : ℝ≥0 => 1-t) := by fun_prop
    have e : MapsTo (fun t : ℝ≥0 => 1-t) Time Time := fun t _ =>
      (show 1-t ≤ (1:ℝ≥0) from tsub_le_self)
    exact hw.comp c.continuousOn e
  gaussian m t _ := h.gaussian m (fun i => 1-t i) (fun _ => tsub_le_self)
  covariance s t hs ht := by
    rw [reverse,reverse,h.covariance _ _ tsub_le_self tsub_le_self,
      NNReal.coe_min,NNReal.coe_min,NNReal.coe_sub hs,NNReal.coe_sub ht,NNReal.coe_one]
    rcases le_total (s:ℝ) (t:ℝ) with l|l
    · rw [min_eq_right (sub_le_sub_left l 1), min_eq_left l]; ring
    · rw [min_eq_left (sub_le_sub_left l 1), min_eq_right l]; ring

omit [MeasurableSpace Ω] in
/-- A left derivative at one would give a right derivative of the
reversed bridge at zero by composition with s ↦ 1−s. -/
lemma no_left {ω : Ω} (h : RoughRight (reverse b) ω) (d : ℝ) :
    ¬ HasDerivWithinAt (fun s : ℝ => b s.toNNReal ω) d (Iic 1) 1 := by
  intro hd
  have ref : HasDerivWithinAt (fun s : ℝ => 1-s) (-1) (Ici 0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_sub 1).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => 1-s) (Ici 0) (Iic 1) :=
    fun s hs => sub_le_self _ (show 0 ≤ s from hs)
  have hc := hd.comp_of_eq (0:ℝ) ref hm (by norm_num)
  have h0 := h 0 zero_lt_one (d * -1)
  rw [NNReal.coe_zero] at h0
  apply h0
  refine hc.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE (by norm_num : (0:ℝ) < 1)] with s hs
  have l : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hs.2)
  change b (1-s.toNNReal) ω = b (1-s).toNNReal ω
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sub l, NNReal.coe_one,Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]

theorem rough (h : IsBridge b P) :
    ∀ᵐ ω ∂P, RoughRight b ω ∧
      (∀ d, ¬ HasDerivWithinAt (fun s : ℝ => b s.toNNReal ω) d (Iic 1) 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ¬ DifferentiableWithinAt ℝ (fun s : ℝ => b s.toNNReal ω)
        (Icc 0 1) t) := by
  filter_upwards [right h,right (reversed h)] with ω hr hl
  refine ⟨hr,no_left hl,fun t ht hd => ?_⟩
  rcases ht.2.eq_or_lt with rfl|lt
  · exact no_left hl _ (hd.hasDerivWithinAt.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one))
  · have l : t.toNNReal < 1 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.1,NNReal.coe_one]
      exact lt
    have e := hr _ l
    rw [Real.coe_toNNReal _ ht.1] at e
    exact e _ (hd.hasDerivWithinAt.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE lt) (Icc_subset_Icc_left ht.1)))

/-- The typical height, measured by root mean square. -/
def amplitude (n : ℕ) := 1/(2*root n)

lemma rms (h : Normals Z P) (d : Cell) :
    Real.sqrt (∫ ω, (Z d ω / (2*root d.1))^2 ∂P) = amplitude d.1 := by
  have v := GaussianVectors.second_moment 1
  rw [← h.law d,integral_map (h.measurable d).aemeasurable (by fun_prop),NNReal.coe_one] at v
  have hv : ∫ ω, (Z d ω)^2 ∂P = 1 := by simpa [sq] using v
  have a : 0 ≤ amplitude d.1 := by have := root_pos d.1; unfold amplitude; positivity
  simp_rw [div_pow, integral_div, hv]
  rw [← Real.sqrt_sq a,amplitude,div_pow,one_pow]

lemma ratio (n : ℕ) : amplitude (n+1) = Real.sqrt (1/2)*amplitude n := by
  have r : root (n+1) = root n * Real.sqrt 2 := by
    rw [root, root,pow_succ,Real.sqrt_mul (by positivity)]
  have hp := root_pos n
  unfold amplitude
  rw [r,Real.sqrt_div (by norm_num),Real.sqrt_one]
  field_simp

lemma approx_ratio : (1:ℝ)/2 < Real.sqrt (1/2) ∧ |Real.sqrt (1/2)-0.707| < 0.0005 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have p := Real.sqrt_nonneg (1/2)
  rw [abs_lt]
  constructor
  · nlinarith
  · constructor <;> nlinarith

/-- prob.brownian.bridge.proof. The four conclusions hold on an arbitrary
probability space. The process law in (b) uses the entire restricted path.
The last conjunct records the scale comparison in the remark. -/
theorem certificate (P : Measure Ω) :
    (∀ Z : Cell → Ω → ℝ, Normals Z P →
      (∀ᵐ ω ∂P, TendstoUniformlyOn (sums (vector Z ω)) (fun t => limit Z t ω) atTop Time) ∧
      IsBridge (limit Z) P) ∧
    (∀ B : ℝ≥0 → Ω → ℝ, IsBrownian B P →
      IsBridge (pin B) P ∧ IndepFun (path (pin B)) (B 1) P ∧
      (iIndepFun (joint B) P ∧ ∀ i, P.map (joint B i) = gaussianReal 0 1) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn (sums (vector (Y B) ω)) (fun t => pin B t ω) atTop Time) ∧
      (∀ η ω, ω ∈ event B η → ∀ t ≤ 1, |B t ω - pin B t ω| ≤ η) ∧
      (∀ η : ℝ, 0 < η →
        0 < P (event B η) ∧ IsProbabilityMeasure (cond P (event B η)) ∧
        IsBridge (pin B) (cond P (event B η)) ∧
        (cond P (event B η)).map (path (pin B)) = P.map (path (pin B)) ∧
        ∀ᵐ ω ∂cond P (event B η), ∀ t ≤ 1, |B t ω - pin B t ω| ≤ η)) ∧
    (∀ b : ℝ≥0 → Ω → ℝ, IsBridge b P → ∀ G : Ω → ℝ, Measurable G →
      P.map G = gaussianReal 0 1 → IndepFun (path b) G P →
      (∀ t ≤ 1, ∀ ω, release b G t ω = b t ω + (t:ℝ)*G ω) ∧
      IsBrownianOnUnit (release b G) P ∧ Increments (release b G) P) ∧
    (∀ b : ℝ≥0 → Ω → ℝ, IsBridge b P →
      ∀ᵐ ω ∂P, RoughRight b ω ∧
        (∀ d, ¬ HasDerivWithinAt (fun s : ℝ => b s.toNNReal ω) d (Iic 1) 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ¬ DifferentiableWithinAt ℝ (fun s : ℝ => b s.toNNReal ω)
          (Icc 0 1) t)) ∧
    ((∀ Z : Cell → Ω → ℝ, Normals Z P → ∀ d,
        Real.sqrt (∫ ω, (Z d ω / (2*root d.1))^2 ∂P) = amplitude d.1) ∧
      (∀ n, amplitude (n+1) = Real.sqrt (1/2)*amplitude n) ∧
      (1:ℝ)/2 < Real.sqrt (1/2) ∧ |Real.sqrt (1/2)-0.707| < 0.0005) := by
  refine ⟨fun _ => series, fun B h => ⟨pinned h,independent h,standard h,
    (reconstruct h).mono (fun _ hw => hw.2.1),fun _ _ => close B,fun _ => conditional h⟩,
    fun b h G mg lg hi => ?_,fun _ => rough,fun _ => rms,ratio,approx_ratio⟩
  have w := released h mg lg hi
  exact ⟨fun t ht ω => by rw [release,min_eq_left ht],w,increments w⟩

end
end Arche.Lessons.Astra.ProbBrownianCurves1.Bridge
