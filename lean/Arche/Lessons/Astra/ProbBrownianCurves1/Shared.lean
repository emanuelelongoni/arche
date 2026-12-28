import Mathlib
import Arche.Lessons.Brownian.Construction
import Arche.Lessons.Brownian.Rough

namespace Arche.Lessons.Astra.ProbBrownianCurves1.Shared
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal
open Arche.Lessons.Brownian
open Arche.Lessons.Brownian.Shared (IsBrownian integral_sub_mul_sub)
open Arche.Lessons.Brownian.GaussianVectors (IsGaussianVector)
open Arche.Lessons.Brownian.UnitInterval (IsBrownianOnUnit)

abbrev Time := Iic (1:ℝ≥0)
abbrev Cell := Σ n : ℕ, Fin (2^n)

instance compactTime : CompactSpace Time := by
  apply isCompact_iff_compactSpace.mp
  unfold Time
  rw [show Iic (1:ℝ≥0) = Icc 0 1 by ext; simp]
  exact isCompact_Icc

def point (n j : ℕ) : ℝ≥0 := (j:ℝ≥0) / 2^n
def p (d : Cell) := point d.1 d.2.val
def q (d : Cell) := point d.1 (d.2.val+1)
def mid (d : Cell) := point (d.1+1) (2*d.2.val+1)
def root (n : ℕ) : ℝ := √((2:ℝ)^n)

lemma root_pos (n : ℕ) : 0 < root n := by unfold root; positivity
lemma root_sq (n : ℕ) : root n ^ 2 = 2^n := Real.sq_sqrt (by positivity)
lemma root_eq (n : ℕ) : root n = (2:ℝ)^((n:ℝ)/2) := by
  rw [root, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num)]
  congr 1
  ring

lemma pos_point (d : Cell) : p d < q d := by
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast d.2.val.lt_succ_self

lemma q_le (d : Cell) : q d ≤ 1 := by
  rw [q,point,div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast d.2.isLt

@[simp] lemma point_coe (n j : ℕ) : (point n j : ℝ) = j / 2^n := by simp [point]
lemma mid_eq (d : Cell) : (mid d:ℝ) = ((p d:ℝ) + q d)/2 := by
  simp only [mid,p,q,point_coe,pow_succ]
  push_cast
  ring
lemma width (d : Cell) : (q d:ℝ) - p d = 1 / 2^d.1 := by
  simp [p,q,← sub_div]
lemma pm (d : Cell) : p d < mid d := by
  rw [← NNReal.coe_lt_coe, mid_eq]
  linarith [NNReal.coe_lt_coe.mpr (pos_point d)]
lemma mq (d : Cell) : mid d < q d := by
  rw [← NNReal.coe_lt_coe, mid_eq]
  linarith [NNReal.coe_lt_coe.mpr (pos_point d)]

lemma even_point (n j : ℕ) : point (n+1) (2*j) = point n j := by
  apply NNReal.eq
  simp only [point_coe,pow_succ]
  push_cast
  ring

/-- A grid point of level k cannot lie strictly inside a level n cell for k ≤ n. -/
lemma exterior (d : Cell) {k : ℕ} (h : k ≤ d.1) (j : ℕ) :
    point k j ≤ p d ∨ q d ≤ point k j := by
  have e : point k j = point d.1 (2^(d.1-k)*j) := by
    apply NNReal.eq
    simp only [point_coe]
    push_cast
    have e : (2:ℝ)^d.1 = 2^(d.1-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [e]
    field_simp
  rw [e]
  have mono : Monotone (point d.1) := fun _ _ ht =>
    div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  rcases le_or_gt (2^(d.1-k)*j) d.2.val with l|l
  · exact Or.inl (mono l)
  · exact Or.inr (mono l)

/-- Local abscissa in a cell. On [p,q] it runs from 0 to 1. -/
def u (n j : ℕ) (t : ℝ≥0) : ℝ := 2^n * (t:ℝ) - j
def roof (n j : ℕ) (t : ℝ≥0) := max 0 (min (2*u n j t) (2*(1-u n j t)))

def coefficient (x : ℝ≥0 → ℝ) (d : Cell) :=
  2*root d.1*(x (mid d) - (x (p d) + x (q d))/2)

def sums (z : Cell → ℝ) (m : ℕ) (t : ℝ≥0) :=
  ∑ n ∈ Finset.range m, ∑ j : Fin (2^n), z ⟨n,j⟩ / (2*root n) * roof n j.val t

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B b : ℝ≥0 → Ω → ℝ} {Z : Cell → Ω → ℝ} {G : Ω → ℝ}

def path (b : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : Time) := b t.val ω
def pin (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := B t ω - (t:ℝ)*B 1 ω
def Y (B : ℝ≥0 → Ω → ℝ) (d : Cell) (ω : Ω) :=
  coefficient (fun t => pin B t ω) d

/-- Independent standard normals indexed by exactly the roofs of the statement. -/
structure Normals (Z : Cell → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  law : ∀ i, P.map (Z i) = gaussianReal 0 1

/-- The Gaussian convention is the centered one of prob.brownian.gaussian.
Only the values with t ≤ 1 enter any conditions on the process. -/
structure IsBridge (b : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t ≤ 1, Measurable (b t)
  zero : ∀ ω, b 0 ω = 0
  one : ∀ ω, b 1 ω = 0
  continuous : ∀ᵐ ω ∂P, ContinuousOn (fun t => b t ω) (Iic 1)
  gaussian : ∀ (m : ℕ) (t : Fin m → ℝ≥0), (∀ i, t i ≤ 1) →
    IsGaussianVector (fun ω i => b (t i) ω) P
  covariance : ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 →
    ∫ ω, b s ω * b t ω ∂P = (min s t:ℝ≥0) - (s:ℝ)*t

section Interpolation

lemma cont_roof (n j : ℕ) : Continuous (roof n j) := by unfold roof u; fun_prop

lemma u_mem {n j : ℕ} {t : ℝ≥0} :
    u n j t ∈ Icc (0:ℝ) 1 ↔ t ∈ Icc (point n j) (point n (j+1)) := by
  simp only [u, mem_Icc, ← NNReal.coe_le_coe, point_coe, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ (by positivity : 0 < (2:ℝ)^n), le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

lemma exists_cell (n : ℕ) {t : ℝ≥0} (ht : t ≤ 1) :
    ∃ j : Fin (2^n), u n j.val t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,hj,h1,h2⟩ := Interpolation.exists_piece (by positivity)
    (UnitInterval.pow_mul_le ht n)
  have l : (j:ℝ) ≤ 2^n * (t:ℝ) := by exact_mod_cast h1
  have r : 2^n * (t:ℝ) ≤ j+1 := by exact_mod_cast h2
  exact ⟨⟨j,hj⟩,sub_nonneg.mpr l,sub_le_iff_le_add.mpr (by simpa [add_comm] using r)⟩

lemma shape (n j : ℕ) (t : ℝ≥0) :
    (u n j t ≤ 0 ∨ 1 ≤ u n j t → roof n j t = 0) ∧
    (u n j t ∈ Icc (0:ℝ) (1/2) → roof n j t = 2*u n j t) ∧
    (u n j t ∈ Icc (1/2:ℝ) 1 → roof n j t = 2*(1-u n j t)) := by
  unfold roof
  refine ⟨?_,?_,?_⟩
  · rintro (h|h)
    · exact max_eq_left ((min_le_left _ _).trans (by linarith))
    · exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · rintro ⟨l,r⟩
    rw [min_eq_left (by linarith),max_eq_right (by linarith)]
  · rintro ⟨l,r⟩
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]

lemma peak (d : Cell) : roof d.1 d.2.val (mid d) = 1 := by
  have e : u d.1 d.2.val (mid d) = 1/2 := by
    rw [u,mid,point_coe,pow_succ]
    push_cast
    field_simp
    ring
  norm_num [roof,e]

lemma next_sum (x : ℝ≥0 → ℝ) (n : ℕ) (j : Fin (2^n)) {t : ℝ≥0}
    (ht : u n j.val t ∈ Icc (0:ℝ) 1) :
    sums (coefficient x) (n+1) t = sums (coefficient x) n t +
      (x (mid ⟨n,j⟩) - (x (point n j.val) + x (point n (j.val+1)))/2)*roof n j.val t := by
  rw [sums, Finset.sum_range_succ, Finset.sum_eq_single j]
  · have e := root_pos n
    change sums _ _ _ + (2*root n*_)/(2*root n)*_ = _
    rw [mul_div_cancel_left₀ _ (by positivity)]
    rfl
  · intro l _ hl
    have hz : roof n l.val t = 0 := by
      apply (shape _ _ _).1
      unfold u at *
      obtain ⟨h,h'⟩ := ht
      rcases lt_or_gt_of_ne hl with le|le
      · right
        linarith [show (l.val:ℝ)+1 ≤ j.val by exact_mod_cast le]
      · left
        linarith [show (j.val:ℝ)+1 ≤ l.val by exact_mod_cast le]
    rw [hz,mul_zero]
  · simp

lemma interpolate (x : ℝ≥0 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) (n : ℕ)
    (j : ℕ) (hj : j < 2^n) {t : ℝ≥0} (ht : u n j t ∈ Icc (0:ℝ) 1) :
    sums (coefficient x) n t =
      (1-u n j t)*x (point n j) + u n j t*x (point n (j+1)) := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [this, sums, point, h0, h1]
  | succ n ih =>
    rw [pow_succ] at hj
    rcases Nat.even_or_odd' j with ⟨l,rfl|rfl⟩
    · have h : l < 2^n := by omega
      have e : u (n+1) (2*l) t = 2*u n l t := by unfold u; rw [pow_succ]; push_cast; ring
      rw [e] at ht
      obtain ⟨lo,hi⟩ := ht
      have hu : u n l t ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [next_sum x n ⟨l,h⟩ hu, ih l h hu, even_point, e,
        (shape n l t).2.1 ⟨by linarith,by linarith⟩]
      simp only [mid]
      ring
    · have h : l < 2^n := by omega
      have e : u (n+1) (2*l+1) t = 2*u n l t-1 := by unfold u; rw [pow_succ]; push_cast; ring
      rw [e] at ht
      obtain ⟨lo,hi⟩ := ht
      have hu : u n l t ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [next_sum x n ⟨l,h⟩ hu, ih l h hu, show 2*l+1+1 = 2*(l+1) by omega,
        even_point, e, (shape n l t).2.2 ⟨by linarith,by linarith⟩]
      simp only [mid]
      ring

end Interpolation

/-- The uniform continuity modulus controls both endpoint errors of the
interpolating chord, including at the boundary of the interval. -/
lemma uniform (x : ℝ≥0 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) (hc : ContinuousOn x Time) :
    TendstoUniformlyOn (sums (coefficient x)) x atTop Time := by
  have K : IsCompact Time := isCompact_iff_compactSpace.mpr inferInstance
  have U := K.uniformContinuousOn_of_continuous hc
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp U ε he
  have shrink : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [shrink.eventually (gt_mem_nhds hd)] with n hn
  intro t ht
  obtain ⟨j,hj⟩ := exists_cell n ht
  let d : Cell := ⟨n,j⟩
  have l : p d ≤ t := (u_mem.mp hj).1
  have r : t ≤ q d := (u_mem.mp hj).2
  have small : (q d:ℝ) - p d < δ := by rw [width]; exact hn
  have ll := NNReal.coe_le_coe.mpr l
  have rr := NNReal.coe_le_coe.mpr r
  have left := hu t ht (p d) ((pos_point d).le.trans (q_le d)) (by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr ll)]; linarith)
  have right := hu t ht (q d) (q_le d) (by
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr rr)]; linarith)
  rw [interpolate x h0 h1 n j.val j.isLt hj]
  rw [Real.dist_eq] at left right ⊢
  let a := u n j.val t
  change |x t - ((1-a)*x (p d) + a*x (q d))| < ε
  have h : 0 ≤ a := hj.1
  have h' : a ≤ 1 := hj.2
  have maxlt := max_lt left right
  calc
    _ = |(1-a)*(x t-x (p d)) + a*(x t-x (q d))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ max |x t-x (p d)| |x t-x (q d)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
      linarith [mul_le_mul_of_nonneg_left (le_max_left |x t-x (p d)| |x t-x (q d)|)
        (sub_nonneg.mpr h'), mul_le_mul_of_nonneg_left
          (le_max_right |x t-x (p d)| |x t-x (q d)|) h]
    _ < ε := maxlt

def tent (n j : ℕ) : C(Time,ℝ) :=
  ⟨fun t => roof n j t.val, (cont_roof n j).comp continuous_subtypeVal⟩

def approximant (m : ℕ) (z : Cell → ℝ) : C(Time,ℝ) :=
  ∑ n ∈ Finset.range m, ∑ j : Fin (2^n), (z ⟨n,j⟩ / (2*root n)) • tent n j.val

lemma eval (m : ℕ) (z : Cell → ℝ) (t : Time) :
    approximant m z t = sums z m t.val := by
  simp [approximant, sums, tent]

lemma sm (m : ℕ) : StronglyMeasurable (approximant m) := by
  apply Continuous.stronglyMeasurable
  unfold approximant
  fun_prop

def Good (z : Cell → ℝ) := ∃ x : C(Time,ℝ), Tendsto (fun m => approximant m z) atTop (𝓝 x)

lemma good_meas : MeasurableSet {z | Good z} :=
  StronglyMeasurable.measurableSet_exists_tendsto sm

open scoped Classical in
def result (z : Cell → ℝ) : C(Time,ℝ) :=
  if Good z then limUnder atTop (fun m => approximant m z) else 0

lemma measurable_result : Measurable result := by
  unfold result
  exact Measurable.ite good_meas (StronglyMeasurable.limUnder sm).measurable measurable_const

lemma good_result {z : Cell → ℝ} (hz : Good z) :
    Tendsto (fun m => approximant m z) atTop (𝓝 (result z)) := by
  rw [result,ite_eq_left hz]
  obtain ⟨x,hx⟩ := hz
  rwa [hx.limUnder_eq]

def clamp (t : ℝ≥0) : Time := ⟨min t 1,min_le_right t (1:ℝ≥0)⟩

def limit (Z : Cell → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  result (fun i => Z i ω) (clamp t)

omit [MeasurableSpace Ω] in
lemma on_unit (Z : Cell → Ω → ℝ) (t : Time) (ω : Ω) :
    limit Z t.val ω = result (fun i => Z i ω) t := by
  rw [limit, show clamp t.val = t from Subtype.ext (min_eq_left (show t.val ≤ 1 from t.property))]

lemma uniform_result {z : Cell → ℝ} (hz : Good z) :
    TendstoUniformlyOn (sums z) (fun t => result z (clamp t)) atTop Time := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have e : (fun t => result z (clamp t)) ∘ (Subtype.val : Time → ℝ≥0) = result z := by
    ext t
    change result z (clamp t.val) = _
    rw [show clamp t.val = t from Subtype.ext (min_eq_left (show t.val ≤ 1 from t.property))]
  rw [e]
  simpa only [eval] using ContinuousMap.tendsto_iff_tendstoUniformly.mp (good_result hz)

lemma expansion (x : ℝ≥0 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) (hc : ContinuousOn x Time) :
    Good (coefficient x) ∧ ∀ t : Time, result (coefficient x) t = x t.val := by
  let y : C(Time,ℝ) := ⟨fun t => x t.val, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have e : Tendsto (fun m => approximant m (coefficient x)) atTop (𝓝 y) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    simp only [eval]
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (uniform x h0 h1 hc)
  have hg : Good (coefficient x) := ⟨y,e⟩
  exact ⟨hg, fun t => DFunLike.congr_fun (tendsto_nhds_unique (good_result hg) e) t⟩

omit [MeasurableSpace Ω] in
lemma limit_zero (Z : Cell → Ω → ℝ) (ω : Ω) : limit Z 0 ω = 0 := by
  let z := fun d => Z d ω
  by_cases hz : Good z
  · have h := (uniform_result hz).tendsto_at (show (0:ℝ≥0) ∈ Time from show (0:ℝ≥0) ≤ 1 from zero_le)
    have e (m : ℕ) : sums z m 0 = 0 := by
      unfold sums
      apply Finset.sum_eq_zero
      intro n _
      apply Finset.sum_eq_zero
      intro j _
      rw [(shape n _ 0).1 (.inl (by simp [u])), mul_zero]
    simp only [e] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · change result z (clamp 0) = 0
    rw [result,ite_eq_right hz]
    rfl

omit [MeasurableSpace Ω] in
lemma limit_one (Z : Cell → Ω → ℝ) (ω : Ω) : limit Z 1 ω = 0 := by
  let z := fun d => Z d ω
  by_cases hz : Good z
  · have h := (uniform_result hz).tendsto_at (show (1:ℝ≥0) ∈ Time from show (1:ℝ≥0) ≤ 1 from le_rfl)
    have e (m : ℕ) : sums z m 1 = 0 := by
      unfold sums
      apply Finset.sum_eq_zero
      intro n _
      apply Finset.sum_eq_zero
      intro j _
      have h : (j.val:ℝ)+1 ≤ 2^n := by exact_mod_cast j.isLt
      rw [(shape n _ 1).1 (.inr (by simp only [u, NNReal.coe_one,mul_one]; linarith)),mul_zero]
    simp only [e] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · change result z (clamp 1) = 0
    rw [result,ite_eq_right hz]
    rfl

omit [MeasurableSpace Ω] in
lemma limit_cont (Z : Cell → Ω → ℝ) (ω : Ω) : ContinuousOn (fun t => limit Z t ω) Time := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : Time.domRestrict (fun t => limit Z t ω) = result (fun i => Z i ω) := by
    funext t
    exact on_unit Z t ω
  rw [e]
  exact (result _).continuous

def vector {ι : Type*} (x : ι → Ω → ℝ) (ω : Ω) (i : ι) := x i ω

lemma Normals.measurable_vec (h : Normals Z P) : Measurable (vector Z) :=
  measurable_pi_iff.mpr h.measurable

lemma Normals.law_vec (h : Normals Z P) :
    P.map (vector Z) = Measure.infinitePi (fun _ : Cell => gaussianReal 0 1) := by
  have := h.independent.isProbabilityMeasure
  unfold vector
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map h.measurable).mp h.independent]
  simp_rw [h.law]

lemma Normals.measurable_limit (h : Normals Z P) (t : ℝ≥0) : Measurable (limit Z t) :=
  ((ContinuousMap.evalCLM ℝ (clamp t) : C(Time,ℝ) →L[ℝ] ℝ).continuous.measurable.comp
    measurable_result).comp h.measurable_vec

lemma IsBridge.measurable_path (h : IsBridge b P) : Measurable (path b) :=
  measurable_pi_iff.mpr fun t => h.measurable _ t.property

lemma IsBridge.probability (h : IsBridge b P) : IsProbabilityMeasure P :=
  (h.gaussian 0 (fun _ => 0) (fun _ => zero_le)).isProbabilityMeasure

lemma IsBridge.lp (h : IsBridge b P) {t : ℝ≥0} (ht : t ≤ 1) : MemLp (b t) 2 P :=
  (h.gaussian 1 (fun _ => t) (fun _ => ht)).memLp 0

lemma IsBridge.mean (h : IsBridge b P) {t : ℝ≥0} (ht : t ≤ 1) : ∫ ω, b t ω ∂P = 0 :=
  Gaussian.mean_zero (h.gaussian 1 (fun _ => t) (fun _ => ht)) 0

section Moments

def cross (P : Measure Ω) (X Y : Ω → ℝ) : ℝ := ∫ ω, X ω * Y ω ∂P

lemma swap (P : Measure Ω) (X Y : Ω → ℝ) : cross P X Y = cross P Y X := by
  simp only [cross, mul_comm]

lemma scale (P : Measure Ω) (a : ℝ) (X Y : Ω → ℝ) :
    cross P (fun ω => a * X ω) Y = a * cross P X Y := by
  simp only [cross, mul_assoc, integral_const_mul]

lemma sub {X Y W : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hw : MemLp W 2 P) :
    cross P (fun ω => X ω - Y ω) W = cross P X W - cross P Y W := by
  simp_rw [cross, sub_mul]
  exact integral_sub (hx.integrable_mul hw) (hy.integrable_mul hw)

lemma add {X Y W : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hw : MemLp W 2 P) :
    cross P (fun ω => X ω + Y ω) W = cross P X W + cross P Y W := by
  simp_rw [cross, add_mul]
  exact integral_add (hx.integrable_mul hw) (hy.integrable_mul hw)

/-- For each output take a fixed linear combination of three input times.
The chosen times may repeat across rows and within a row. -/
lemma rows (h : IsBrownian B P) {ι : Type*} [Fintype ι]
    (s t u : ι → ℝ≥0) (a b c : ι → ℝ) :
    IsGaussianVector (fun ω i => a i*B (s i) ω + b i*B (t i) ω + c i*B (u i) ω) P := by
  classical
  let T (k : ι × Fin 3) := ![s k.1,t k.1,u k.1] k.2
  let A : Matrix ι (ι × Fin 3) ℝ := Matrix.of fun i k =>
    if i = k.1 then ![a i,b i,c i] k.2 else 0
  refine ((h.gaussianVector T).mulVec A).congr (ae_of_all _ fun ω => ?_)
  ext i
  simp [mulVec, dotProduct, Fintype.sum_prod_type, T, A, Fin.sum_univ_succ, ite_mul,
    add_assoc]

lemma cross_B (h : IsBrownian B P) (s t : ℝ≥0) : cross P (B s) (B t) = (min s t:ℝ≥0) :=
  h.covariance s t

end Moments

end
end Arche.Lessons.Astra.ProbBrownianCurves1.Shared
