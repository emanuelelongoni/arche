import Arche.Lessons.LinearOde.ConstantCoefficients
import Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Rules

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Impulse
open Set Filter Topology MeasureTheory Polynomial
open Arche.Lessons.LinearOde.ConstantCoefficients Shared
open scoped ContDiff
noncomputable section

structure Kernel (P : Polynomial ℂ) (k : smooth) : Prop where
  monic : P.Monic
  pos : 0 < P.natDegree
  eq : (aeval D P) k = 0
  init : ∀ i < P.natDegree, ((D^i) k).val 0 = if i+1 = P.natDegree then 1 else 0

def Answer (P : Polynomial ℂ) (g x : Signal) : Prop :=
  ∃ y : ℕ → Signal, EqOn x (y 0) (Ici 0) ∧
    (∀ i < P.natDegree, y i 0 = 0 ∧ ∀ t ≥ 0, HasDerivWithinAt (y i) (y (i+1) t) (Ici 0) t) ∧
    ∀ t ≥ 0, y P.natDegree t + ∑ i : Fin P.natDegree, P.coeff i * y i t = g t

variable {P : Polynomial ℂ} {k : smooth} {g : Signal}

lemma diff (k : smooth) : Differentiable ℝ k.val :=
  (show ContDiff ℝ ∞ k.val from k.property).differentiable (by simp)

-- Short-interval estimate as in OperatorSemigroups.Duhamel.
lemma short {G : ℝ → ℝ → ℂ} (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in t..u, G u s) (G t t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := (t, t))) c hc
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
  rw [intervalIntegral.integral_same, sub_zero, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s => G u s).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have hs' : |s - t| ≤ |u - t| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
  rw [Metric.mem_ball, Real.dist_eq] at hu
  rw [← dist_eq_norm]
  refine (h (x := (u, s)) ?_).le
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨hu, hs'.trans_lt hu⟩

lemma derivative (k : smooth) (hg : ContinuousOn g (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (conv k.val g) (k.val 0 * g t + conv (D k).val g t) (Ici 0) t := by
  let G := fun s : ℝ => g (max s 0)
  have cg : Continuous G := hg.comp_continuous (by fun_prop) (fun s => le_max_right s (0:ℝ))
  have cs (u : ℝ) (f : smooth) : Continuous fun s => f.val (u-s)*G s :=
    ((diff f).continuous.comp (continuous_const.sub continuous_id)).mul cg
  have cv (u : ℝ) (hu : 0 ≤ u) (f : smooth) :
      conv f.val g u = ∫ s in (0:ℝ)..u, f.val (u-s)*G s := by
    rw [conv,intervalIntegral.integral_of_le hu,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp [G,max_eq_left hs.1.le]
  have ck : Continuous fun z : ℝ × ℝ => (D k).val (z.1-z.2)*G z.2 :=
    ((diff (D k)).continuous.comp (continuous_fst.sub continuous_snd)).mul (cg.comp continuous_snd)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod (isCompact_Icc (a := 0) (b := t))).exists_bound_of_continuousOn ck.continuousOn
  have h1 : HasDerivAt (fun u => ∫ s in (0:ℝ)..t, k.val (u-s)*G s)
      (∫ s in (0:ℝ)..t, (D k).val (t-s)*G s) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun u s => (D k).val (u-s)*G s) (bound := fun _ => C)
      (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
      (Eventually.of_forall fun u => (cs u k).aestronglyMeasurable)
      ((cs t k).intervalIntegrable _ _) (cs t (D k)).aestronglyMeasurable
      (Eventually.of_forall fun s hs u hu => ?_) (continuous_const.intervalIntegrable _ _)
      (Eventually.of_forall fun s _ u _ => ?_)).2
    · rw [uIoc_of_le ht] at hs
      exact hC (u,s) ⟨hu,Ioc_subset_Icc_self hs⟩
    · exact (((diff k (u-s)).hasDerivAt.comp_sub_const u s).mul_const (G s))
  have h2 := short (G := fun u s => k.val (u-s)*G s)
    (((diff k).continuous.comp (continuous_fst.sub continuous_snd)).mul (cg.comp continuous_snd)) t
  rw [sub_self,show G t = g t by simp [G,max_eq_left ht]] at h2
  rw [cv t ht]
  refine (h2.add h1).hasDerivWithinAt.congr (fun u hu => ?_) ?_ <;>
    simp only [Pi.add_apply, intervalIntegral.integral_same]
  · rw [cv u hu,add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((cs u k).intervalIntegrable _ _) ((cs u k).intervalIntegrable _ _)).symm
  · rw [cv t ht,zero_add]

abbrev Vec (P : Polynomial ℂ) := Fin P.natDegree → ℂ

def companion (P : Polynomial ℂ) : Vec P →ₗ[ℂ] Vec P where
  toFun x i := if h : i.val+1 < P.natDegree then x ⟨i.val+1,h⟩ else
    -∑ j : Fin P.natDegree, P.coeff j * x j
  map_add' x y := by
    funext i
    simp [mul_add,Finset.sum_add_distrib]
    split <;> simp [add_comm]
  map_smul' c x := by
    funext i
    simp [Finset.mul_sum, mul_left_comm c]

lemma uniqueness (hn : 0 < P.natDegree) {x y : Signal} (hx : Answer P g x)
    (hy : Answer P g y) : EqOn x y (Ici 0) := by
  obtain ⟨u,ex,du,eu⟩ := hx
  obtain ⟨v,ey,dv,ev⟩ := hy
  let w : ℝ → Vec P := fun t i => u i t - v i t
  let A := (companion P).toContinuousLinearMap
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt w (A (w t)) (Ici 0) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    have d := ((du i i.isLt).2 t ht).sub ((dv i i.isLt).2 t ht)
    suffices e : A (w t) i = u (i.val+1) t - v (i.val+1) t by rw [e]; exact d
    change companion P (w t) i = _
    simp only [companion,LinearMap.coe_mk,AddHom.coe_mk,w,mul_sub,Finset.sum_sub_distrib]
    split
    · rfl
    · rename_i h
      rw [show i.val+1 = P.natDegree by omega]
      linear_combination -(eu t ht) + ev t ht
  have h0 : w 0 = 0 := by
    funext i
    simp [w,(du i i.isLt).1,(dv i i.isLt).1]
  intro t ht
  have hz : EqOn w (fun _ => 0) (Icc 0 t) := ODE_solution_unique (v := fun _ => A)
    (fun _ => A.lipschitzWith)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) continuousOn_const
    (fun s _ => by simp; exact hasDerivWithinAt_const _ _ _) h0
  rw [ex ht,ey ht]
  exact sub_eq_zero.mp (congrFun (hz (right_mem_Icc.mpr ht)) ⟨0,hn⟩)

lemma relation (h : Kernel P k) :
    (D^P.natDegree) k + ∑ i : Fin P.natDegree, P.coeff i • ((D^i.val) k) = 0 := by
  have e := h.eq
  rw [aeval_eq_sum_range,Finset.sum_range_succ, h.monic.coeff_natDegree,one_smul,
    add_comm,LinearMap.add_apply, LinearMap.sum_apply] at e
  simp only [LinearMap.smul_apply] at e
  rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i • ((D^i) k))]
  exact e

def evaluation (t : ℝ) : smooth →ₗ[ℂ] ℂ where
  toFun f := f.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma applied (h : Kernel P k) (t : ℝ) :
    ((D^P.natDegree) k).val t + ∑ i : Fin P.natDegree, P.coeff i * ((D^i.val) k).val t = 0 := by
  have e := congrArg (evaluation t) (relation h)
  rw [map_add,map_sum,map_zero] at e
  simp only [map_smul,smul_eq_mul] at e
  exact e


lemma integrate {S : Set ℝ} {v : ℕ → Signal}
    (hi : ∀ i, IntegrableOn (v i) S)
    (e : ∀ t, v P.natDegree t + ∑ i : Fin P.natDegree, P.coeff i * v i t = 0) :
    (∫ t in S, v P.natDegree t) +
    ∑ i : Fin P.natDegree, P.coeff i * ∫ t in S, v i t = 0 := by
  have hs (i : Fin P.natDegree) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun t => P.coeff i * v i t) S := (hi i).const_mul _
  have h : (∫ t in S, v P.natDegree t +
      ∑ i : Fin P.natDegree, P.coeff i * v i t) = 0 := by simp_rw [e]; simp
  rw [integral_add (hi _) (integrable_finsetSum _ hs),integral_finsetSum _ hs] at h
  simp_rw [integral_const_mul] at h
  exact h

theorem response (h : Kernel P k) (hg : ContinuousOn g (Ici 0)) :
    Answer P g (conv k.val g) ∧ ∀ x, Answer P g x → EqOn x (conv k.val g) (Ici 0) := by
  suffices hx : Answer P g (conv k.val g) from ⟨hx,fun _ ha => uniqueness h.pos ha hx⟩
  let K := fun i : ℕ => ((D^i) k).val
  let y := fun i : ℕ => fun t => (if i = P.natDegree then g t else 0) + conv (K i) g t
  have yl (i : ℕ) (hi : i < P.natDegree) : y i = conv (K i) g := by simp [y,hi.ne]
  refine ⟨y,by rw [yl 0 h.pos]; intro t _; rfl,?_,?_⟩
  · intro i hi
    rw [yl i hi]
    refine ⟨by simp [conv],?_⟩
    intro t ht
    have d := derivative ((D^i) k) hg t ht
    rw [h.init i hi] at d
    simp only [y,K,pow_succ' D i,mul_apply_eq_comp]
    by_cases e : i+1 = P.natDegree <;> simpa [e] using d
  · intro t ht
    have e := integrate (P := P) (S := Ioo 0 t)
      (v := fun i s => K i (t-s)*g s) (fun i => ?_) (fun s => ?_)
    · simp only [y,ite_true, Fin.isLt,ne_of_lt,ite_false,zero_add,conv]
      rw [add_assoc,e,add_zero]
    · have hc : Continuous (fun s => K i (t-s)) := (diff _).continuous.comp
        (continuous_const.sub continuous_id)
      exact ((hc.continuousOn.mul (hg.mono Icc_subset_Ici_self)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    · simp_rw [← mul_assoc,← Finset.sum_mul,← add_mul]
      exact congrArg (fun c : ℂ => c*g s) (applied h (t-s)) |>.trans (zero_mul _)


def Growth (b : ℝ) (x : smooth) := ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖x.val t‖ ≤ C * Real.exp (b*t)

lemma mode_bound (z : ℂ) {b : ℝ} (hb : z.re < b) (j : ℕ) :
    Growth b (Arche.Lessons.LinearOde.ConstantCoefficients.weight z (mon j)) := by
  have hd := sub_pos.mpr hb
  refine ⟨j.factorial / (b-z.re)^j, by positivity, fun t ht => ?_⟩
  change ‖Complex.exp (z*t)*(t : ℂ)^j‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have e := Real.pow_div_factorial_le_exp ((b-z.re)*t) (by positivity) j
  rw [mul_pow,div_le_iff₀ (by positivity)] at e
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left e (Real.exp_pos (z.re*t)).le using 1
  · ring
  · rw [← mul_assoc, ← Real.exp_add,show z.re*t+(b-z.re)*t=b*t by ring,mul_comm]

theorem growth (h : Kernel P k) {b : ℝ} (hb : ∀ z : ℂ, P.IsRoot z → z.re < b) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖((D^i) k).val t‖ ≤ C * Real.exp (b*t) := by
  classical
  let s := P.roots.toFinset
  let φ := (Fintype.equivFin s).symm
  let z := fun j => (φ j).val
  let m := fun j => P.roots.count (z j)
  have ep : P = poly z m := by
    refine ((IsAlgClosed.splits P).eq_prod_roots_of_monic h.monic).trans ?_
    rw [Finset.prod_multiset_map_count, ← Finset.prod_coe_sort]
    exact (Equiv.prod_comp φ (fun a => (X - C a.val)^P.roots.count a.val)).symm
  have hk : ((D^i) k) ∈ LinearMap.ker (aeval D (poly z m)) := by
    rw [← ep,LinearMap.mem_ker]
    have ec : aeval D P * D^i = D^i * aeval D P := by
      simpa using congrArg (aeval D) (mul_comm P (X^i))
    rw [← mul_apply_eq_comp,ec,mul_apply_eq_comp,h.eq,map_zero]
  rw [← (functions z (Subtype.val_injective.comp φ.injective) m).2] at hk
  apply Submodule.span_induction (p := fun x _ => Growth b x) _ _ _ _ hk
  · rintro _ ⟨j,rfl⟩
    exact mode_bound _ (hb _ ((mem_roots h.monic.ne_zero).mp
      (Multiset.mem_toFinset.mp (φ j.1).property))) _
  · exact ⟨0,le_rfl,fun t _ => by change ‖(0:ℂ)‖ ≤ _; simp⟩
  · rintro x y _ _ ⟨C,hC,e⟩ ⟨A,hA,f⟩
    refine ⟨C+A,add_nonneg hC hA,fun t ht => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (e t ht) (f t ht))
  · rintro a x _ ⟨C,hC,e⟩
    refine ⟨‖a‖*C,by positivity,fun t ht => ?_⟩
    change ‖a*x.val t‖ ≤ _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e t ht) (norm_nonneg _)

lemma betweenRoots (h : Kernel P k) {a : ℝ} (ha : ∀ z : ℂ, P.IsRoot z → z.re < a) :
    ∃ b : ℝ, b < a ∧ ∀ z : ℂ, P.IsRoot z → z.re < b := by
  classical
  have hd : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree h.monic.ne_zero]
    exact_mod_cast h.pos.ne'
  obtain ⟨x,hx⟩ := (IsAlgClosed.splits P).exists_eval_eq_zero hd
  have hm (z) : z ∈ P.roots.toFinset ↔ P.IsRoot z := by
    rw [Multiset.mem_toFinset,mem_roots h.monic.ne_zero]
  obtain ⟨y,hy,maximal⟩ := Finset.exists_max_image P.roots.toFinset Complex.re ⟨x,(hm _).mpr hx⟩
  obtain ⟨b,hb,bl⟩ := exists_between (ha y ((hm _).mp hy))
  exact ⟨b,bl,fun z hz => (maximal z ((hm z).mpr hz)).trans_lt hb⟩

theorem priceIdentity (h : Kernel P k) {p : ℂ} (hp : ∀ z : ℂ, P.IsRoot z → z.re < p.re) :
    IntegrableOn (fun t => Shared.weight p t * k.val t) (Ioi 0) ∧ P.eval p * lap k.val p = 1 := by
  obtain ⟨b,hb,bl⟩ := betweenRoots h hp
  let f := fun i : ℕ => ((D^i) k).val
  let v := fun (i : ℕ) (t : ℝ) => Shared.weight p t * f i t
  have hw : Continuous (Shared.weight p) := by unfold Shared.weight; fun_prop
  have estimate (i : ℕ) : IntegrableOn (v i) (Ioi 0) ∧ Tendsto (v i) atTop (𝓝 0) := by
    obtain ⟨C,hC,e⟩ := growth h bl i
    have bound (t : ℝ) (ht : 0 < t) : ‖v i t‖ ≤ C * Real.exp ((b-p.re)*t) := by
      rw [show v i t = Shared.weight p t * f i t from rfl,norm_mul,norm_weight]
      refine (mul_le_mul_of_nonneg_left (e t ht.le) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm,← Real.exp_add]
      ring_nf
    constructor
    · refine Integrable.mono' ((integrableOn_exp_mul_Ioi (sub_neg.mpr hb) 0).const_mul C)
        ((hw.mul (diff ((D^i) k)).continuous).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using bound t ht
    · have hl := ((Real.tendsto_exp_atBot).comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hb))).const_mul C
      rw [mul_zero] at hl
      exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono bound) hl
  have recu (i : ℕ) (hi : i < P.natDegree) :
      lap (f (i+1)) p = p * lap (f i) p - (if i+1 = P.natDegree then 1 else 0) := by
    rw [← h.init i hi]
    apply Rules.ibp _ (estimate i).1 (estimate (i+1)).1
      ((diff ((D^i) k)).continuous.continuousWithinAt) (estimate i).2
    intro t _
    simp only [f,pow_succ' D i,mul_apply_eq_comp]
    exact (diff _ t).hasDerivAt
  have low (i : ℕ) (hi : i < P.natDegree) : lap (f i) p = p^i * lap k.val p := by
    induction i with
    | zero => rw [pow_zero,one_mul]; rfl
    | succ i ih => rw [recu i (by omega),ih (by omega),ite_eq_right hi.ne,sub_zero,pow_succ']; ring
  have top : lap (f P.natDegree) p = p^P.natDegree * lap k.val p - 1 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    rw [hi,recu i (by omega),low i (by omega),ite_eq_left hi.symm,pow_succ']; ring
  have sum : lap (f P.natDegree) p + ∑ i : Fin P.natDegree, P.coeff i * lap (f i) p = 0 := by
    apply integrate (P := P) (v := v) (fun i => (estimate i).1)
    intro t
    simp only [v,mul_left_comm _ (Shared.weight p t),← Finset.mul_sum,← mul_add]
    rw [show f P.natDegree t + ∑ i : Fin P.natDegree, P.coeff i * f i t = 0 from applied h t,mul_zero]
  rw [top] at sum
  simp_rw [fun i : Fin P.natDegree => low i i.isLt,← mul_assoc,← Finset.sum_mul] at sum
  rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i * p^i)] at sum
  refine ⟨(estimate 0).1,?_⟩
  rw [eval_eq_sum_range,Finset.sum_range_succ,h.monic.coeff_natDegree,one_mul]
  linear_combination sum

theorem price (h : Kernel P k) {p : ℂ} (hp : ∀ z : ℂ, P.IsRoot z → z.re < p.re) :
    lap k.val p = 1 / P.eval p := by
  have e := (priceIdentity h hp).2
  exact (eq_div_iff (left_ne_zero_of_mul_eq_one e)).mpr ((mul_comm _ _).trans e)

def Pulse (g : ℝ → ℝ → ℝ) := ∀ e > 0, ContinuousOn (g e) (Ici 0) ∧
  (∀ s ≥ 0, 0 ≤ g e s) ∧ (∀ s ≥ e, g e s = 0) ∧ (∫ s in (0:ℝ)..e, g e s) = 1

lemma push (h : Kernel P k) (g : ℝ → ℝ → ℝ) (hg : Pulse g)
    (x : ℝ → Signal) (hx : ∀ e > 0, Answer P (fun s => g e s) (x e))
    (δ T : ℝ) (hδ : 0 < δ) (_ht : δ < T) :
    TendstoUniformlyOn x k.val (𝓝[>] 0) (Icc δ T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨d,hd,close⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous
      (diff k).continuous.continuousOn) (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with e he0 hed hle
  change 0 < e at he0
  change e < d at hed
  change e < δ at hle
  obtain ⟨cg,pos,off,mass⟩ := hg e he0
  intro t ht
  have ht0 := hδ.le.trans ht.1
  have het := hle.le.trans ht.1
  let G : Signal := fun s => g e s
  have cG : ContinuousOn G (Ici 0) := cg.ofReal
  let F := fun s => k.val (t-s)*G s
  have cF : ContinuousOn F (Ici 0) := (((diff k).continuous.comp
    (continuous_const.sub continuous_id)).continuousOn.mul cG)
  have xe : x e t = ∫ s in Ioo (0:ℝ) e, F s := by
    rw [(response h cG).2 _ (hx e he0) ht0,conv, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo]
    change (∫ s in Ioc (0:ℝ) t, F s) = _
    rw [← intervalIntegral.integral_of_le ht0,← intervalIntegral.integral_of_le he0.le]
    have i1 : IntervalIntegrable F volume 0 e := (cF.mono (show Icc 0 e ⊆ Ici 0 from Icc_subset_Ici_self)).intervalIntegrable_of_Icc he0.le
    have i2 : IntervalIntegrable F volume e t := (cF.mono (show Icc e t ⊆ Ici 0 from fun _ hs => he0.le.trans hs.1)).intervalIntegrable_of_Icc het
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have ez : (∫ s in e..t, F s) = 0 := by
      rw [intervalIntegral.integral_of_le het]
      exact setIntegral_eq_zero_of_forall_eq_zero (fun s hs => by simp [F,G,off s hs.1.le])
    rw [ez,add_zero]
  rw [intervalIntegral.integral_of_le he0.le,integral_Ioc_eq_integral_Ioo] at mass
  have mg : (∫ s in Ioo (0:ℝ) e, G s) = 1 := by
    unfold G
    rw [integral_complex_ofReal,mass,Complex.ofReal_one]
  have hi : IntegrableOn (g e) (Ioo 0 e) :=
    ((cg.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ic : IntegrableOn G (Ioo 0 e) :=
    ((cG.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have iF : IntegrableOn F (Ioo 0 e) :=
    ((cF.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have eq : k.val t = ∫ s in Ioo (0:ℝ) e, k.val t * G s := by rw [integral_const_mul,mg,mul_one]
  rw [dist_eq_norm,xe,eq,← integral_sub (ic.const_mul _) iF]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul (ε/2)) _)
  · rw [integral_const_mul,mass,mul_one]; exact half_lt_self he
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have q := close t ⟨ht0,ht.2⟩ (t-s) ⟨by linarith [hs.2],by linarith [ht.2,hs.1]⟩
      (by rw [Real.dist_eq,sub_sub_cancel,abs_of_pos hs.1]; exact hs.2.trans hed)
    rw [dist_eq_norm] at q
    dsimp only [F,G]
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos s hs.1.le)]
    exact mul_le_mul_of_nonneg_right q.le (pos s hs.1.le)

theorem firstThree (h : Kernel P k) :
    (∀ g : Signal, ContinuousOn g (Ici 0) →
      Answer P g (conv k.val g) ∧ ∀ x, Answer P g x → EqOn x (conv k.val g) (Ici 0)) ∧
    (∀ g : ℝ → ℝ → ℝ, Pulse g → ∀ x : ℝ → Signal,
      (∀ e > 0, Answer P (fun s => g e s) (x e)) →
      ∀ δ T : ℝ, 0 < δ → δ < T → TendstoUniformlyOn x k.val (𝓝[>] 0) (Icc δ T)) ∧
    (∀ p : ℂ, (∀ z : ℂ, P.IsRoot z → z.re < p.re) →
      IntegrableOn (fun t => Shared.weight p t * k.val t) (Ioi 0) ∧ lap k.val p = 1 / P.eval p) :=
  ⟨fun _ => response h,push h,fun _ hp => ⟨(priceIdentity h hp).1,price h hp⟩⟩

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Impulse
