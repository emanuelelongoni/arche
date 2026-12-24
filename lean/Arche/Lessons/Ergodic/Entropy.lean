import Mathlib

open Filter Topology MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace Arche.Lessons.Ergodic.Entropy

variable {X S R : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} [Fintype S] [Fintype R] {f : X → S} {g : X → R}

def Obs (f : X → S) := ∀ s, MeasurableSet (f ⁻¹' {s})
def p (μ : Measure X) (f : X → S) (s : S) := μ.real (f ⁻¹' {s})
def info (μ : Measure X) (f : X → S) (x : X) := -log (p μ f (f x))
def H (μ : Measure X) (f : X → S) := (∫ x, info μ f x ∂μ) / log 2
def block (T : X → X) (f : X → S) (n : ℕ) (x : X) (i : Fin n) := f (T^[i.val] x)
def rate (μ : Measure X) (T : X → X) (f : X → S) :=
  sInf ((fun n : ℕ => H μ (block T f n) / n) '' Set.Ici 1)

lemma total (hf : Obs f) : ∑ s, p μ f s = 1 := by
  simpa [p] using sum_measureReal_preimage_singleton (μ := μ) univ
    (f := f) (fun y _ => hf y)

lemma formula (hf : Obs f) (u : S → ℝ) :
    Integrable (fun x => u (f x)) μ ∧
    (∫ x, u (f x) ∂μ) = ∑ s, p μ f s * u s := by
  let v (s : S) := (f ⁻¹' {s}).indicator (fun _ => u s)
  have e : (fun x => u (f x)) = fun x => ∑ s, v s x := by
    ext x
    simp [v,Set.indicator]
  have ig (s) (_ : s ∈ univ) : Integrable (v s) μ := (integrable_const _).indicator (hf s)
  rw [e]
  refine ⟨integrable_finsetSum _ ig,?_⟩
  rw [integral_finsetSum _ ig]
  apply sum_congr rfl
  intro s _
  rw [show v s = _ from rfl,integral_indicator (hf s),setIntegral_const]
  rfl

lemma positive (_hf : Obs f) : ∀ᵐ x ∂μ, 0 < p μ f (f x) := by
  have a (s) : ∀ᵐ x ∂μ, f x = s → 0 < p μ f s := by
    by_cases h : μ (f ⁻¹' {s}) = 0
    · filter_upwards [ae_iff.mpr (show μ {x | ¬ f x ≠ s} = 0 by
        simpa [Set.preimage] using h)] with x hx
      exact fun he => (hx he).elim
    exact Eventually.of_forall fun _ _ => ENNReal.toReal_pos h (measure_ne_top μ _)
  filter_upwards [ae_all_iff.mpr a] with x hx
  exact hx _ rfl

omit [Fintype S] [Fintype R] in
lemma pair (hf : Obs f) (hg : Obs g) : Obs (fun x => (f x,g x)) := by
  rintro ⟨s,t⟩
  simpa [Set.preimage,Set.ofPred_and] using (hf s).inter (hg t)

lemma ig (hf : Obs f) : Integrable (info μ f) μ :=
  (formula hf (fun s => -log (p μ f s))).1

lemma gibbs (hf : Obs f) (q : S → ℝ) (nn : ∀ s, 0 ≤ q s) (sum : ∑ s, q s ≤ 1)
    (pos : ∀ᵐ x ∂μ, 0 < q (f x)) :
    (∫ x, info μ f x ∂μ) ≤ ∫ x, -log (q (f x)) ∂μ := by
  have support (s) (h : 0 < p μ f s) : 0 < q s := by
    obtain ⟨x,hx,hq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ENNReal.toReal_pos_iff.mp h).1.ne' (ae_restrict_of_ae pos)
    rwa [show f x = s from hx] at hq
  unfold info
  rw [(formula hf (fun s => -log (p μ f s))).2,(formula hf (fun s => -log (q s))).2]
  have le (s : S) : p μ f s * -log (p μ f s) ≤ p μ f s * -log (q s) + (q s - p μ f s) := by
    rcases (show 0 ≤ p μ f s from measureReal_nonneg).eq_or_lt with h|h
    · simpa [← h] using nn s
    have e := log_le_sub_one_of_pos (div_pos (support s h) h)
    rw [log_div (support s h).ne' h.ne'] at e
    have b := mul_le_mul_of_nonneg_left e h.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at b
    linarith
  have b := sum_le_sum (s := univ) fun i _ => le i
  rw [sum_add_distrib,sum_sub_distrib,total hf] at b
  linarith

lemma joint (hf : Obs f) (hg : Obs g) :
    H μ (fun x => (f x,g x)) ≤ H μ f + H μ g := by
  let q (z : S × R) := p μ f z.1 * p μ g z.2
  have e : ∑ z, q z = 1 := by
    simp only [Fintype.sum_prod_type,q,← mul_sum,total hg,mul_one,total hf]
  have b := gibbs (μ := μ) (pair hf hg) q (fun _ => mul_nonneg measureReal_nonneg
    measureReal_nonneg) e.le (by
      filter_upwards [positive (μ := μ) hf,positive (μ := μ) hg] with x a b
      exact mul_pos a b)
  unfold H
  rw [← add_div,← integral_add (ig hf) (ig hg)]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  apply b.trans_eq
  apply integral_congr_ae
  filter_upwards [positive (μ := μ) hf,positive (μ := μ) hg] with x a b
  simp [info,q,log_mul a.ne' b.ne',add_comm]

omit [Fintype S] [Fintype R] in
lemma same (μ : Measure X) (h : ∀ x y, f x = f y ↔ g x = g y) : H μ f = H μ g := by
  unfold H info p
  congr 2
  ext x
  rw [show f ⁻¹' {f x} = g ⁻¹' {g x} from Set.ext fun y => h y x]

lemma moved (ht : MeasurePreserving T μ μ) (hf : Obs f) : H μ (f ∘ T) = H μ f := by
  have m : Obs (f ∘ T) := fun s => (hf s).preimage ht.measurable
  unfold H info
  rw [(formula m (fun s => -log (p μ (f ∘ T) s))).2,(formula hf (fun s => -log (p μ f s))).2]
  have e (s) : p μ (f ∘ T) s = p μ f s := ht.measureReal_preimage (hf s).nullMeasurableSet
  simp_rw [e]

omit [IsProbabilityMeasure μ] [Fintype S] in
lemma blocks (ht : MeasurePreserving T μ μ) (hf : Obs f) (n) : Obs (block T f n) := by
  intro w
  rw [show block T f n ⁻¹' {w} = ⋂ i : Fin n, (T^[i.val]) ⁻¹' (f ⁻¹' {w i}) by
    ext x; simp [Set.preimage,funext_iff,block]]
  exact MeasurableSet.iInter fun i => (hf _).preimage (ht.iterate i.val).measurable

lemma subadd (ht : MeasurePreserving T μ μ) (hf : Obs f) :
    Subadditive (fun n => H μ (block T f n)) := by
  intro m n
  let v := block T f n ∘ T^[m]
  have hv : Obs v := fun s => (blocks ht hf n s).preimage (ht.iterate m).measurable
  have e : H μ (block T f (m+n)) = H μ (fun x => (block T f m x,v x)) := by
    apply same
    intro x y
    rw [Prod.mk.injEq]
    constructor
    · intro h
      constructor
      · exact funext fun i => congrFun h ⟨i.val,by omega⟩
      ext i
      simpa [v,block,← Function.iterate_add_apply] using congrFun h ⟨i.val+m,by omega⟩
    rintro ⟨h,k⟩
    ext i
    by_cases hi : i.val < m
    · exact congrFun h ⟨i.val,hi⟩
    simpa [v,block,← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_not_gt hi)]
      using congrFun k ⟨i.val-m,by omega⟩
  exact e.le.trans ((joint (μ := μ) (blocks ht hf m) hv).trans_eq
    (congrArg (_ + ·) (moved (ht.iterate m) (blocks ht hf n))))

/-- ana.ergodic.entropy.proof (a). Shift invariance and joint entropy
give subadditivity, then Fekete identifies the limit with the infimum. -/
theorem entropyLimit (ht : MeasurePreserving T μ μ) (hf : Obs f) :
    Tendsto (fun n : ℕ => H μ (block T f n) / n) atTop (𝓝 (rate μ T f)) := by
  have b : BddBelow (Set.range fun n : ℕ => H μ (block T f n) / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply div_nonneg _ (log_pos (by norm_num : (1:ℝ) < 2)).le
    exact integral_nonneg fun x => neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)
  simpa [rate,Subadditive.lim] using (subadd ht hf).tendsto_lim b

def cond (μ : Measure X) (f : X → S) (g : X → R) (t : R) (s : S) :=
  p μ (fun x => (f x,g x)) (s,t) / p μ g t

omit [Fintype R] in
lemma condSum (hf : Obs f) (_hg : Obs g) (t : R) :
    ∑ s, cond μ f g t s ≤ 1 := by
  have e : ∑ s, p μ (fun x => (f x,g x)) (s,t) = p μ g t := by
    have h := sum_measureReal_preimage_singleton (μ := μ.restrict (g ⁻¹' {t}))
      univ (f := f) (fun s _ => hf s)
    simp only [measureReal_def, Measure.restrict_apply (hf _)] at h
    simpa [p,measureReal_def, Set.preimage,
      Set.ofPred_and] using h
  simp only [cond,← sum_div,e]
  exact div_self_le_one _

lemma refineH (hf : Obs f) (hg : Obs g)
    (h : ∀ x y, f x = f y → g x = g y) : H μ g ≤ H μ f := by
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  apply integral_mono_ae (ig hg) (ig hf)
  filter_upwards [positive (μ := μ) hf] with x hx
  exact neg_le_neg (log_le_log hx (measureReal_mono (fun _ hy => h _ _ hy)))

set_option maxHeartbeats 700000 in
/-- ana.ergodic.entropy.proof, step 2. Bound the joint block by using
the conditional law separately in each coordinate of the second block. -/
theorem compare (ht : MeasurePreserving T μ μ) (hf : Obs f) (hg : Obs g) :
    rate μ T f ≤ rate μ T g + (H μ (fun x => (f x,g x)) - H μ g) := by
  let j := fun x => (f x,g x)
  have hj : Obs j := pair hf hg
  have le (n : ℕ) : H μ (block T f n) ≤ H μ (block T g n) + n * (H μ j - H μ g) := by
    let a := block T f n
    let b := block T g n
    let k (x) := (a x,b x)
    have ha := blocks ht hf n
    have hb := blocks ht hg n
    let q (z : (Fin n → S) × (Fin n → R)) :=
      p μ b z.2 * ∏ i, cond μ f g (z.2 i) (z.1 i)
    have nn (t s) : 0 ≤ cond μ f g t s := div_nonneg measureReal_nonneg measureReal_nonneg
    have tot : ∑ z, q z ≤ 1 := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply le_trans _ (total (μ := μ) hb).le
      apply sum_le_sum
      intro y _
      change ∑ x : Fin n → S, p μ b y * ∏ i, cond μ f g (y i) (x i) ≤ p μ b y
      rw [← mul_sum, ← Fintype.prod_sum (fun i => cond μ f g (y i))]
      exact mul_le_of_le_one_right measureReal_nonneg (prod_le_one₀
        (fun i _ => sum_nonneg fun s _ => nn _ _) (fun i _ => condSum hf hg _))
    have good : ∀ᵐ x ∂μ, 0 < p μ b (b x) ∧ ∀ i : Fin n,
        0 < p μ j (j (T^[i.val] x)) ∧ 0 < p μ g (g (T^[i.val] x)) :=
      (positive hb).and (ae_all_iff.mpr fun i => (ht.iterate i.val).quasiMeasurePreserving.ae
        ((positive hj).and (positive hg)))
    have pos : ∀ᵐ x ∂μ, 0 < q (k x) := good.mono (fun x h =>
      mul_pos h.1 (prod_pos fun i _ => div_pos (h.2 i).1 (h.2 i).2))
    have bound := gibbs (μ := μ) (pair ha hb) q (fun _ => mul_nonneg measureReal_nonneg
      (prod_nonneg fun i _ => nn _ _)) tot pos
    let D (i : Fin n) := info μ (j ∘ T^[i.val]) - info μ (g ∘ T^[i.val])
    have oj (i : Fin n) : Obs (j ∘ T^[i.val]) :=
      fun s => (hj s).preimage (ht.iterate i.val).measurable
    have og (i : Fin n) : Obs (g ∘ T^[i.val]) :=
      fun s => (hg s).preimage (ht.iterate i.val).measurable
    have id (i : Fin n) : Integrable (D i) μ := by
      exact Integrable.sub (ig (μ := μ) (oj i)) (ig (μ := μ) (og i))
    have eq : (fun x => -log (q (k x))) =ᵐ[μ] fun x => info μ b x + ∑ i, D i x := by
      filter_upwards [good] with x hx
      have cp (i : Fin n) : 0 < cond μ f g (b x i) (a x i) :=
        div_pos (hx.2 i).1 (hx.2 i).2
      dsimp only [q,k]
      rw [log_mul hx.1.ne' (prod_pos (fun i _ => cp i)).ne',
        log_prod (fun i _ => (cp i).ne'),neg_add,← sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      change -log (p μ j (j (T^[i.val] x)) / p μ g (g (T^[i.val] x))) = _
      rw [log_div (hx.2 i).1.ne' (hx.2 i).2.ne']
      simp only [D,Pi.sub_apply,info,p]
      simp only [Function.comp_apply, Set.preimage_comp,
        (ht.iterate i.val).measureReal_preimage (hj _).nullMeasurableSet,
        (ht.iterate i.val).measureReal_preimage (hg _).nullMeasurableSet]
      ring
    change _ ≤ ∫ x, -log (q (k x)) ∂μ at bound
    rw [integral_congr_ae eq,integral_add (ig hb) (integrable_finsetSum _ (fun i _ => id i)),
      integral_finsetSum _ (fun i _ => id i)] at bound
    apply (refineH (μ := μ) (pair ha hb) ha (fun _ _ h => congrArg Prod.fst h)).trans
    apply (div_le_div_of_nonneg_right bound (log_pos (by norm_num : (1:ℝ) < 2)).le).trans_eq
    rw [add_div, sum_div]
    have di (i : Fin n) : (∫ x, D i x ∂μ) / log 2 = H μ j - H μ g := by
      simp only [D,Pi.sub_apply]
      rw [integral_sub (ig (oj i)) (ig (og i)),sub_div]
      exact congrArg₂ (· - ·) (moved (ht.iterate i.val) hj) (moved (ht.iterate i.val) hg)
    simp only [di,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  apply le_of_tendsto_of_tendsto (entropyLimit ht hf) ((entropyLimit ht hg).add_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have e := div_le_div_of_nonneg_right (le n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rwa [add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at e


/-- ana.ergodic.entropy.proof, step 2. A moving block of length m+1
over n times records exactly the first n+m observations when n is positive. -/
theorem window (ht : MeasurePreserving T μ μ) (hf : Obs f) (m : ℕ) :
    rate μ T (block T f (m+1)) = rate μ T f := by
  have e (n : ℕ) (hn : 0 < n) :
      H μ (block T (block T f (m+1)) n) = H μ (block T f (n+m)) := by
    apply same
    intro x y
    constructor
    · intro h
      funext i
      let k := min i.val (n-1)
      have a : k < n := by unfold k; omega
      have b : i.val-k < m+1 := by unfold k; omega
      have c : i.val-k+k = i.val := by unfold k; omega
      simpa only [block,← Function.iterate_add_apply,c] using
        congrFun (congrFun h ⟨k,a⟩) ⟨i.val-k,b⟩
    intro h
    funext i j
    simpa only [block,← Function.iterate_add_apply] using congrFun h ⟨j.val+i.val,by omega⟩
  have h := (entropyLimit ht hf).comp (tendsto_add_atTop_nat m)
  have t := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ))
  rw [add_zero] at t
  have lim := h.mul t
  rw [mul_one] at lim
  apply tendsto_nhds_unique (entropyLimit ht (blocks ht hf (m+1)))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,e n hn,Nat.cast_add]
  field_simp


open scoped symmDiff

def sees (f : X → S) (A : Set X) := ∀ x y, f x = f y → (x ∈ A ↔ y ∈ A)
def cylinders (T : X → X) (f : X → S) := {A : Set X | ∃ n, sees (block T f n) A}
def generates (μ : Measure X) (T : X → X) (f : X → S) :=
  ∀ A : Set X, MeasurableSet A → ∃ B, MeasurableSet[MeasurableSpace.generateFrom
    (cylinders T f)] B ∧ B =ᵐ[μ] A

omit [MeasurableSpace X] [Fintype S] in
lemma longer {n m : ℕ} {A : Set X} (h : sees (block T f n) A) (hn : n ≤ m) :
    sees (block T f m) A :=
  fun x y he => h x y (funext fun i => congrFun he ⟨i.val,by omega⟩)

lemma dense (ht : MeasurePreserving T μ μ) (hf : Obs f) (gen : generates μ T f)
    {A : Set X} (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ B ∈ cylinders T f, μ.real (B ∆ A) < ε := by
  let C := cylinders T f
  have ringC : IsSetRing C := by
    refine ⟨⟨0,fun _ _ _ => Iff.rfl⟩,?_,?_⟩
    · rintro b c ⟨m,h⟩ ⟨n,k⟩
      exact ⟨m+n,fun x y e => or_congr (longer h (by omega : m ≤ m+n) x y e)
        (longer k (by omega : n ≤ m+n) x y e)⟩
    rintro b c ⟨m,h⟩ ⟨n,k⟩
    exact ⟨m+n,fun x y e => and_congr (longer h (by omega : m ≤ m+n) x y e)
      (not_congr (longer k (by omega : n ≤ m+n) x y e))⟩
  have le : MeasurableSpace.generateFrom C ≤ ‹MeasurableSpace X› := by
    apply MeasurableSpace.generateFrom_le
    rintro B ⟨n,h⟩
    let u := block T f n
    have e : B = ⋃ i : ↥(u '' B), u ⁻¹' {i.val} := by
      ext x
      constructor
      · exact fun hx => Set.mem_iUnion.mpr ⟨⟨_,x,hx,rfl⟩,rfl⟩
      intro hx
      obtain ⟨⟨i,y,hy,rfl⟩,hxy⟩ := Set.mem_iUnion.mp hx
      exact (h x y hxy).mpr hy
    rw [e]
    exact MeasurableSet.iUnion fun i => blocks ht hf n _
  obtain ⟨D,hd,eq⟩ := gen A ha
  obtain ⟨B,hb,hb'⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    X (MeasurableSpace.generateFrom C) (μ.trim le) _ C ringC ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr
      ⟨0,fun _ _ _ => Iff.rfl⟩,by simp⟩ rfl D hd _ (ENNReal.ofReal_pos.mpr he)
  rw [trim_measurableSet_eq le ((MeasurableSpace.measurableSet_generateFrom hb).symmDiff hd)] at hb'
  have e : B ∆ D =ᵐ[μ] B ∆ A := by
    filter_upwards [eq] with x hx
    simp [Set.mem_symmDiff,hx]
  rw [measure_congr e] at hb'
  exact ⟨B,hb,by simpa [measureReal_def, ENNReal.toReal_ofReal he.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hb'⟩

lemma partition (hg : Obs g) (A : Set X) :
    ∑ t, μ.real (A ∩ g ⁻¹' {t}) = μ.real A := by
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict A) univ
    (f := g) (fun s _ => hg s)
  simp only [measureReal_def,Measure.restrict_apply (hg _)] at h
  simpa [measureReal_def,Set.inter_comm A] using h

omit [Fintype S] [Fintype R] in
lemma condId (s : S) (t : R) :
    p μ g t * cond μ f g t s = μ.real (f ⁻¹' {s} ∩ g ⁻¹' {t}) ∧
    cond μ f g t s ∈ Set.Icc (0:ℝ) 1 := by
  have e : cond μ f g t s = μ.real (f ⁻¹' {s} ∩ g ⁻¹' {t}) / p μ g t := by
    simp [cond,p,Set.preimage,Set.ofPred_and]
  rw [e]
  have b : μ.real (f ⁻¹' {s} ∩ g ⁻¹' {t}) ≤ p μ g t := measureReal_mono Set.inter_subset_right
  rcases (show 0 ≤ p μ g t from measureReal_nonneg).eq_or_lt with h|h
  · have z := le_antisymm (b.trans h.ge) measureReal_nonneg
    simp [z]
  exact ⟨mul_div_cancel₀ _ h.ne',div_nonneg measureReal_nonneg h.le,
    (div_le_one h).mpr b⟩

-- Conditional mean r on a cell of mass w. Its squared L² error is
-- w r (1-r), and any other constant adds exactly w times its squared bias.
private lemma projection (w r a : ℝ) :
    w*r*(1-a)^2 + (w-w*r)*a^2 = w*r*(1-r) + w*(a-r)^2 := by ring

def err (μ : Measure X) (f : X → S) (g : X → R) (s : S) :=
  ∑ t, p μ g t * cond μ f g t s * (1-cond μ f g t s)

omit [Fintype S] in
lemma best (hf : Obs f) (hg : Obs g) (s : S) {B : Set X} (hb : sees g B) :
    err μ f g s ≤ μ.real (B ∆ (f ⁻¹' {s})) := by
  rw [← partition hg]
  apply sum_le_sum
  intro t _
  let w := p μ g t
  let r := cond μ f g t s
  have e : w*r = μ.real (f ⁻¹' {s} ∩ g ⁻¹' {t}) := (condId s t).1
  have aux (a : ℝ) : w*r*(1-r) ≤ w*r*(1-a)^2 + (w-w*r)*a^2 := by
    rw [projection]
    exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))
  by_cases h : ∃ x ∈ B, g x = t
  · obtain ⟨x,hx,he⟩ := h
    have b : w-w*r = μ.real ((g ⁻¹' {t}) \ (f ⁻¹' {s})) := by
      rw [e,Set.inter_comm]
      exact sub_eq_iff_eq_add.mpr (measureReal_sdiff_add_inter (hf s)).symm
    apply (aux 1).trans
    simp only [sub_self,zero_pow,one_pow,mul_zero,zero_add,mul_one,b,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true]
    refine measureReal_mono ?_
    rintro y ⟨hy,hn⟩
    exact ⟨Or.inl ⟨(hb x y (he.trans (show g y = t from hy).symm)).mp hx,hn⟩,hy⟩
  apply (aux 0).trans
  norm_num [e]
  refine measureReal_mono ?_
  rintro y ⟨hy,hg'⟩
  exact ⟨Or.inr ⟨hy,fun m => h ⟨y,m,hg'⟩⟩,hg'⟩

lemma phiBound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, negMulLog x ≤ ε + C*(x*(1-x)) := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous_negMulLog.continuousOn
      (s := Set.Icc (0:ℝ) 1)) ε he
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_negMulLog.continuousOn
  let C := (|M|+1)/(δ*δ)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,fun x hx => ?_⟩
  have nn := mul_nonneg cp.le (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  by_cases a : x < δ
  · have e := h x hx 0 (Set.left_mem_Icc.mpr zero_le_one) (by rwa [dist_zero_right,
      Real.norm_of_nonneg hx.1])
    rw [negMulLog_zero,dist_zero_right,Real.norm_of_nonneg (negMulLog_nonneg hx.1 hx.2)] at e
    linarith
  by_cases b : 1-x < δ
  · have e := h 1 (Set.right_mem_Icc.mpr zero_le_one) x hx (by rwa [Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hx.2)])
    rw [negMulLog_one,dist_zero_left,Real.norm_of_nonneg (negMulLog_nonneg hx.1 hx.2)] at e
    linarith
  have m := mul_le_mul_of_nonneg_left (mul_le_mul (le_of_not_gt a) (le_of_not_gt b) hd.le hx.1) cp.le
  have e : C * (δ*δ) = |M|+1 := div_mul_cancel₀ _ (by positivity)
  linarith [hm x hx, le_abs_self M, show negMulLog x ≤ ‖negMulLog x‖ by
    rw [Real.norm_eq_abs]; exact le_abs_self _]

lemma form {Y : Type*} [Fintype Y] (u : X → Y) (hu : Obs u) :
      H μ u = (∑ y, negMulLog (p μ u y)) / log 2 := by
    unfold H info
    rw [(formula hu (fun y => -log (p μ u y))).2]
    simp [negMulLog_def]
lemma chain (hf : Obs f) (hg : Obs g) :
    H μ (fun x => (f x,g x)) - H μ g =
    (∑ s, ∑ t, p μ g t * negMulLog (cond μ f g t s)) / log 2 := by
  rw [form _ (pair hf hg),form _ hg,← sub_div,Fintype.sum_prod_type,sum_comm,
    sum_comm (f := fun s t => p μ g t * negMulLog (cond μ f g t s)),← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro t _
  have e (s) : p μ (fun x => (f x,g x)) (s,t) = p μ g t * cond μ f g t s := by
    rw [(condId s t).1]
    simp [p,Set.preimage,Set.ofPred_and]
  have z : ∑ s, p μ g t * cond μ f g t s = p μ g t := by
    simp_rw [fun s => (condId (μ := μ) (f := f) (g := g) s t).1,Set.inter_comm _ (g ⁻¹' {t})]
    exact partition hf _
  rw [← mul_sum] at z
  simp_rw [e,negMulLog_mul,sum_add_distrib,← sum_mul]
  by_cases a : p μ g t = 0
  · simp [a]
  have b := mul_left_cancel₀ a (z.trans (mul_one _).symm)
  rw [b,one_mul,add_sub_cancel_left]

omit [Fintype S] in
lemma vanishes (ht : MeasurePreserving T μ μ) (hf : Obs f) (hg : Obs g)
    (gen : generates μ T g) (s : S) :
    Tendsto (fun n => ∑ t, p μ (block T g n) t *
      negMulLog (cond μ f (block T g n) t s)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hc,h⟩ := phiBound (half_pos he)
  obtain ⟨B,⟨m,hm⟩,hb⟩ := dense ht hg gen (hf s) (div_pos (half_pos he) hc)
  filter_upwards [eventually_ge_atTop m] with n hn
  let b := block T g n
  let r := fun t => cond μ f b t s
  have a (t) : r t ∈ Set.Icc (0:ℝ) 1 := (condId s t).2
  have nn : 0 ≤ ∑ t, p μ b t * negMulLog (r t) := sum_nonneg fun t _ =>
    mul_nonneg measureReal_nonneg (negMulLog_nonneg (a t).1 (a t).2)
  change dist (∑ t, p μ b t * negMulLog (r t)) 0 < ε
  rw [dist_zero_right,Real.norm_of_nonneg nn]
  have e := lt_of_le_of_lt (best (μ := μ) hf (blocks ht hg n) s (longer hm hn)) hb
  have k := (lt_div_iff₀ hc).mp e
  apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (h _ (a t)) (show 0 ≤ p μ b t from measureReal_nonneg)))
  have eq (t) : p μ b t * (ε/2 + C*(r t*(1-r t))) =
      p μ b t * (ε/2) + (p μ b t*r t*(1-r t))*C := by ring
  simp_rw [eq,sum_add_distrib,← sum_mul]
  have z : ∑ t, p μ b t = 1 := total (blocks ht hg n)
  rw [z]
  rw [one_mul]
  change ε/2 + err μ f (block T g n) s * C < ε
  linarith

/-- ana.ergodic.entropy.proof (b). A generating observation attains the
supremum, stated as domination of every finite observation. -/
theorem generator (ht : MeasurePreserving T μ μ) (hf : Obs f) (hg : Obs g)
    (gen : generates μ T g) : rate μ T f ≤ rate μ T g := by
  have t := tendsto_finsetSum univ (fun s _ => vanishes ht hf hg gen s)
  have lim := (t.div_const (log 2)).const_add (rate μ T g)
  rw [sum_const_zero,zero_div,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e := compare ht hf (blocks ht hg (m+1))
  rw [chain hf (blocks ht hg (m+1)),window ht hg] at e
  exact e

open ProbabilityTheory
open scoped ENNReal

def entropy (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (Y : Type) (_ : Fintype Y) (f : X → Y) (_ : Obs f), ENNReal.ofReal (rate μ T f)

theorem attains {Y : Type} [Fintype Y] {u : X → Y} (ht : MeasurePreserving T μ μ)
    (hu : Obs u) (gen : generates μ T u) : entropy μ T = ENNReal.ofReal (rate μ T u) := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun hf => ENNReal.ofReal_le_ofReal (generator ht hf hu gen)
  exact le_iSup_of_le Y (le_iSup_of_le ‹Fintype Y› (le_iSup_of_le u (le_iSup_of_le hu le_rfl)))

section Shift
variable {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
def shift (x : ℕ → Y) (i : ℕ) := x (i+1)
def first (x : ℕ → Y) := x 0
abbrev law := Measure.infinitePi (fun _ : ℕ => ν)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] in
lemma word (n) (x : ℕ → Y) : block shift first n x = fun i => x i.val := by
  have e (k i : ℕ) : (shift^[k] x) i = x (i+k) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change shift^[k] x (i+1) = _
      rw [ih,show i+1+k = i+(k+1) by omega]
  funext i
  exact (e _ 0).trans (by simp)

omit [MeasurableSingletonClass Y] [Fintype Y] in
lemma indep : iIndepFun (fun i (x : ℕ → Y) => x i) (law ν) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)

omit [MeasurableSingletonClass Y] [Fintype Y] in
lemma stationary : MeasurePreserving shift (law ν) (law ν) := by
  refine ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),?_⟩
  have h := (indep ν).precomp Nat.succ_injective
  change Measure.map (fun x : ℕ → Y => fun i : ℕ => x i.succ) (law ν) = law ν
  simpa only [law,Measure.infinitePi_map_eval] using
    h.map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)

omit [Fintype Y] in
lemma firstObs : Obs (@first Y) := fun s => measurable_pi_apply 0 (measurableSet_singleton s)

omit [MeasurableSingletonClass Y] [Fintype Y] [IsProbabilityMeasure ν] in
lemma firstGen : generates (law ν) shift first := by
  intro A ha
  have m : Measurable[MeasurableSpace.generateFrom (cylinders shift (@first Y))]
      (id : (ℕ → Y) → (ℕ → Y)) := by
    let : MeasurableSpace (ℕ → Y) := MeasurableSpace.generateFrom (cylinders shift (@first Y))
    apply measurable_pi_iff.mpr
    intro i B _
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨i+1,fun x y e => ?_⟩
    rw [word,word] at e
    change x i ∈ B ↔ y i ∈ B
    rw [show x i = y i from congrFun e ⟨i,by omega⟩]
  exact ⟨A,m ha,by rfl⟩

omit [Fintype Y] in
lemma wordProb (n : ℕ) (w : Fin n → Y) :
    p (law ν) (block shift first n) w = ∏ i, ν.real {w i} := by
  have ind := (indep ν).precomp (Fin.val_injective (n := n))
  have e := ind.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)
  simp only [law,Measure.infinitePi_map_eval] at e
  have mp : MeasurePreserving (block shift first n) (law ν) (Measure.pi (fun _ : Fin n => ν)) :=
    ⟨by simp_rw [funext (word (Y := Y) n)]; fun_prop, by rw [funext (word n)]; exact e⟩
  unfold p
  rw [mp.measureReal_preimage (measurableSet_singleton w).nullMeasurableSet,measureReal_def,
    Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

lemma wordEntropy (n : ℕ) : H (law ν) (block shift first n) = n * H ν id := by
  let eval (i : Fin n) (x : ℕ → Y) := x i.val
  have mp (i) : MeasurePreserving (eval i) (law ν) ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) _
  have o (i) : Obs (eval i) := fun s => (mp i).measurable (measurableSet_singleton s)
  have he (i) (s) : p (law ν) (eval i) s = ν.real {s} :=
    (mp i).measureReal_preimage (measurableSet_singleton _).nullMeasurableSet
  have eq : info (law ν) (block shift first n) =ᵐ[law ν]
      fun x => ∑ i, info (law ν) (eval i) x := by
    filter_upwards [ae_all_iff.mpr (fun i => positive (μ := law ν) (o i))] with x hx
    unfold info
    rw [wordProb,word,log_prod, sum_neg_distrib]
    · simp only [he,eval]
    intro i _
    exact (he i _ ▸ hx i : 0 < ν.real {eval i x}).ne'
  have e (i) : H (law ν) (eval i) = H ν id := by
    rw [form _ (o i),form (μ := ν) (id : Y → Y) (fun s => measurableSet_singleton s)]
    simp_rw [he]
    rfl
  unfold H
  rw [integral_congr_ae eq,integral_finsetSum _ (fun i _ => ig (o i)),sum_div]
  change ∑ i, H (law ν) (eval i) = n * H ν id
  simp [e]

/-- ana.ergodic.entropy.proof (c). The independent coordinates give
linear block entropy, and their cylinders generate the product sigma algebra. -/
theorem bernoulli : entropy (law ν) shift = ENNReal.ofReal (H ν id) := by
  rw [attains (stationary ν) firstObs (firstGen ν)]
  congr 1
  apply tendsto_nhds_unique (entropyLimit (stationary ν) firstObs)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [wordEntropy,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
end Shift

section Correspondence
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {V : Y → Y}

lemma factor (ht : MeasurePreserving T μ μ) (hv : MeasurePreserving V ν ν)
    {φ : X → Y} (mp : MeasurePreserving φ μ ν) (eq : φ ∘ T =ᵐ[μ] V ∘ φ) :
    entropy ν V ≤ entropy μ T := by
  have it (n : ℕ) : φ ∘ T^[n] =ᵐ[μ] V^[n] ∘ φ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      filter_upwards [ih,(ht.iterate n).quasiMeasurePreserving.ae eq] with x hx he
      simp only [Function.comp_apply,Function.iterate_succ_apply'] at *
      rw [he,hx]
  refine iSup_le fun Z => iSup_le fun inst => iSup_le fun u => iSup_le fun hu => ?_
  have h : Obs (u ∘ φ) := fun s => (hu s).preimage mp.measurable
  apply le_iSup_of_le Z
  apply le_iSup_of_le inst
  apply le_iSup_of_le (u ∘ φ)
  apply le_iSup_of_le h
  have e (n : ℕ) : H μ (block T (u ∘ φ) n) = H ν (block V u n) := by
    rw [form _ (blocks ht h n),form _ (blocks hv hu n)]
    have a (s) : p μ (block T (u ∘ φ) n) s = p ν (block V u n) s := by
      unfold p
      rw [← mp.measureReal_preimage (blocks hv hu n s).nullMeasurableSet]
      apply measureReal_congr
      filter_upwards [ae_all_iff.mpr it] with x hx
      have b : block T (u ∘ φ) n x = block V u n (φ x) :=
        funext fun i => congrArg u (hx i.val)
      simp [b]
    simp_rw [a]
  unfold rate
  simp_rw [e]
  exact le_rfl

/-- ana.ergodic.entropy.proof (d). The two maps of a conjugacy
transport observations in opposite directions, even with a.e. commutation. -/
theorem conjugacy (ht : MeasurePreserving T μ μ) (hv : MeasurePreserving V ν ν)
    {φ : X → Y} {ψ : Y → X} (mp : MeasurePreserving φ μ ν) (mq : Measurable ψ)
    (left : ψ ∘ φ =ᵐ[μ] id) (right : φ ∘ ψ =ᵐ[ν] id)
    (eq : φ ∘ T =ᵐ[μ] V ∘ φ) :
    entropy μ T = entropy ν V := by
  have mq : MeasurePreserving ψ ν μ := by
    refine ⟨mq,?_⟩
    rw [← mp.map_eq,Measure.map_map mq mp.measurable, Measure.map_congr left, Measure.map_id]
  have rev : ψ ∘ V =ᵐ[ν] T ∘ ψ := by
    filter_upwards [mq.quasiMeasurePreserving.ae_eq_comp eq,right,
      (ht.comp mq).quasiMeasurePreserving.ae_eq_comp left] with y he hr hl
    simp only [Function.comp_apply,id_eq] at *
    rw [hr] at he
    rw [← he,hl]
  exact le_antisymm (factor hv ht mq rev) (factor ht hv mp eq)
end Correspondence

lemma uniform (n : ℕ) [NeZero n] :
    entropy (law (uniformOn (Set.univ : Set (Fin n)))) shift =
      ENNReal.ofReal (log n / log 2) := by
  rw [bernoulli]
  have e (x : Fin n) : info (uniformOn Set.univ) id x = log n := by
    simp [info,p,measureReal_def,uniformOn_univ]
  simp [H,e]

/-- ana.ergodic.entropy.proof (d). Entropy separates the two shifts. -/
theorem different :
    entropy (law (uniformOn (Set.univ : Set (Fin 2)))) shift ≠
    entropy (law (uniformOn (Set.univ : Set (Fin 3)))) shift := by
  rw [uniform,uniform]
  norm_num only [Nat.cast_ofNat]
  have two := log_pos (show (1:ℝ) < 2 by norm_num)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (div_lt_div_of_pos_right (log_lt_log (by norm_num) (by norm_num)) two) |>.ne

/-- ana.ergodic.entropy.proof (a)–(d). Entropy is an extended nonnegative
real supremum. Finite alphabets are taken in Type, with measurable fibers. -/
theorem entropyTheorem {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] :
    (∀ (U : X → X), MeasurePreserving U μ μ → ∀ {Z : Type} [Fintype Z] (u : X → Z),
      Obs u → Tendsto (fun n : ℕ => H μ (block U u n) / n) atTop (𝓝 (rate μ U u)) ∧
        (generates μ U u → entropy μ U = ENNReal.ofReal (rate μ U u))) ∧
    (∀ {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z]
      (ρ : Measure Z) [IsProbabilityMeasure ρ],
        entropy (law ρ) shift = ENNReal.ofReal (H ρ id)) ∧
    (∀ {U : X → X} {V : Y → Y} {φ : X → Y} {ψ : Y → X},
      MeasurePreserving U μ μ → MeasurePreserving V ν ν →
      MeasurePreserving φ μ ν → Measurable ψ →
      ψ ∘ φ =ᵐ[μ] id → φ ∘ ψ =ᵐ[ν] id → φ ∘ U =ᵐ[μ] V ∘ φ →
      entropy μ U = entropy ν V) ∧
    entropy (law (uniformOn (Set.univ : Set (Fin 2)))) shift ≠
      entropy (law (uniformOn (Set.univ : Set (Fin 3)))) shift := by
  refine ⟨?_,?_,?_,different⟩
  · intro U h Z inst u hu
    exact ⟨entropyLimit h hu,attains h hu⟩
  · intro Z m s i ρ pr
    exact bernoulli ρ
  · intro U V φ ψ h k mp mq l r e
    exact conjugacy h k mp mq l r e

end Arche.Lessons.Ergodic.Entropy
