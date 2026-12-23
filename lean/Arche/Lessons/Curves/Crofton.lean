import Mathlib

namespace Arche.Lessons.Curves.Crofton
open Set Real MeasureTheory
noncomputable section
open scoped Classical

-- S is a fibre of the projection. Every midpoint belongs to the right child.
def cells : ℕ → ℝ → ℝ → Set ℝ → ℕ∞
  | 0, _, _, S => if S.Nonempty then 1 else 0
  | n+1, a, b, S =>
    cells n a ((a+b)/2) (S ∩ Iio ((a+b)/2)) +
    cells n ((a+b)/2) b (S ∩ Ici ((a+b)/2))

lemma split (S : Set ℝ) (m : ℝ) :
    S.encard = (S ∩ Iio m).encard + (S ∩ Ici m).encard := by
  rw [← encard_union_eq (s := S ∩ Iio m) (t := S ∩ Ici m) (disjoint_left.mpr (fun x hx hy => not_lt.mpr (show m ≤ x from hy.2) hx.2))]
  congr 1
  ext x
  simp only [mem_union,mem_inter_iff,mem_Iio,mem_Ici]
  grind

lemma below (n : ℕ) (a b : ℝ) (S : Set ℝ) : cells n a b S ≤ S.encard := by
  induction n generalizing a b S with
  | zero =>
    rw [cells]
    split_ifs with h
    · exact one_le_encard_iff_nonempty.mpr h
    · exact bot_le
  | succ n ih =>
    rw [cells,split S ((a+b)/2)]
    exact add_le_add (ih _ _ _) (ih _ _ _)

lemma refinement (a b : ℝ) (S : Set ℝ) : Monotone (fun n => cells n a b S) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a b S with
  | zero =>
    simp only [cells]
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      rw [ite_eq_left (show S.Nonempty from ⟨x,hx⟩)]
      rcases lt_or_ge x ((a+b)/2) with h|h
      · rw [ite_eq_left (show (S ∩ Iio ((a+b)/2)).Nonempty from ⟨x,hx,h⟩)]
        exact le_self_add
      · rw [ite_eq_left (show (S ∩ Ici ((a+b)/2)).Nonempty from ⟨x,hx,h⟩)]
        exact le_add_self
    · rw [ite_eq_right h]; exact bot_le
  | succ n ih =>
    rw [cells, cells.eq_2 (n := n+1)]
    exact add_le_add (ih _ _ _) (ih _ _ _)

lemma separated (n : ℕ) (a b : ℝ) (S F : Set ℝ) (hs : S ⊆ Icc a b) (hf : F ⊆ S)
    (h : ∀ x ∈ F, ∀ y ∈ F, |x-y| ≤ (b-a)*(1/2)^n → x = y) :
    F.encard ≤ cells n a b S := by
  induction n generalizing a b S F with
  | zero =>
    rw [cells]
    split_ifs with he
    · apply encard_le_one_iff_subsingleton.mpr
      intro x hx y hy
      apply h x hx y hy
      obtain ⟨h1,h2⟩ := hs (hf hx)
      obtain ⟨h3,h4⟩ := hs (hf hy)
      rw [pow_zero,mul_one,abs_le]
      constructor <;> linarith
    · rw [not_nonempty_iff_eq_empty.mp (mt (Nonempty.mono hf) he),encard_empty]
  | succ n ih =>
    rw [cells,split F ((a+b)/2)]
    apply add_le_add
    · apply ih a ((a+b)/2) (S ∩ Iio ((a+b)/2)) (F ∩ Iio ((a+b)/2)) (fun x hx => ⟨(hs hx.1).1,le_of_lt hx.2⟩) (fun _ hx => ⟨hf hx.1,hx.2⟩)
      intro x hx y hy he
      apply h x hx.1 y hy.1
      rw [pow_succ]
      linarith
    · apply ih ((a+b)/2) b (S ∩ Ici ((a+b)/2)) (F ∩ Ici ((a+b)/2)) (fun x hx => ⟨hx.2,(hs hx.1).2⟩) (fun _ hx => ⟨hf hx.1,hx.2⟩)
      intro x hx y hy he
      apply h x hx.1 y hy.1
      rw [pow_succ]
      linarith

/-- geo.curves.crofton.proof, step 1. Dyadic counts recover arbitrary fibres,
including infinite fibres. -/
theorem recover {a b : ℝ} (hab : a < b) (S : Set ℝ) (hs : S ⊆ Icc a b) :
    (⨆ n, cells n a b S) = S.encard := by
  apply le_antisymm (iSup_le (fun n => below n a b S))
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  obtain ⟨F,hf,hk'⟩ := exists_subset_encard_eq hk
  have fin : F.Finite := (encard_le_coe_iff_finite_ncard_le.mp hk'.le).1
  let D := (fun p : ℝ × ℝ => |p.1-p.2|) '' (F ×ˢ F) ∩ Ioi 0
  have fd : D.Finite := ((fin.prod fin).image _).inter_of_left _
  obtain ⟨d,hd,lo⟩ : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ D, d ≤ z := by
    rcases D.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨d,hd,hm⟩ := fd.exists_minimalFor id D h
    exact ⟨d,hd.2,fun z hz => le_of_not_gt (fun hlt => hlt.not_ge (hm hz hlt.le))⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hd (sub_pos.mpr hab))
    (by norm_num : (1:ℝ)/2 < 1)
  rw [← hk']
  refine le_iSup_of_le n (separated n a b S F hs hf ?_)
  intro x hx y hy hxy
  by_contra hne
  have he := lo |x-y| ⟨⟨(x,y),⟨hx,hy⟩,rfl⟩,abs_pos.mpr (sub_ne_zero.mpr hne)⟩
  linarith [(lt_div_iff₀ (sub_pos.mpr hab)).mp hn]

/-- geo.curves.crofton.proof, step 2. Integrate the absolute projection of a
vector of length r and direction α over the unoriented directions. -/
theorem angular (r α : ℝ) (hr : 0 ≤ r) :
    (∫ θ in (0:ℝ)..π, |r * cos (θ - α)|) = 2*r := by
  have hp : Function.Periodic (fun x => |cos x|) π := fun x => by simp [cos_add_pi]
  have hi := hp.intervalIntegral_add_eq (-α) (-(π/2))
  rw [show -α + π = π - α by ring, show -(π/2) + π = π/2 by ring] at hi
  simp only [abs_mul,abs_of_nonneg hr]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => |cos x|),zero_sub,hi,
    intervalIntegral.integral_congr (g := cos) (fun x hx => abs_of_nonneg
      (cos_nonneg_of_mem_Icc (by rwa [uIcc_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2)] at hx))),
    integral_cos,sin_neg,sin_pi_div_two]
  ring
open scoped ENNReal
open intervalIntegral

def count (g : ℝ → ℝ) (n : ℕ) (a b : ℝ) (J : Set ℝ) (p : ℝ) : ℝ≥0∞ :=
  (cells n a b {x ∈ J | g x = p}).toENNReal

variable {a b : ℝ} {g v : ℝ → ℝ}

lemma travel (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (v x) x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    g y - g x ≤ ∫ u in a..b, |v u| := by
  have aux (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      |g t - g s| ≤ ∫ u in a..b, |v u| := by
    have sub := Icc_subset_Icc hs ht
    rw [← integral_eq_sub_of_hasDerivAt_of_le hst (hc.mono sub)
      (fun z hz => hd z (Ioo_subset_Ioo hs ht hz)) ((hv.mono sub).intervalIntegrable_of_Icc hst)]
    exact (abs_integral_le_integral_abs hst).trans (integral_mono_interval hs hst ht
      (Filter.Eventually.of_forall (fun u => abs_nonneg _)) (hv.abs.intervalIntegrable_of_Icc hab))
  apply (le_abs_self _).trans
  rcases le_total x y with h|h
  · exact aux x y hx.1 h hy.2
  rw [abs_sub_comm]
  exact aux y x hy.1 h hx.2

lemma oscillation (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) (ε : ℝ)
    (ho : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ b-a → |v x-v y| < ε) :
    (∫ x in a..b, |v x|) - (b-a)*(2*ε) ≤ |∫ x in a..b, v x| := by
  have hi := hv.intervalIntegrable_of_Icc (μ := volume) hab
  have ha := hv.abs.intervalIntegrable_of_Icc (μ := volume) hab
  have h (x) (hx : x ∈ Icc a b) := abs_lt.mp (ho x hx a (left_mem_Icc.mpr hab)
    (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]))
  rw [← smul_eq_mul,← intervalIntegral.integral_const,← intervalIntegral.integral_sub ha intervalIntegrable_const]
  rcases le_total 0 (v a) with h0|h0
  · apply le_trans _ (le_abs_self _)
    apply intervalIntegral.integral_mono_on hab (ha.sub intervalIntegrable_const) hi
    intro x hx
    rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith [(h x hx).1,(h x hx).2]
  apply le_trans _ (neg_le_abs _)
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono_on hab (ha.sub intervalIntegrable_const) hi.neg
  intro x hx
  rw [Pi.neg_apply,sub_le_iff_le_add,abs_le]
  constructor <;> linarith [(h x hx).1,(h x hx).2]

lemma bounds (n : ℕ) (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (v x) x)
    (J : Set ℝ) (hj : J = Ico a b ∨ J = Icc a b) :
    Measurable (count g n a b J) ∧
    (∫⁻ p, count g n a b J p) ≤ ENNReal.ofReal (∫ x in a..b, |v x|) ∧
    ∀ ε : ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ (b-a)*(1/2)^n → |v x-v y| < ε) →
      ENNReal.ofReal ((∫ x in a..b, |v x|) - (b-a)*(2*ε)) ≤ ∫⁻ p, count g n a b J p := by
  induction n generalizing a b J with
  | zero =>
    have sub : J ⊆ Icc a b := by rcases hj with rfl|rfl; exact Ico_subset_Icc_self; exact Subset.rfl
    have ins : Ioo a b ⊆ J := by rcases hj with rfl|rfl; exact Ioo_subset_Ico_self; exact Ioo_subset_Icc_self
    have conn : IsPreconnected J := by rcases hj with rfl|rfl; exact isPreconnected_Ico; exact isPreconnected_Icc
    have meas := (conn.image g (hc.mono sub)).measurableSet
    have eq : count g 0 a b J = (g '' J).indicator 1 := by
      funext p
      have e : {x ∈ J | g x = p}.Nonempty ↔ p ∈ g '' J := Iff.rfl
      by_cases h : p ∈ g '' J <;> simp [count,cells,e,h,indicator]
    rw [eq,lintegral_indicator_one meas]
    refine ⟨measurable_const.indicator meas,?_,?_⟩
    · obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
      obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
      have h : g '' J ⊆ Icc (g x) (g y) := by
        rintro _ ⟨u,hu,rfl⟩
        exact ⟨hmin (sub hu),hmax (sub hu)⟩
      apply (measure_mono h).trans
      rw [volume_Icc]
      exact ENNReal.ofReal_le_ofReal (travel hab.le hc hv hd hx hy)
    intro ε ho
    simp only [pow_zero,mul_one] at ho
    apply (ENNReal.ofReal_le_ofReal (oscillation hab.le hv ε ho)).trans
    rw [integral_eq_sub_of_hasDerivAt_of_le hab.le hc hd (hv.intervalIntegrable_of_Icc hab.le)]
    rcases le_total (g a) (g b) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),← volume_Ioo]
      exact measure_mono ((intermediate_value_Ioo hab.le hc).trans (image_mono ins))
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),← volume_Ioo]
    exact measure_mono ((intermediate_value_Ioo' hab.le hc).trans (image_mono ins))
  | succ n ih =>
    let m := (a+b)/2
    have l : a < m := by unfold m; linarith
    have r : m < b := by unfold m; linarith
    have sl : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl r.le
    have sr : Icc m b ⊆ Icc a b := Icc_subset_Icc l.le le_rfl
    have jl : J ∩ Iio m = Ico a m := by rcases hj with rfl|rfl <;> ext <;> simp <;> grind
    have jr : J ∩ Ici m = Ico m b ∨ J ∩ Ici m = Icc m b := by
      rcases hj with rfl|rfl
      · left; ext; simp; grind
      right; ext; simp; grind
    obtain ⟨ml,ul,dl⟩ := ih l (hc.mono sl) (hv.mono sl)
      (fun x hx => hd x ⟨hx.1,hx.2.trans r⟩) _ (Or.inl jl)
    obtain ⟨mr,ur,dr⟩ := ih r (hc.mono sr) (hv.mono sr)
      (fun x hx => hd x ⟨l.trans hx.1,hx.2⟩) _ jr
    have eq : count g (n+1) a b J = fun p => count g n a m (J ∩ Iio m) p +
        count g n m b (J ∩ Ici m) p := by
      funext p
      unfold count
      rw [cells,ENat.toENNReal_add]
      congr 3 <;> ext <;> simp [m] <;> grind
    have sum := integral_add_adjacent_intervals (μ := volume) ((hv.abs.mono sl).intervalIntegrable_of_Icc l.le)
      ((hv.abs.mono sr).intervalIntegrable_of_Icc r.le)
    rw [eq,lintegral_add_left ml,← sum]
    refine ⟨ml.add mr,?_,?_⟩
    · rw [ENNReal.ofReal_add (integral_nonneg l.le (fun _ _ => abs_nonneg _))
        (integral_nonneg r.le (fun _ _ => abs_nonneg _))]
      exact add_le_add ul ur
    intro ε ho
    have hl := dl ε (fun x hx y hy he => ho x (sl hx) y (sl hy)
      (by unfold m at he; rw [pow_succ]; linarith))
    have hr := dr ε (fun x hx y hy he => ho x (sr hx) y (sr hy)
      (by unfold m at he; rw [pow_succ]; linarith))
    apply le_trans _ (add_le_add hl hr)
    apply le_trans _ ENNReal.ofReal_add_le
    exact ENNReal.ofReal_le_ofReal (by linarith)


def multiplicity (g : ℝ → ℝ) (a b p : ℝ) : ℝ≥0∞ :=
  {x ∈ Icc a b | g x = p}.encard.toENNReal

/-- geo.curves.crofton.proof, step 1. Monotone convergence and the uniform
continuity estimate for the lower sums. -/
theorem indicatrix (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (v x) x) :
    (∫⁻ p, multiplicity g a b p) = ENNReal.ofReal (∫ x in a..b, |v x|) := by
  let f := fun n => count g n a b (Icc a b)
  have he : multiplicity g a b = fun p => ⨆ n, f n p := by
    funext p
    unfold multiplicity
    rw [← recover hab {x ∈ Icc a b | g x = p} (fun x hx => hx.1), ENat.toENNReal_iSup]
    rfl
  have B (n) := bounds n hab hc hv hd (Icc a b) (Or.inr rfl)
  have hm : Monotone f := fun _ _ h _ => ENat.toENNReal_mono (refinement _ _ _ h)
  rw [he,lintegral_iSup (fun n => (B n).1) hm]
  have up : (⨆ n, ∫⁻ p, f n p) ≤ ENNReal.ofReal (∫ x in a..b, |v x|) :=
    iSup_le (fun n => (B n).2.1)
  apply le_antisymm up
  have fin := (lt_of_le_of_lt up ENNReal.ofReal_lt_top).ne
  rw [ENNReal.ofReal_le_iff_le_toReal fin]
  by_contra! h
  let gap := (∫ x in a..b, |v x|) - (⨆ n, ∫⁻ p, f n p).toReal
  let ε := gap / (4*(b-a))
  have hg : 0 < gap := sub_pos.mpr h
  have hp := sub_pos.mpr hab
  have heps : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) ε heps
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hp) (by norm_num : (1:ℝ)/2 < 1)
  have low := (B n).2.2 ε (by
    intro x hx y hy hxy
    rw [← Real.dist_eq]
    exact hu x hx y hy (by rw [Real.dist_eq]; linarith [(lt_div_iff₀ hp).mp hn]))
  have hle := (ENNReal.ofReal_le_iff_le_toReal fin).mp
    (low.trans (le_iSup (fun n => ∫⁻ p, f n p) n))
  have eq : (b-a)*(2*ε) = gap/2 := by unfold ε; field_simp; ring
  unfold gap at eq
  linarith


def proj (θ : ℝ) (z : ℂ) := z.re * cos θ + z.im * sin θ

lemma polar (θ : ℝ) (z : ℂ) : proj θ z = ‖z‖ * cos (θ - z.arg) := by
  rw [cos_sub,mul_add,mul_left_comm,mul_left_comm ‖z‖ (sin θ),
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  unfold proj
  ring

lemma posIntegral {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hp : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Icc a b, ENNReal.ofReal (f x) := by
  rw [integral_of_le hab,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc (Filter.Eventually.of_forall hp)

def hits (γ : ℝ → ℂ) (a b θ p : ℝ) := multiplicity (proj θ ∘ γ) a b p

/-- geo.curves.crofton.proof, step 2. Integrate first in the offset, then swap
the direction and curve parameter. The plane is identified with ℂ. -/
theorem crofton (hab : a < b) (γ V : ℝ → ℂ) (hc : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt γ (V x) x) :
    (∫⁻ θ in Icc 0 π, ∫⁻ p, hits γ a b θ p) =
      ENNReal.ofReal (2 * ∫ t in a..b, ‖V t‖) := by
  let W := (Icc a b).domRestrict V ∘ projIcc a b hab.le
  have cw : Continuous W := hv.domRestrict.comp continuous_projIcc
  have ew (x) (hx : x ∈ Icc a b) : W x = V x := by simp [W,projIcc_of_mem hab.le hx]
  have first (θ : ℝ) : (∫⁻ p, hits γ a b θ p) =
      ∫⁻ t in Icc a b, ENNReal.ofReal |proj θ (W t)| := by
    have cp : Continuous (proj θ) := by unfold proj; fun_prop
    have d (x) (hx : x ∈ Ioo a b) : HasDerivAt (proj θ ∘ γ) (proj θ (W x)) x := by
      rw [ew x (Ioo_subset_Icc_self hx)]
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)).mul_const (cos θ)).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)).mul_const (sin θ))
    unfold hits
    rw [indicatrix hab (cp.comp_continuousOn hc) (cp.comp cw).continuousOn d]
    exact posIntegral hab.le (cp.comp cw).abs.continuousOn (fun _ => abs_nonneg _)
  have sw : Measurable (Function.uncurry (fun θ t => ENNReal.ofReal |proj θ (W t)|)) := by
    apply Measurable.ennreal_ofReal
    unfold proj
    exact Continuous.measurable (by fun_prop)
  simp_rw [first]
  rw [lintegral_lintegral_swap sw.aemeasurable,← intervalIntegral.integral_const_mul,
    posIntegral (f := fun x => 2 * ‖V x‖) hab.le (continuousOn_const.mul hv.norm) (fun x => by positivity)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only; rw [ew t ht,← angular ‖V t‖ (V t).arg (norm_nonneg _),
    posIntegral (f := fun θ => |‖V t‖ * cos (θ - (V t).arg)|) pi_pos.le (by fun_prop) (fun _ => abs_nonneg _)]
  simp only [polar]


lemma jointCells (γ : ℝ → ℂ) (n : ℕ) (u w : ℝ) (J : Set ℝ)
    (hj : IsLocallyClosed J) (hc : ContinuousOn γ J) :
    Measurable (fun z : ℝ × ℝ => count (proj z.1 ∘ γ) n u w J z.2) := by
  induction n generalizing u w J with
  | zero =>
    let := hj.locallyCompactSpace
    let F : ℝ × J → ℝ × ℝ := fun z => (z.1,proj z.1 (γ z.2))
    have cf : Continuous F := by
      have h : Continuous (fun z : ℝ × J => γ z.2) := hc.domRestrict.comp continuous_snd
      unfold F proj
      exact continuous_fst.prodMk (((Complex.continuous_re.comp h).mul (continuous_cos.comp continuous_fst)).add ((Complex.continuous_im.comp h).mul (continuous_sin.comp continuous_fst)))
    obtain ⟨K,hK,e⟩ := isSigmaCompact_range cf
    have hm : MeasurableSet (range F) := by
      rw [← e]
      exact MeasurableSet.iUnion (fun i => (hK i).measurableSet)
    have eq : (fun z : ℝ × ℝ => count (proj z.1 ∘ γ) 0 u w J z.2) =
        (range F).indicator 1 := by
      funext z
      have h : {x ∈ J | (proj z.1 ∘ γ) x = z.2}.Nonempty ↔ z ∈ range F := by
        constructor
        · rintro ⟨x,hx,he⟩
          exact ⟨(z.1,⟨x,hx⟩),Prod.ext rfl he⟩
        rintro ⟨⟨θ,x⟩,rfl⟩
        exact ⟨x,x.property,rfl⟩
      by_cases hz : z ∈ range F <;> simp only [count,cells,h,indicator] <;> simp [hz]
    rw [eq]
    exact measurable_const.indicator hm
  | succ n ih =>
    let m := (u+w)/2
    have l := ih u m (J ∩ Iio m) (hj.inter isOpen_Iio.isLocallyClosed) (hc.mono inter_subset_left)
    have r := ih m w (J ∩ Ici m) (hj.inter isClosed_Ici.isLocallyClosed) (hc.mono inter_subset_left)
    convert l.add r using 1
    funext z
    simp only [Pi.add_apply,count,cells,ENat.toENNReal_add]
    congr 3 <;> ext <;> simp [m] <;> grind

/-- geo.curves.crofton.proof. Joint measurability of the count as a limit. -/
theorem joint (hab : a < b) (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc a b)) :
    Measurable (Function.uncurry (hits γ a b)) := by
  have eq : Function.uncurry (hits γ a b) = fun z : ℝ × ℝ =>
      ⨆ n, count (proj z.1 ∘ γ) n a b (Icc a b) z.2 := by
    funext z
    simp only [Function.uncurry,hits,multiplicity,count]
    rw [← recover hab {x ∈ Icc a b | (proj z.1 ∘ γ) x = z.2} (fun x hx => hx.1),
      ENat.toENNReal_iSup]
  rw [eq]
  exact Measurable.iSup (fun n => jointCells γ n a b _ isClosed_Icc.isLocallyClosed hc)


/-- geo.curves.crofton.proof. Include a singleton parameter interval. -/
theorem lengthFormula (hab : a ≤ b) (γ V : ℝ → ℂ) (hc : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt γ (V x) x) :
    (∫⁻ θ in Icc 0 π, ∫⁻ p, hits γ a b θ p) =
      ENNReal.ofReal (2 * ∫ t in a..b, ‖V t‖) := by
  rcases hab.eq_or_lt with rfl|h
  · have e (θ : ℝ) : (∫⁻ p, hits γ a a θ p) = 0 := by
      apply (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [volume.ae_ne (proj θ (γ a))] with p hp
      have h : {x ∈ Icc a a | (proj θ ∘ γ) x = p} = ∅ := by
        ext t; simp; grind
      unfold hits multiplicity
      rw [h]; simp
    simp [e]
  exact crofton h γ V hc hv hd

end
end Arche.Lessons.Curves.Crofton
