import Mathlib
noncomputable section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ContDiff
namespace Arche.Lessons.Forms.NoRetraction

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

lemma crossings (x v : E n) (hv : ‖v‖ = 1) (r : ℝ) :
    {t : ℝ | ‖x + t • v‖ = r}.Countable := by
  let a := ⟪x,v⟫
  let b := √(r^2 - ‖x‖^2 + a^2)
  apply ((Set.countable_singleton (-a-b)).insert (-a+b)).mono
  intro t ht
  change ‖x + t • v‖ = r at ht
  have H := norm_add_sq_real x (t • v)
  rw [ht,inner_smul_right,norm_smul,hv,Real.norm_eq_abs,mul_one,sq_abs] at H
  have h : (t+a)^2 = r^2 - ‖x‖^2 + a^2 := by unfold a; linarith
  have e : b = |t+a| := by unfold b; rw [← h,Real.sqrt_sq_eq_abs]
  simp only [mem_insert_iff,mem_singleton_iff]
  rcases le_total 0 (t+a) with hp|hp
  · left; rw [e,abs_of_nonneg hp]; ring
  · right; rw [e,abs_of_nonpos hp]; ring

-- Fubini with translated unit segments. After extension by zero,
-- the two endpoint integrals cancel by translation invariance.
lemma slice (v : E n) (hv : ‖v‖ = 1) (r R : ℝ) (G f : E n → ℝ)
    (hc : Continuous G) (hg : Integrable G) (hm : Measurable f) (hi : Integrable f)
    (hd : ∀ x : E n, ‖x‖ ≠ r → ‖x‖ ≠ R →
      HasDerivAt (fun t : ℝ => G (x + t • v)) (f x) 0) : (∫ x, f x) = 0 := by
  let J := Ioc (0:ℝ) 1
  let g := fun (t : ℝ) (x : E n) => f (x + t • v)
  have I : Integrable (Function.uncurry g) ((volume.restrict J).prod volume) := by
    refine (integrable_prod_iff ((hm.comp (show Measurable (fun z : ℝ × E n => z.2 + z.1 • v) by fun_prop)).aestronglyMeasurable)).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun t =>
        (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable hi
    · change Integrable (fun t : ℝ => ∫ x, ‖f (x + t • v)‖) (volume.restrict J)
      simp_rw [integral_add_right_eq_self (fun x => ‖f x‖)]
      exact integrable_const _
  have K : (∫ x, ∫ t in J, g t x) = ∫ x, G (x+v) - G x := by
    apply integral_congr_ae
    filter_upwards [I.prod_left_ae] with x hx
    rw [show J = Ioc (0:ℝ) 1 from rfl, ← intervalIntegral.integral_of_le zero_le_one]
    have D (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1 \ ({s : ℝ | ‖x+s • v‖ = r} ∪
        {s : ℝ | ‖x+s • v‖ = R})) : HasDerivAt (fun s : ℝ => G (x+s • v)) (g t x) t := by
      have h := hd (x+t • v) (fun h => ht.2 (.inl h)) (fun h => ht.2 (.inr h))
      have d := (hasDerivAt_id' t).sub_const t
      have A := (show HasDerivAt (fun s : ℝ => G (x+t • v+s • v)) (g t x) (t-t)
        by rw [sub_self]; exact h).comp (h := fun s : ℝ => s-t) t d
      simpa [Function.comp_def,sub_smul,add_assoc,add_sub_cancel] using! A
    have H := integral_eq_of_hasDerivAt_off_countable_of_le _ _ zero_le_one
      ((crossings x v hv r).union (crossings x v hv R)) (by fun_prop) D
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx)
    simpa using H
  have it : Integrable (fun x => G (x + v)) := (measurePreserving_add_right volume v).integrable_comp_of_integrable hg
  rw [integral_sub it hg,
    integral_add_right_eq_self,sub_self] at K
  rw [← integral_integral_swap I] at K
  unfold g at K
  simp [integral_add_right_eq_self,J] at K
  exact K



abbrev B (n : ℕ) := ball (0:E n) 1
abbrev C (n : ℕ) := closedBall (0:E n) 1
abbrev b (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

lemma vanish (i : Fin n) (g : E n → ℝ) (hg : ∀ x ∈ C n, ContDiffAt ℝ 1 g x)
    (hz : ∀ x : E n, ‖x‖ = 1 → g x = 0) :
    (∫ x in B n, fderiv ℝ g x (b n i)) = 0 := by
  let d := fun x => fderiv ℝ g x (b n i)
  have hc : ContinuousOn g (C n) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn d (C n) := fun x hx =>
    (((hg x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have H : Continuous ((B n).indicator g) := by
    apply continuous_indicator
    · rw [B,frontier_ball _ one_ne_zero]
      exact fun x hx => hz x (mem_sphere_zero_iff_norm.mp hx)
    · exact hc.mono closure_ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball]
  apply slice (b n i) ((b n).norm_eq_one i) 1 1 _ _ H
  · exact (integrable_indicator_iff measurableSet_ball).mpr
      ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  · classical
    exact (hd.mono ball_subset_closedBall).measurable_piecewise continuousOn_const measurableSet_ball
  · exact (integrable_indicator_iff measurableSet_ball).mpr
      ((hd.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  intro x hx _
  have A : HasDerivAt (fun t : ℝ => x+t • b n i) (b n i) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (b n i)).const_add x)
  have T := A.continuousAt.norm
  rcases hx.lt_or_gt with h|h
  · have m := mem_ball_zero_iff.mpr h
    rw [indicator_of_mem m]
    have D : HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ) • b n i) := by
      simpa using (hg x (ball_subset_closedBall m)).differentiableAt (by simp) |>.hasFDerivAt
    apply (D.comp_hasDerivAt 0 A).congr_of_eventuallyEq
    filter_upwards [T.eventually (gt_mem_nhds (show ‖x+(0:ℝ) • b n i‖ < 1 by simpa))] with t ht
    exact indicator_of_mem (mem_ball_zero_iff.mpr ht) g
  · rw [indicator_of_notMem (show x ∉ B n from fun m => h.not_ge (mem_ball_zero_iff.mp m).le)]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [T.eventually (lt_mem_nhds (show 1 < ‖x+(0:ℝ) • b n i‖ by simpa))] with t ht
    exact indicator_of_notMem (show x+t • b n i ∉ B n from fun m =>
      (not_lt.mpr (le_of_lt ht)) (mem_ball_zero_iff.mp m)) g

def vol (n : ℕ) : E n [⋀^Fin n]→L[ℝ] ℝ :=
  (b n).toBasis.det.mkContinuous 1 (by
    intro m
    rw [Real.norm_eq_abs,one_mul]
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
    have H := (b n).toBasis.orientation.abs_volumeForm_apply_le m
    rw [Orientation.volumeForm_robust _ (b n) rfl] at H
    exact H)

variable (h : E n → E n) (t : ℝ)
def col (i : Fin n) (x : E n) := b n i + t • fderiv ℝ h x (b n i)
def jac (x : E n) := vol n (fun i => col h t i x)
def slot (i j : Fin n) := if j = i then h else col h t j
def coeff (i : Fin n) (x : E n) := vol n (fun j => slot h t i j x)

lemma productRule {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : Fin n → X → E n) (x w : X) (H : ∀ i, DifferentiableAt ℝ (g i) x) :
    fderiv ℝ (fun y => vol n (fun i => g i y)) x w =
    ∑ i, vol n (Function.update (fun j => g j x) i (fderiv ℝ (g i) x w)) := by
  simpa using fderiv_continuousAlternatingMap_apply_apply
    (differentiableAt_const (vol n)) H w

lemma smoothVol {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : Fin n → X → E n) (x : X) (H : ∀ i, ContDiffAt ℝ 1 (g i) x) :
    ContDiffAt ℝ 1 (fun y => vol n (fun i => g i y)) x :=
  (vol n).toContinuousMultilinearMap.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr H)

variable {h} {x : E n}

lemma smoothSlot (H : ContDiffAt ℝ ∞ h x) (i j : Fin n) : ContDiffAt ℝ 1 (slot h t i j) x := by
  unfold slot
  split
  · exact H.of_le (by simp)
  · have D := (H.fderiv_right (m := 1) (by simp)).clm_apply (contDiffAt_const (c := b n j))
    unfold col
    fun_prop

lemma mixed (H : ContDiffAt ℝ ∞ h x) (i j : Fin n) :
    fderiv ℝ (col h t j) x (b n i) = fderiv ℝ (col h t i) x (b n j) := by
  have D (k l : Fin n) : fderiv ℝ (col h t k) x (b n l) =
      t • fderiv ℝ (fderiv ℝ h) x (b n l) (b n k) := by
    have d := ((H.fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (b n k) x (𝕜 := ℝ))
    unfold col
    simpa using! DFunLike.congr_fun ((d.const_smul t).const_add (b n k)).fderiv (b n l)
  rw [D,D,H.isSymmSndFDerivAt (by simp) (b n i) (b n j)]

def term (h : E n → E n) (t : ℝ) (x : E n) (i j : Fin n) :=
  vol n (Function.update (fun k => slot h t i k x) j (fderiv ℝ (slot h t i j) x (b n i)))

lemma skew (H : ContDiffAt ℝ ∞ h x) (i j : Fin n) (hij : i ≠ j) :
    term h t x i j = -term h t x j i := by
  unfold term
  change (vol n).toAlternatingMap _ = -(vol n).toAlternatingMap _
  rw [← (vol n).toAlternatingMap.map_swap _ hij] -- swap the two exceptional columns
  congr 1
  funext k
  by_cases a : k = i
  · subst k; simp [slot,hij,hij.symm]
  by_cases d : k = j
  · subst k; simp [slot,hij,hij.symm]; simpa using mixed t H i j
  simp [Equiv.swap_apply_of_ne_of_ne a d,
    slot,a,d]

lemma changeOfVolume (H : ContDiffAt ℝ ∞ h x) :
    fderiv ℝ (fun s => jac h s x) t 1 = ∑ i, fderiv ℝ (coeff h t i) x (b n i) := by
  have D (i : Fin n) : HasDerivAt (fun s => col h s i x) (fderiv ℝ h x (b n i)) t := by
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const
      (fderiv ℝ h x (b n i))).const_add (b n i))
  have A (i : Fin n) : fderiv ℝ (coeff h t i) x (b n i) = ∑ j, term h t x i j :=
    productRule (slot h t i) x _ (fun j => (smoothSlot t H i j).differentiableAt (by simp))
  have W : fderiv ℝ (fun s => jac h s x) t 1 = ∑ i, term h t x i i := by
    refine (productRule (fun i s => col h s i x) t 1 (fun i => (D i).differentiableAt)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    unfold term
    rw [fderiv_apply_one_eq_deriv,(D i).deriv]
    congr 1
    funext j
    by_cases a : j = i <;> simp [slot,a,Function.update_apply]
  rw [W]
  simp_rw [A]
  have Z (i j : Fin n) : term h t x i j + term h t x j i =
      if i = j then 2 * term h t x i i else 0 := by
    split
    · subst j; ring
    · rename_i hne; rw [skew t H i j hne]; ring
  have T := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => Z i j))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum] at T
  rw [Finset.sum_comm (f := fun i j => term h t x j i)] at T
  linarith

def P (h : E n → E n) (s : ℝ) := ∫ x in B n, jac h s x

lemma smoothJac (H : ∀ x ∈ C n, ContDiffAt ℝ ∞ h x) :
    ContDiffOn ℝ 1 (jac h).uncurry (univ ×ˢ C n) := by
  intro p hp
  have K (i : Fin n) : ContDiffAt ℝ 1 (fun z : ℝ × E n => col h z.1 i z.2) p := by
    have D : ContDiffAt ℝ 1 (fun z : ℝ × E n => fderiv ℝ h z.2) p :=
      ((H _ hp.2).fderiv_right (m := 1) (by simp)).comp p contDiffAt_snd
    exact contDiffAt_const.add (contDiffAt_fst.smul (D.clm_apply (contDiffAt_const (c := b n i))))
  exact (smoothVol (fun i (z : ℝ × E n) => col h z.1 i z.2) p K).contDiffWithinAt

lemma underIntegral (g : ℝ → E n → ℝ)
    (sm : ContDiffOn ℝ 1 g.uncurry (univ ×ˢ C n)) :
    HasDerivAt (fun s => ∫ x in B n, g s x)
      (∫ x in B n, fderiv ℝ (fun s => g s x) t 1) t := by
  have A := hasFDerivAt_integral_of_contDiffOn (f := g) (show (univ : Set ℝ) ∈ 𝓝 t from univ_mem)
    (isCompact_closedBall (0:E n) 1) (show volume (B n) < ⊤ from measure_ball_lt_top).ne
    ball_subset_closedBall sm
  have hc : ContinuousOn (fun x => fderiv ℝ (fun s => g s x) t) (C n) :=
    (sm.fderiv_left isOpen_univ (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨mem_univ _,hx⟩)
  have T := A.hasDerivAt
  rw [ContinuousLinearMap.integral_apply
    ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)] at T
  exact T

lemma zeroChange (H : ∀ x ∈ C n, ContDiffAt ℝ ∞ h x)
    (hz : ∀ x : E n, ‖x‖ = 1 → h x = 0) :
    (∫ x in B n, fderiv ℝ (fun s => jac h s x) t 1) = 0 := by
  have G (i : Fin n) (x : E n) (hx : x ∈ C n) : ContDiffAt ℝ 1 (coeff h t i) x :=
    smoothVol _ _ (smoothSlot t (H x hx) i)
  have I (i : Fin n) : ContinuousOn (fun x => fderiv ℝ (coeff h t i) x (b n i)) (C n) :=
    fun x hx => (((G i x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have Z (i : Fin n) := vanish i _ (G i) (fun x hx =>
    (vol n).map_coord_zero (m := fun j => slot h t i j x) i (by simp [slot,hz x hx]))
  rw [setIntegral_congr_fun measurableSet_ball (fun x hx =>
    changeOfVolume t (H x (ball_subset_closedBall hx))), integral_finsetSum _
    (fun i _ => ((I i).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)]
  simp only [Z,Finset.sum_const_zero]


lemma stationary (H : ∀ x ∈ C n, ContDiffAt ℝ ∞ h x)
    (hz : ∀ x : E n, ‖x‖ = 1 → h x = 0) : HasDerivAt (P h) 0 t := by
  have T := underIntegral t (jac h) (smoothJac H)
  rw [zeroChange t H hz] at T
  exact T

lemma singular {r : E n → E n} (hr : DifferentiableAt ℝ r x) (hx : x ∈ B n)
    (unit : ∀ y ∈ C n, ‖r y‖ = 1) : (fderiv ℝ r x).toLinearMap.det = 0 := by
  have H : (fun y => ‖r y‖^2) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ball.eventually_mem hx] with y hy
    simp [unit y (ball_subset_closedBall hy)]
  have D := hr.hasFDerivAt.norm_sq
  have Z := (D.congr_of_eventuallyEq H.symm).unique (hasFDerivAt_const (1:ℝ) x (𝕜 := ℝ))
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot,Ne,LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective]
  intro sur
  obtain ⟨w,hw⟩ := sur (r x)
  change fderiv ℝ r x w = r x at hw
  have W := DFunLike.congr_fun Z w
  simp [hw,unit x (ball_subset_closedBall hx)] at W

/-- ana.forms.no-retraction.proof. No smooth extension can retract the unit ball onto its sphere. -/
theorem noRetraction [NeZero n] : ¬ ∃ r : E n → E n,
    (∀ x ∈ C n, ContDiffAt ℝ ∞ r x) ∧ (∀ x ∈ C n, ‖r x‖ = 1) ∧
    ∀ x : E n, ‖x‖ = 1 → r x = x := by
  rintro ⟨r,H,U,F⟩
  let h := fun x => r x - x
  have sm (x) (hx : x ∈ C n) : ContDiffAt ℝ ∞ h x := (H x hx).sub contDiffAt_id
  have Z (x) (hx : ‖x‖ = 1) : h x = 0 := sub_eq_zero.mpr (F x hx)
  have D (s) := stationary s sm Z
  have eq := is_const_of_deriv_eq_zero (fun s => (D s).differentiableAt) (fun s => (D s).deriv) 0 1
  have end1 (x) (hx : x ∈ B n) : jac h 1 x = 0 := by
    have d := (H x (ball_subset_closedBall hx)).differentiableAt (by simp)
    have A : (fun i => col h 1 i x) = (fderiv ℝ r x).toLinearMap ∘ (b n).toBasis := by
      funext i
      have W := (d.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
      simp only [Pi.sub_def,id] at W
      unfold col h
      rw [W]
      simp
    unfold jac
    rw [A]
    change (b n).toBasis.det _ = 0
    rw [Module.Basis.det_comp,singular d hx U,zero_mul]
  have end0 (x : E n) : jac h 0 x = 1 := by
    simp only [jac,col,zero_smul,add_zero]
    exact (b n).toBasis.det_self
  unfold P at eq
  rw [setIntegral_congr_fun measurableSet_ball end1] at eq
  simp [end0] at eq
  exact (ENNReal.toReal_pos (measure_ball_pos volume (0:E n) zero_lt_one).ne'
    (show volume (B n) < ⊤ from measure_ball_lt_top).ne).ne' eq

end Arche.Lessons.Forms.NoRetraction
