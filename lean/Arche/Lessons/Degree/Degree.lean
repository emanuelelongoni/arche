import Arche.Lessons.Degree.DegreeIntegral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The degree of a map on a domain: steps 3 to 5 of top.degree.degree.proof. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology Module
open scoped ContDiff RealInnerProductSpace
namespace Arche.Lessons.Degree.Degree
set_option linter.dupNamespace false
open DegreeIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

/-- Smooth maps approximate continuous ones on a compact set. -/
lemma approx {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContinuousOn f K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g : E → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < δ := by
  have := isCompact_iff_compactSpace.mp hK
  let A : Subalgebra ℝ C(K,ℝ) :=
    { carrier := {h | ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : K, h x = g x}
      mul_mem' := by
        rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
        exact ⟨fun x => u x * v x, hu.mul hv, fun x => by simp [eu,ev]⟩
      add_mem' := by
        rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
        exact ⟨fun x => u x + v x, hu.add hv, fun x => by simp [eu,ev]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => rfl⟩ }
  have sep : A.SeparatesPoints := by
    intro x y hxy
    let u : E → ℝ := fun z => ⟪x.val - y.val, z⟫
    have hu : ContDiff ℝ ∞ u := contDiff_const.inner ℝ contDiff_id
    refine ⟨fun z : K => u z,
      ⟨⟨fun z : K => u z, hu.continuous.comp continuous_subtypeVal⟩, ⟨u,hu,fun _ => rfl⟩, rfl⟩, ?_⟩
    intro e
    have : ⟪x.val - y.val, x.val - y.val⟫ = 0 := by
      rw [inner_sub_right]; exact sub_eq_zero.mpr e
    exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp this)))
  let b := stdOrthonormalBasis ℝ E
  let n := finrank ℝ E
  have pos : 0 < δ/(n+1) := by positivity
  have co (i : Fin n) : ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - ⟪b i, f x⟫‖ < δ/(n+1) := by
    obtain ⟨⟨g,u,hu,eu⟩,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      A sep (fun x : K => ⟪b i, f x⟫)
      (continuous_const.inner (continuousOn_iff_continuous_domRestrict.mp hf)) _ pos
    exact ⟨u,hu,fun x hx => by simpa [eu] using hg ⟨x,hx⟩⟩
  choose g hg near using co
  refine ⟨fun x => ∑ i, g i x • b i, ContDiff.sum fun i _ => (hg i).smul contDiff_const, ?_⟩
  intro x hx
  have e : ∑ i, g i x • b i - f x = ∑ i, (g i x - ⟪b i, f x⟫) • b i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [b.sum_repr' (f x)]
  rw [e]
  calc
    _ ≤ ∑ i, ‖(g i x - ⟪b i, f x⟫) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, δ/(n+1) := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, b.norm_eq_one, mul_one]; exact (near i x hx).le
    _ = n * (δ/(n+1)) := by simp
    _ < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

variable [MeasurableSpace E] [BorelSpace E]

/-- top.degree.degree.proof, step 3. Sard gives an arbitrarily small regular shift. -/
theorem regularShift {g : E → E} {U : Set E} (hg : ContDiffOn ℝ 1 g U) (oU : IsOpen U)
    {m : ℝ} (hm : 0 < m) :
    ∃ q : E, ‖q‖ < m ∧ ∀ x ∈ U, g x = q → (fderiv ℝ g x).det ≠ 0 := by
  let S := {x ∈ U | (fderiv ℝ g x).det = 0}
  have hn : (volume : Measure E) (g '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (f' := fderiv ℝ g)
      (fun x hx => ((hg.differentiableOn one_ne_zero).differentiableAt
        (oU.mem_nhds hx.1)).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  by_contra! h
  have sub : ball (0:E) m ⊆ g '' S := by
    intro q hq
    obtain ⟨x,hx,he,hd⟩ := h q (mem_ball_zero_iff.mp hq)
    exact ⟨x,⟨hx,hd⟩,he⟩
  exact (measure_ball_pos volume (0:E) hm).ne' (measure_mono_null sub hn)

/-- The bump function of the prose. -/
def bump : E → ℝ :=
  (⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (0:E)).normed volume

lemma bump_smooth : ContDiff ℝ ∞ (bump : E → ℝ) := ContDiffBump.contDiff_normed _

lemma bump_zero (y : E) (h : 1 ≤ ‖y‖) : bump y = 0 := by
  by_contra n
  have : y ∈ Function.support (bump : E → ℝ) := n
  rw [bump, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at this
  exact this.not_ge h

lemma bump_integral : ∫ y : E, bump y = 1 := ContDiffBump.integral_normed _

/-- The integral with the fixed bump function. -/
def J (Ω : Set E) (g : E → E) : ℝ := I bump Ω g

lemma deformJ (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {G : ℝ × E → E}
    (hG : ContDiff ℝ ∞ G) (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, 1 < ‖G (t,x)‖) :
    J Ω (fun x => G (0,x)) = J Ω (fun x => G (1,x)) :=
  deform ho hb bump_smooth bump_zero hG h

omit [MeasurableSpace E] [BorelSpace E] in
lemma frontier_compact (hb : Bornology.IsBounded Ω) : IsCompact (frontier Ω) :=
  hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- top.degree.degree.proof, step 3. The integral is an integer for large factors. -/
theorem integer (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {g : E → E}
    (hg : ContDiff ℝ ∞ g) (h : ∀ x ∈ frontier Ω, g x ≠ 0) :
    ∃ d : ℤ, ∀ᶠ l : ℝ in atTop, J Ω (fun x => l • g x) = d := by
  obtain ⟨m,hm,low⟩ : ∃ m > 0, ∀ x ∈ frontier Ω, m ≤ ‖g x‖ :=
    (frontier_compact hb).exists_forall_le' hg.continuous.norm.continuousOn
      fun x hx => norm_pos_iff.mpr (h x hx)
  obtain ⟨q,hq,reg⟩ := regularShift (hg.of_le (by norm_cast)).contDiffOn isOpen_univ (half_pos hm)
  have big (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ frontier Ω) : m/2 < ‖g x - t • q‖ := by
    have a : ‖t • q‖ ≤ ‖q‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith [norm_sub_norm_le (g x) (t • q), low x hx]
  obtain ⟨d,ct⟩ : ∃ d : ℤ, ∀ᶠ l : ℝ in atTop, J Ω (fun x => l • (g x - q)) = d := by
    refine ⟨_, count ho hb bump_zero bump_integral bump_smooth.continuous
      (g := fun x => g x - q) (hg.sub contDiff_const) ?_ ?_⟩
    · intro x hx e
      have := big 1 (by simp) x hx
      rw [one_smul, e, norm_zero] at this
      linarith
    · intro x _ e
      rw [fderiv_sub_const]
      exact reg x (mem_univ x) (sub_eq_zero.mp e)
  refine ⟨d, (ct.and (eventually_gt_atTop (2/m))).mono ?_⟩
  rintro l ⟨hl,l1⟩
  rw [← hl]
  have hl0 : 0 < l := lt_trans (by positivity) l1
  have := deformJ ho hb (G := fun z => l • (g z.2 - z.1 • q))
    (contDiff_const.smul ((hg.comp contDiff_snd).sub (contDiff_fst.smul contDiff_const))) (by
      intro t ht x hx
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      rw [div_lt_iff₀ hm] at l1
      nlinarith [big t ht x hx])
  simpa using this

/-- `d` is the common value of the integrals for all smooth maps close to `f`. -/
def IsDeg (f : E → E) (Ω : Set E) (p : E) (δ : ℝ) (d : ℤ) : Prop :=
  ∀ g : E → E, ContDiff ℝ ∞ g → (∀ x ∈ closure Ω, ‖g x - f x‖ < δ) →
    ∀ᶠ l : ℝ in atTop, J Ω (fun x => l • (g x - p)) = d

/-- The triples of the statement. -/
structure Good (f : E → E) (Ω : Set E) (p : E) : Prop where
  op : IsOpen Ω
  bd : Bornology.IsBounded Ω
  co : ContinuousOn f (closure Ω)
  av : ∀ x ∈ frontier Ω, f x ≠ p

omit [MeasurableSpace E] [BorelSpace E] in
lemma Good.gap {f : E → E} {p : E} (h : Good f Ω p) :
    ∃ δ > 0, ∀ x ∈ frontier Ω, δ ≤ ‖f x - p‖ :=
  (frontier_compact h.bd).exists_forall_le'
    ((h.co.mono frontier_subset_closure).sub continuousOn_const).norm
    fun x hx => norm_pos_iff.mpr (sub_ne_zero.mpr (h.av x hx))

/-- top.degree.degree.proof, step 4. All close smooth maps give the same integer. -/
theorem existsDeg {f : E → E} {p : E} (h : Good f Ω p) {δ : ℝ} (hδ : 0 < δ)
    (low : ∀ x ∈ frontier Ω, δ ≤ ‖f x - p‖) : ∃ d, IsDeg f Ω p δ d := by
  obtain ⟨g₀,s₀,c₀⟩ := approx h.bd.isCompact_closure h.co hδ
  have ne (g₁ : E → E) (c₁ : ∀ x ∈ closure Ω, ‖g₁ x - f x‖ < δ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (x) (hx : x ∈ frontier Ω) : (1-t) • g₀ x + t • g₁ x - p ≠ 0 := by
    intro e
    have close : (1-t) • (g₀ x - f x) + t • (g₁ x - f x) ∈ ball (0:E) δ :=
      convex_ball (0:E) δ (mem_ball_zero_iff.mpr (c₀ x (frontier_subset_closure hx)))
        (mem_ball_zero_iff.mpr (c₁ x (frontier_subset_closure hx)))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    have eq : (1-t) • (g₀ x - f x) + t • (g₁ x - f x) = -(f x - p) := by
      rw [← sub_eq_zero]
      calc _ = (1-t) • g₀ x + t • g₁ x - p := by module
        _ = 0 := e
    rw [eq, mem_ball_zero_iff, norm_neg] at close
    exact close.not_ge (low x hx)
  obtain ⟨d,hd⟩ := integer h.op h.bd (g := fun x => g₀ x - p) (s₀.sub contDiff_const) (by
    intro x hx; simpa using ne g₀ c₀ 0 (by simp) x hx)
  refine ⟨d, fun g₁ s₁ c₁ => ?_⟩
  let G := fun z : ℝ × E => (1-z.1) • g₀ z.2 + z.1 • g₁ z.2 - p
  have sG : ContDiff ℝ ∞ G := (((contDiff_const.sub contDiff_fst).smul (s₀.comp contDiff_snd)).add
    (contDiff_fst.smul (s₁.comp contDiff_snd))).sub contDiff_const
  obtain ⟨m,hm,lo⟩ : ∃ m > 0, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ frontier Ω, m ≤ ‖G z‖ :=
    (isCompact_Icc.prod (frontier_compact h.bd)).exists_forall_le' sG.continuous.norm.continuousOn
      fun z hz => norm_pos_iff.mpr (ne g₁ c₁ z.1 hz.1 z.2 hz.2)
  filter_upwards [hd, eventually_gt_atTop m⁻¹] with l hl l1
  have hl0 : 0 < l := lt_trans (by positivity) l1
  have := deformJ h.op h.bd (G := fun z => l • G z) (contDiff_const.smul sG) (by
    intro t ht x hx
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    rw [inv_lt_iff_one_lt_mul₀ hm] at l1
    exact l1.trans_le (mul_le_mul_of_nonneg_left (lo (t,x) ⟨ht,hx⟩) hl0.le))
  rw [← hl]
  simpa [G] using this.symm

lemma IsDeg.unique {f : E → E} {p : E} (h : Good f Ω p) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {d e : ℤ} (hd : IsDeg f Ω p δ d) (he : IsDeg f Ω p ε e) : d = e := by
  obtain ⟨g,sg,cg⟩ := approx h.bd.isCompact_closure h.co (lt_min hδ hε)
  obtain ⟨l,a,b⟩ := ((hd g sg fun x hx => (cg x hx).trans_le (min_le_left _ _)).and
    (he g sg fun x hx => (cg x hx).trans_le (min_le_right _ _))).exists
  exact_mod_cast a.symm.trans b

open Classical in
/-- The degree. -/
def deg (f : E → E) (Ω : Set E) (p : E) : ℤ :=
  if h : ∃ d, ∃ δ > 0, IsDeg f Ω p δ d then h.choose else 0

lemma deg_spec {f : E → E} {p : E} (h : Good f Ω p) {δ : ℝ} (hδ : 0 < δ)
    (low : ∀ x ∈ frontier Ω, δ ≤ ‖f x - p‖) : IsDeg f Ω p δ (deg f Ω p) := by
  obtain ⟨d,hd⟩ := existsDeg h hδ low
  have ex : ∃ d, ∃ δ > 0, IsDeg f Ω p δ d := ⟨d,δ,hδ,hd⟩
  have eq : deg f Ω p = ex.choose := by simp only [deg, ex, ↓reduceDIte]
  obtain ⟨ε,hε,he⟩ := ex.choose_spec
  rw [eq, ← hd.unique h hδ hε he]
  exact hd

/-- Property (a) for a smooth map. -/
theorem regular {g : E → E} (hg : ContDiff ℝ ∞ g) {p : E} (h : Good g Ω p)
    (hr : ∀ x ∈ Ω, g x = p → (fderiv ℝ g x).det ≠ 0) :
    {x ∈ Ω | g x = p}.Finite ∧
      deg g Ω p = ∑ᶠ x ∈ {x ∈ Ω | g x = p}, (SignType.sign (fderiv ℝ g x).det : ℤ) := by
  have s : ContDiff ℝ ∞ fun x => g x - p := hg.sub contDiff_const
  have a : ∀ x ∈ frontier Ω, g x - p ≠ 0 := fun x hx => sub_ne_zero.mpr (h.av x hx)
  have r : ∀ x ∈ Ω, g x - p = 0 → (fderiv ℝ (fun x => g x - p) x).det ≠ 0 := by
    intro x hx e
    rw [fderiv_sub_const]
    exact hr x hx (sub_eq_zero.mp e)
  have c := count h.op h.bd bump_zero bump_integral bump_smooth.continuous s a r
  have f := (finiteFibre h.op h.bd s a r).1
  simp only [sub_eq_zero, fderiv_sub_const] at c f
  refine ⟨f, ?_⟩
  obtain ⟨δ,hδ,low⟩ := h.gap
  obtain ⟨l,u,v⟩ := ((deg_spec h hδ low g hg (by simpa using fun _ _ => hδ)).and c).exists
  exact_mod_cast u.symm.trans v

/-- The degree depends on the difference `f - p` only. -/
lemma shift {f : E → E} {p : E} (h : Good f Ω p) :
    deg f Ω p = deg (fun x => f x - p) Ω 0 := by
  have h' : Good (fun x => f x - p) Ω 0 :=
    ⟨h.op,h.bd,h.co.sub continuousOn_const,fun x hx => sub_ne_zero.mpr (h.av x hx)⟩
  obtain ⟨δ,hδ,low⟩ := h.gap
  obtain ⟨g,sg,cg⟩ := approx h.bd.isCompact_closure h.co hδ
  obtain ⟨l,u,v⟩ := ((deg_spec h hδ low g sg cg).and
    (deg_spec h' hδ (by simpa using low) (fun x => g x - p) (sg.sub contDiff_const)
      (by simpa using cg))).exists
  simp only [sub_zero] at v
  exact_mod_cast u.symm.trans v

/-- Property (b), the homotopy. -/
theorem homotopy (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {H : ℝ × E → E} {p : ℝ → E}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ closure Ω)) (hp : ContinuousOn p (Icc 0 1))
    (av : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, H (t,x) ≠ p t) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      deg (fun x => H (s,x)) Ω (p s) = deg (fun x => H (t,x)) Ω (p t) := by
  let D := fun z : ℝ × E => H z - p z.1
  have cD : ContinuousOn D (Icc 0 1 ×ˢ closure Ω) :=
    hH.sub (hp.comp continuousOn_fst fun z hz => hz.1)
  have good (t) (ht : t ∈ Icc (0:ℝ) 1) : Good (fun x => H (t,x)) Ω (p t) :=
    ⟨ho,hb,hH.comp (Continuous.prodMk_right t).continuousOn fun x hx => ⟨ht,hx⟩,av t ht⟩
  have goodD (t) (ht : t ∈ Icc (0:ℝ) 1) : Good (fun x => D (t,x)) Ω 0 :=
    ⟨ho,hb,cD.comp (Continuous.prodMk_right t).continuousOn fun x hx => ⟨ht,hx⟩,
      fun x hx => sub_ne_zero.mpr (av t ht x hx)⟩
  obtain ⟨m,hm,low⟩ : ∃ m > 0, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ frontier Ω, m ≤ ‖D z‖ :=
    (isCompact_Icc.prod (frontier_compact hb)).exists_forall_le'
      (cD.mono (prod_mono subset_rfl frontier_subset_closure)).norm
      fun z hz => norm_pos_iff.mpr (sub_ne_zero.mpr (av z.1 hz.1 z.2 hz.2))
  have uc := (isCompact_Icc.prod hb.isCompact_closure).uniformContinuousOn_of_continuous cD
  obtain ⟨ε,hε,close⟩ := Metric.uniformContinuousOn_iff.mp uc (m/2) (half_pos hm)
  -- one smooth map serves for two close times
  have step (s) (hs : s ∈ Icc (0:ℝ) 1) (t) (ht : t ∈ Icc (0:ℝ) 1) (hst : dist s t < ε) :
      deg (fun x => H (s,x)) Ω (p s) = deg (fun x => H (t,x)) Ω (p t) := by
    rw [shift (good s hs), shift (good t ht)]
    obtain ⟨g,sg,cg⟩ := approx hb.isCompact_closure (goodD s hs).co (half_pos hm)
    have a := deg_spec (goodD s hs) hm (by simpa using fun x hx => low (s,x) ⟨hs,hx⟩) g sg
      (fun x hx => (cg x hx).trans (half_lt_self hm))
    have b := deg_spec (goodD t ht) hm (by simpa using fun x hx => low (t,x) ⟨ht,hx⟩) g sg
      (fun x hx => by
        have := close (s,x) ⟨hs,hx⟩ (t,x) ⟨ht,hx⟩ (by
          rw [Prod.dist_eq, dist_self]; exact max_lt hst hε)
        rw [dist_eq_norm] at this
        calc ‖g x - D (t,x)‖ ≤ ‖g x - D (s,x)‖ + ‖D (s,x) - D (t,x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < m := by linarith [cg x hx])
    obtain ⟨l,u,v⟩ := (a.and b).exists
    exact_mod_cast u.symm.trans v
  let F : Icc (0:ℝ) 1 → ℤ := fun t => deg (fun x => H (t,x)) Ω (p t)
  have loc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    exact step s s.2 t t.2 hs
  intro s hs t ht
  exact loc.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩

/-- Property (b), the second sentence. -/
theorem boundary {f₀ f₁ : E → E} {p : E} (h₀ : Good f₀ Ω p) (c₁ : ContinuousOn f₁ (closure Ω))
    (e : EqOn f₀ f₁ (frontier Ω)) : deg f₀ Ω p = deg f₁ Ω p := by
  have := homotopy h₀.op h₀.bd (H := fun z => (1-z.1) • f₀ z.2 + z.1 • f₁ z.2) (p := fun _ => p)
    (((continuousOn_const.sub continuousOn_fst).smul (h₀.co.comp continuousOn_snd fun _ hz => (mem_prod.mp hz).2)).add
      (continuousOn_fst.smul (c₁.comp continuousOn_snd fun _ hz => (mem_prod.mp hz).2))) continuousOn_const (by
      intro t _ x hx
      change (1-t) • f₀ x + t • f₁ x ≠ p
      rw [← e hx, ← add_smul, sub_add_cancel, one_smul]
      exact h₀.av x hx) 0 (by simp) 1 (by simp)
  simpa using this

/-- Property (c), excision. -/
theorem excision {f : E → E} {p : E} {A B : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContinuousOn f (closure Ω)) (oA : IsOpen A) (oB : IsOpen B) (sA : A ⊆ Ω) (sB : B ⊆ Ω)
    (dis : Disjoint A B) (av : ∀ x ∈ closure Ω \ (A ∪ B), f x ≠ p) :
    deg f Ω p = deg f A p + deg f B p := by
  have fA : frontier A ⊆ closure Ω \ (A ∪ B) := by
    intro x hx
    rw [oA.frontier_eq] at hx
    refine ⟨closure_mono sA hx.1, ?_⟩
    rintro (h|h)
    · exact hx.2 h
    · exact (dis.closure_left oB).le_bot ⟨hx.1,h⟩
  have fB : frontier B ⊆ closure Ω \ (A ∪ B) := by
    intro x hx
    rw [oB.frontier_eq] at hx
    refine ⟨closure_mono sB hx.1, ?_⟩
    rintro (h|h)
    · exact (dis.closure_right oA).le_bot ⟨h,hx.1⟩
    · exact hx.2 h
  have fΩ : frontier Ω ⊆ closure Ω \ (A ∪ B) := by
    intro x hx
    rw [ho.frontier_eq] at hx
    exact ⟨hx.1, fun h => hx.2 (h.elim (@sA x) (@sB x))⟩
  have gA : Good f A p := ⟨oA,hb.subset sA,hf.mono (closure_mono sA),fun x hx => av x (fA hx)⟩
  have gB : Good f B p := ⟨oB,hb.subset sB,hf.mono (closure_mono sB),fun x hx => av x (fB hx)⟩
  have gΩ : Good f Ω p := ⟨ho,hb,hf,fun x hx => av x (fΩ hx)⟩
  have cR : IsCompact (closure Ω \ (A ∪ B)) := hb.isCompact_closure.diff (oA.union oB)
  obtain ⟨δ,hδ,low⟩ : ∃ δ > 0, ∀ x ∈ closure Ω \ (A ∪ B), δ ≤ ‖f x - p‖ :=
    cR.exists_forall_le' ((hf.mono sdiff_subset).sub continuousOn_const).norm
      fun x hx => norm_pos_iff.mpr (sub_ne_zero.mpr (av x hx))
  obtain ⟨g,sg,cg⟩ := approx hb.isCompact_closure hf hδ
  obtain ⟨m,hm,lo⟩ : ∃ m > 0, ∀ x ∈ closure Ω \ (A ∪ B), m ≤ ‖g x - p‖ := by
    apply cR.exists_forall_le' (sg.continuous.sub continuous_const).norm.continuousOn
    intro x hx
    rw [norm_pos_iff]
    intro e
    have c := cg x hx.1
    rw [sub_eq_zero.mp e, norm_sub_rev] at c
    exact c.not_ge (low x hx)
  obtain ⟨l,uΩ,uA,uB,l1,hl⟩ := ((deg_spec gΩ hδ (fun x hx => low x (fΩ hx)) g sg cg).and
    ((deg_spec gA hδ (fun x hx => low x (fA hx)) g sg fun x hx => cg x (closure_mono sA hx)).and
    ((deg_spec gB hδ (fun x hx => low x (fB hx)) g sg fun x hx => cg x (closure_mono sB hx)).and
    ((eventually_ge_atTop m⁻¹).and (eventually_gt_atTop 0))))).exists
  have int : IntegrableOn (fun x => bump (l • (g x - p)) *
      (fderiv ℝ (fun x => l • (g x - p)) x).det) Ω := by
    have s : ContDiff ℝ ∞ fun x => l • (g x - p) := contDiff_const.smul (sg.sub contDiff_const)
    have : Continuous fun x => bump (l • (g x - p)) * (fderiv ℝ (fun x => l • (g x - p)) x).det :=
      (bump_smooth.continuous.comp s.continuous).mul (ContinuousLinearMap.continuous_det.comp
        (s.continuous_fderiv (by simp)))
    exact (this.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have sum : J Ω (fun x => l • (g x - p)) =
      J A (fun x => l • (g x - p)) + J B (fun x => l • (g x - p)) := by
    simp only [J, I]
    rw [← setIntegral_union dis oB.measurableSet (int.mono_set sA) (int.mono_set sB)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet (union_subset sA sB)
    intro x hx
    rw [bump_zero, zero_mul]
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    rw [inv_le_iff_one_le_mul₀ hm] at l1
    exact l1.trans (mul_le_mul_of_nonneg_left (lo x ⟨subset_closure hx.1,hx.2⟩) hl.le)
  rw [uΩ,uA,uB] at sum
  exact_mod_cast sum

/-- Property (c), the second sentence. -/
theorem attained {f : E → E} {p : E} (h : Good f Ω p) (d : deg f Ω p ≠ 0) :
    ∃ x ∈ Ω, f x = p := by
  by_contra! n
  have all : ∀ x ∈ closure Ω, f x ≠ p := by
    intro x hx
    by_cases k : x ∈ Ω
    · exact n x k
    · exact h.av x (by rw [h.op.frontier_eq]; exact ⟨hx,k⟩)
  have zero : deg f ∅ p = 0 := by
    have g : Good f ∅ p := ⟨isOpen_empty,Bornology.isBounded_empty,by simp,by simp⟩
    obtain ⟨l,u⟩ := (deg_spec g one_pos (by simp) (fun _ => 0) contDiff_const (by simp)).exists
    simpa [J,I] using u.symm
  have := excision h.op h.bd h.co isOpen_empty isOpen_empty (empty_subset _) (empty_subset _)
    (disjoint_bot_left) (fun x hx => all x hx.1)
  rw [zero, add_zero] at this
  exact d this

/-- The identity has the degree one. -/
theorem identity (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {p : E} (hp : p ∈ Ω) :
    deg (fun x => x) Ω p = 1 := by
  have h : Good (fun x : E => x) Ω p := ⟨ho,hb,continuousOn_id,fun x hx e => by
    rw [ho.frontier_eq, e] at hx; exact hx.2 hp⟩
  have det (x : E) : (fderiv ℝ (fun x : E => x) x).det = 1 := by
    rw [fderiv_fun_id]; exact LinearMap.det_id
  rw [(regular (g := fun x => x) contDiff_id h fun x _ _ => by rw [det]; exact one_ne_zero).2]
  have : {x ∈ Ω | x = p} = {p} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hp,h⟩⟩
  rw [this, finsum_mem_singleton, det]
  simp

/-- top.degree.degree.proof. There is an integer for each triple with the properties (a) to (c).
The sum in (a) is over the finite set of solutions. -/
theorem degree (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ deg : (E → E) → Set E → E → ℤ, ∀ Ω : Set E, IsOpen Ω → Bornology.IsBounded Ω →
      -- (a)
      (∀ (f g : E → E) (p : E), ContDiff ℝ ∞ g → EqOn f g (closure Ω) →
        (∀ x ∈ frontier Ω, f x ≠ p) → (∀ x ∈ Ω, f x = p → (fderiv ℝ g x).det ≠ 0) →
        {x ∈ Ω | f x = p}.Finite ∧
        deg f Ω p = ∑ᶠ x ∈ {x ∈ Ω | f x = p}, (SignType.sign (fderiv ℝ g x).det : ℤ)) ∧
      (∀ p ∈ Ω, deg (fun x => x) Ω p = 1) ∧
      -- (b)
      (∀ (H : ℝ × E → E) (p : ℝ → E), ContinuousOn H (Icc 0 1 ×ˢ closure Ω) →
        ContinuousOn p (Icc 0 1) → (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, H (t,x) ≠ p t) →
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          deg (fun x => H (s,x)) Ω (p s) = deg (fun x => H (t,x)) Ω (p t)) ∧
      (∀ (f₀ f₁ : E → E) (p : E), ContinuousOn f₀ (closure Ω) → ContinuousOn f₁ (closure Ω) →
        (∀ x ∈ frontier Ω, f₀ x ≠ p) → EqOn f₀ f₁ (frontier Ω) → deg f₀ Ω p = deg f₁ Ω p) ∧
      -- (c)
      (∀ (f : E → E) (p : E), ContinuousOn f (closure Ω) → (∀ x ∈ frontier Ω, f x ≠ p) →
        (∀ A B : Set E, IsOpen A → IsOpen B → A ⊆ Ω → B ⊆ Ω → Disjoint A B →
          (∀ x ∈ closure Ω \ (A ∪ B), f x ≠ p) → deg f Ω p = deg f A p + deg f B p) ∧
        (deg f Ω p ≠ 0 → ∃ x ∈ Ω, f x = p)) := by
  borelize E
  refine ⟨deg, fun Ω ho hb => ⟨?_, fun p hp => identity ho hb hp,
    fun H p hH hp av => homotopy ho hb hH hp av,
    fun f₀ f₁ p c₀ c₁ av e => boundary ⟨ho,hb,c₀,av⟩ c₁ e,
    fun f p c av => ⟨fun A B oA oB sA sB d a => excision ho hb c oA oB sA sB d a,
      attained ⟨ho,hb,c,av⟩⟩⟩⟩
  intro f g p hg e av hr
  have gg : Good g Ω p := ⟨ho,hb,hg.continuous.continuousOn,fun x hx => by
    rw [← e (frontier_subset_closure hx)]; exact av x hx⟩
  have set : {x ∈ Ω | f x = p} = {x ∈ Ω | g x = p} := by
    ext x
    exact and_congr_right fun hx => by rw [e (subset_closure hx)]
  rw [set, boundary (f₁ := g) ⟨ho,hb,hg.continuous.continuousOn.congr e,av⟩ gg.co
    (e.mono frontier_subset_closure)]
  exact regular hg gg fun x hx k => hr x hx (by rw [e (subset_closure hx)]; exact k)

end Arche.Lessons.Degree.Degree
