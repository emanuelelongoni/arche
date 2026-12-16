import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-! B 2.1, the continuous image and path tests, and a compact sine curve. -/

open Real Set Topology

namespace Arche.SineCurve

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Exercise 2.1. Pairwise constancy includes the empty domain. -/
theorem twoColours : IsPreconnected (univ : Set X) ↔
    ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y := by
  classical
  constructor
  · intro h f hf x y
    by_contra hxy
    have cover : univ ⊆ (f ⁻¹' {f x}) ∪ (f ⁻¹' {f y}) := by
      intro z _
      change f z = f x ∨ f z = f y
      revert hxy
      cases f x <;> cases f y <;> cases f z <;> simp
    obtain ⟨z, _, hx, hy⟩ := h _ _
      (hf.isOpen_preimage _ (isOpen_discrete _))
      (hf.isOpen_preimage _ (isOpen_discrete _)) cover
      ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, rfl⟩
    exact hxy ((show f z = f x from hx).symm.trans hy)
  · rintro h U V hu hv cover ⟨x, -, hx⟩ ⟨y, -, hy⟩
    by_contra apart
    have excluded {z} (hz : z ∈ V) : z ∉ U := fun hzu => apart ⟨z, trivial, hzu, hz⟩
    let f : X → Bool := fun z => if z ∈ U then true else false
    have red : f ⁻¹' {true} = U := by ext z; simp [f]
    have blue : f ⁻¹' {false} = V := by
      ext z
      simp [f]
      exact ⟨fun hz => (cover (mem_univ z)).resolve_left hz, excluded⟩
    have hf : Continuous f := by
      apply IsLocallyConstant.continuous
      rw [IsLocallyConstant.iff_isOpen_fiber]
      rintro (_|_)
      · rwa [blue]
      · rwa [red]
    simpa [f, hx, excluded hy] using h f hf x y

theorem byPaths (h : ∀ x y : X, Nonempty (Path x y)) :
    IsPreconnected (univ : Set X) := by
  apply twoColours.mpr
  intro k hk x y
  obtain ⟨p⟩ := h x y
  have hp := twoColours.mp isPreconnected_univ (k ∘ p) (hk.comp p.continuous) 0 1
  simpa using hp

theorem imageTest {s : Set X} (hs : IsPreconnected s) (f : X → Y) (hf : ContinuousOn f s) :
    IsPreconnected (f '' s) := by
  rw [isPreconnected_iff_preconnectedSpace]
  constructor
  apply twoColours.mpr
  rintro c hc ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  let g : s → f '' s := fun z => ⟨f z, mem_image_of_mem f z.2⟩
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).codRestrict _
  exact twoColours.mp (Subtype.preconnectedSpace hs).isPreconnected_univ
    (c ∘ g) (hc.comp hg) ⟨x, hx⟩ ⟨y, hy⟩

/-- G has an endpoint at x = 1. K includes the wall. -/
noncomputable def trace : Set (ℝ × ℝ) :=
  (fun x : ℝ => (x, sin x⁻¹)) '' Ioc 0 1

noncomputable def curve : Set (ℝ × ℝ) := trace ∪ ({0} : Set ℝ) ×ˢ Icc (-1) 1

/-- Aim at the requested height, then wind far enough to beat any cutoff. -/
theorem nearWall {y a : ℝ} (hy : y ∈ Icc (-1) 1) (ha : 0 < a) :
    ∃ x ∈ Ioo (0 : ℝ) a, sin x⁻¹ = y := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((a⁻¹ - arcsin y) / (2 * π))
  have larger : a⁻¹ < arcsin y + n * (2 * π) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn]
  have pos := (inv_pos.mpr ha).trans larger
  refine ⟨_, ⟨inv_pos.mpr pos, ?_⟩, ?_⟩
  · simpa using one_div_lt_one_div_of_lt (inv_pos.mpr ha) larger
  · rw [inv_inv, sin_add_nat_mul_two_pi, sin_arcsin' hy]

theorem inBox : curve ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1 := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨hx, hy⟩)
  · exact ⟨⟨hx.1.le, hx.2⟩, sin_mem_Icc _⟩
  · exact ⟨by rw [show _ = (0 : ℝ) from hx]; simp, hy⟩

theorem closeTrace : closure trace = trace ∪ ({0} : Set ℝ) ×ˢ Icc (-1) 1 := by
  apply Subset.antisymm
  · rintro ⟨x, y⟩ hp
    have box : closure trace ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1 :=
      closure_minimal (fun _ hz => inBox (.inl hz)) (isClosed_Icc.prod isClosed_Icc)
    obtain ⟨⟨hx, hx'⟩, hy⟩ := box hp
    rcases hx.eq_or_lt with h | h
    · exact .inr ⟨h.symm, hy⟩
    obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hp
    have h₁ := continuous_fst.continuousAt.tendsto.comp hzlim
    have h₂ := continuous_snd.continuousAt.tendsto.comp hzlim
    refine .inl ⟨x, ⟨h, hx'⟩, Prod.ext rfl ?_⟩
    have hc : ContinuousAt (fun u : ℝ => sin u⁻¹) x :=
      continuous_sin.continuousAt.comp (continuousAt_inv₀ h.ne')
    refine tendsto_nhds_unique_of_forall (hc.tendsto.comp h₁) h₂ fun n => ?_
    obtain ⟨u, _, hu⟩ := hz n
    simp [← hu]
  · rintro p (hp | ⟨hx, hy⟩)
    · exact subset_closure hp
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨x, ⟨hx₀, hx'⟩, hsin⟩ := nearWall hy (lt_min hε zero_lt_one)
      refine ⟨(x, p.2), ⟨x, ⟨hx₀, (lt_min_iff.mp hx').2.le⟩, Prod.ext rfl hsin⟩, ?_⟩
      rw [Prod.dist_eq, show p.1 = 0 from hx]
      simpa [Real.dist_eq, abs_of_pos hx₀, hε] using (lt_min_iff.mp hx').1

theorem curveConnected : IsConnected curve := by
  have drawn : IsPreconnected trace := by
    apply imageTest isPreconnected_Ioc
    refine continuousOn_id.prodMk ?_
    exact continuous_sin.comp_continuousOn (continuousOn_id.inv₀ fun x hx => hx.1.ne')
  refine ⟨⟨(1, sin 1⁻¹), .inl ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩, ?_⟩
  rw [curve, ← closeTrace]
  rintro U V hu hv cover ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  obtain ⟨a, au, ag⟩ := mem_closure_iff.mp hp U hu hpu
  obtain ⟨b, bv, bg⟩ := mem_closure_iff.mp hq V hv hqv
  obtain ⟨z, hz, both⟩ := drawn U V hu hv (subset_closure.trans cover)
    ⟨a, ag, au⟩ ⟨b, bg, bv⟩
  exact ⟨z, subset_closure hz, both⟩

theorem curveCompact : IsCompact curve := by
  have closed : IsClosed curve := by rw [curve, ← closeTrace]; exact isClosed_closure
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed inBox

noncomputable def full : Set (ℝ × ℝ) :=
  (fun x : ℝ => (x, sin x⁻¹)) '' Ioi 0 ∪ ({0} : Set ℝ) ×ˢ Icc (-1) 1

theorem included : curve ⊆ full := by
  rintro _ (⟨x, hx, rfl⟩ | h)
  · exact .inl ⟨x, hx.1, rfl⟩
  · exact .inr h

/-- Only compactness of the clock is used. -/
theorem lastZero (x : unitInterval → ℝ) (hx : Continuous x) (h₀ : x 0 = 0) (h₁ : x 1 ≠ 0) :
    ∃ s < (1 : unitInterval), x s = 0 ∧ ∀ t > s, x t ≠ 0 := by
  have hc : IsCompact (x ⁻¹' {0}) := (isClosed_singleton.preimage hx).isCompact
  obtain ⟨s, hs, hmax⟩ := hc.exists_isGreatest ⟨0, h₀⟩
  refine ⟨s, lt_of_le_of_ne (unitInterval.le_one s) ?_, hs, ?_⟩
  · rintro rfl
    exact h₁ hs
  · exact fun t ht h => ht.not_ge (hmax h)

/-- Work before clipping. Extra room on the right cannot help. -/
theorem obstruction : ¬ JoinedIn full (0, 0) (1, sin 1) := by
  rintro ⟨p, hp⟩
  let x := fun t => (p t).1
  let y := fun t => (p t).2
  have hx : Continuous x := continuous_fst.comp p.continuous
  have hy : Continuous y := continuous_snd.comp p.continuous
  obtain ⟨s, hs, wall, left⟩ := lastZero x hx (by simp [x]) (by simp [x])
  have strip : y ⁻¹' Ioo (y s - 1) (y s + 1) ∈ 𝓝 s :=
    hy.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨d, hd, stays⟩ := exists_Ico_subset_of_mem_nhds strip ⟨1, hs⟩
  obtain ⟨b, hb, hbd⟩ := exists_between hd
  have xb : 0 < x b := by
    rcases hp b with ⟨u, hu, he⟩ | hw
    · simpa [x, ← he] using (show 0 < u from hu)
    · exact (left b hb hw.1).elim
  have force (v : ℝ) (hv : v ∈ Icc (-1) 1) : v ∈ Ioo (y s - 1) (y s + 1) := by
    obtain ⟨u, hu, height⟩ := nearWall hv xb
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hb.le hx.continuousOn
      (show u ∈ Icc (x s) (x b) from ⟨wall.symm ▸ hu.1.le, hu.2.le⟩)
    have hpos : 0 < x t := ht'.symm ▸ hu.1
    have graph : y t = sin (x t)⁻¹ := by
      rcases hp t with ⟨w, _, he⟩ | hw
      · simp [x, y, ← he]
      · exact (hpos.ne' hw.1).elim
    have within : y t ∈ Ioo (y s - 1) (y s + 1) :=
      stays ⟨ht.1, lt_of_le_of_lt ht.2 hbd⟩
    rwa [graph, ht', height] at within
  have top := (force 1 (by simp)).2
  have bottom := (force (-1) (by simp)).1
  linarith

theorem noCrossing : ¬ JoinedIn curve (0, 0) (1, sin 1) :=
  fun h => obstruction (h.mono included)

theorem endpoints : (0, 0) ∈ curve ∧ (1, sin 1) ∈ curve :=
  ⟨.inr ⟨rfl, by simp⟩, .inl ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩⟩

theorem continuum : IsConnected curve ∧ IsCompact curve ∧ ¬ IsPathConnected curve :=
  ⟨curveConnected, curveCompact, fun h =>
    noCrossing (h.joinedIn _ endpoints.1 _ endpoints.2)⟩

theorem carry {p q : ℝ × ℝ} (h : JoinedIn curve p q) : JoinedIn full p q :=
  h.mono included

theorem printedConnected : IsConnected full := by
  let G := (fun x : ℝ => (x, sin x⁻¹)) '' Ioi 0
  have drawn : IsPreconnected G := by
    apply imageTest isPreconnected_Ioi
    refine continuousOn_id.prodMk ?_
    exact continuous_sin.comp_continuousOn (continuousOn_id.inv₀ fun x hx =>
      (show 0 < x from hx).ne')
  have right : (1, sin 1) ∈ G := ⟨1, by simp, by simp⟩
  have joined := IsConnected.union ⟨_, endpoints.2, right⟩ curveConnected
    (show IsConnected G from ⟨⟨_, right⟩, drawn⟩)
  have eq : curve ∪ G = full := by
    apply Subset.antisymm
    · exact union_subset included (fun _ hz => .inl hz)
    · rintro p (hp | hp)
      · exact .inr hp
      · exact .inl (.inr hp)
  rwa [eq] at joined

theorem escapes : ¬ IsCompact full := by
  intro hc
  have hit (x : ℝ) (hx : 0 < x) : x ∈ Prod.fst '' full :=
    ⟨(x, sin x⁻¹), .inl ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨m, _, greatest⟩ := (hc.image continuous_fst).exists_isGreatest
    ⟨1, hit 1 zero_lt_one⟩
  have hm := greatest (hit 1 zero_lt_one)
  have bad := greatest (hit (m + 1) (by linarith))
  linarith

theorem printed : IsConnected full ∧ ¬ IsPathConnected full ∧ ¬ IsCompact full :=
  ⟨printedConnected, fun h =>
    obstruction (h.joinedIn _ (included endpoints.1) _ (included endpoints.2)), escapes⟩

theorem fold : Continuous (abs : ℝ → ℝ) ∧ IsConnected (univ : Set ℝ) ∧
    abs '' (univ : Set ℝ) = Ici (0 : ℝ) ∧ IsConnected (abs '' (univ : Set ℝ)) ∧
    IsConnected ({1} : Set ℝ) ∧ abs ⁻¹' ({1} : Set ℝ) = {-1, 1} ∧
    ¬ IsPreconnected (abs ⁻¹' ({1} : Set ℝ)) := by
  have outputs : abs '' (univ : Set ℝ) = Ici (0 : ℝ) := by
    apply Subset.antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact abs_nonneg x
    · exact fun x hx => ⟨x, trivial, abs_of_nonneg hx⟩
  have forward : IsConnected (abs '' (univ : Set ℝ)) :=
    ⟨univ_nonempty.image _, imageTest isPreconnected_univ _ continuous_abs.continuousOn⟩
  have inputs : abs ⁻¹' ({1} : Set ℝ) = {-1, 1} := by
    ext x
    change |x| = 1 ↔ x = -1 ∨ x = 1
    constructor
    · intro h
      rcases le_or_gt 0 x with hx | hx
      · exact .inr ((abs_of_nonneg hx).symm.trans h)
      · rw [abs_of_neg hx] at h
        exact .inl (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨continuous_abs, isConnected_univ, outputs, forward, isConnected_singleton, inputs, ?_⟩
  rw [inputs]
  intro connected
  have cover : ({-1, 1} : Set ℝ) ⊆ Iio 0 ∪ Ioi 0 := by
    rintro x (rfl | hx)
    · exact .inl (by simp)
    · exact .inr (show (0 : ℝ) < x by rw [show x = 1 from hx]; exact zero_lt_one)
  obtain ⟨x, _, hn, hp⟩ := connected _ _ isOpen_Iio isOpen_Ioi cover
    ⟨-1, by simp, by simp⟩ ⟨1, by simp, by simp⟩
  exact lt_asymm (show x < 0 from hn) hp

theorem sameReport (c : ℝ → Bool) : c |(-1 : ℝ)| = c |(1 : ℝ)| := by
  simp

theorem emptyTest (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsPreconnected (univ : Set X) ∧ ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y := by
  have vacuous : ∀ f : X → Bool, Continuous f → ∀ x y, f x = f y :=
    fun _ _ x => isEmptyElim x
  exact ⟨twoColours.mpr vacuous, vacuous⟩

end Arche.SineCurve
