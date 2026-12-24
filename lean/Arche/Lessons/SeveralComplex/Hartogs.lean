import Mathlib
import Arche.Lessons.SeveralComplex.Cauchy
import Arche.Lessons.SeveralComplex.Dbar
import Arche.Lessons.SeveralComplex.Shared

namespace Arche.Lessons.SeveralComplex.Hartogs
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped ContDiff
open Arche.Lessons.SeveralComplex.Cauchy
open Arche.Lessons.SeveralComplex.Dbar

variable {n : ℕ} {Ω K L : Set (Point n)}

/-! ### Holomorphic functions on open sets -/

lemma hol_mono {U V : Set (Point n)} {f : Point n → ℂ} (hf : holomorphic U f) (h : V ⊆ U) :
    holomorphic V f := ⟨hf.1.mono h, fun x hx => hf.2 x (h hx)⟩

lemma hol_congr {U : Set (Point n)} (ho : IsOpen U) {f g : Point n → ℂ} (hf : holomorphic U f)
    (h : EqOn g f U) : holomorphic U g :=
  (analytic_iff ho).mpr (((analytic_iff ho).mp hf).congr ho h.symm)

lemma hol_union {U V : Set (Point n)} (hU : IsOpen U) (hV : IsOpen V) {f : Point n → ℂ}
    (hf : holomorphic U f) (hg : holomorphic V f) : holomorphic (U ∪ V) f :=
  (analytic_iff (hU.union hV)).mpr fun x hx =>
    hx.elim ((analytic_iff hU).mp hf x) ((analytic_iff hV).mp hg x)

/-- Two holomorphic functions that agree on a nonempty open set, by Cauchy (c). -/
lemma agree {U W : Set (Point n)} (ho : IsOpen U) (hc : IsConnected U) {f g : Point n → ℂ}
    (hf : holomorphic U f) (hg : holomorphic U g) (oW : IsOpen W) (nW : W.Nonempty)
    (hW : W ⊆ U) (h : EqOn f g W) : EqOn f g U := by
  have d : holomorphic U (f - g) := (analytic_iff ho).mpr
    (((analytic_iff ho).mp hf).sub ((analytic_iff ho).mp hg))
  have z := zeros ho hc d oW nW hW fun x hx => by simp [h hx]
  exact fun x hx => sub_eq_zero.mp (z hx)

/-! ### Step 1 -/

/-- The smooth cutoff function. -/
theorem cutoff (hΩ : IsOpen Ω) (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ χ : Point n → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨V,hV,hKV,hVO,hc⟩ := exists_open_between_and_isCompact_closure hK hΩ hsub
  obtain ⟨U,hU,hKU,hUV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨χ,hd,hr,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hV isClosed_closure hUV
  have ht : tsupport χ = closure V := by rw [tsupport, hs]
  refine ⟨χ,hd,hr,show IsCompact (tsupport χ) by rwa [ht],by rwa [ht],?_⟩
  intro x hx
  filter_upwards [hU.mem_nhds (hKU hx)] with y hy
  exact (he y).mp (subset_closure hy)

lemma dbar_congr {u v : Point n → ℂ} {z : Point n} (h : u =ᶠ[𝓝 z] v) (j : Fin n) :
    dbar j u z = dbar j v z := by simp only [dbar, h.fderiv_eq]

lemma dbar_smooth {G : Point n → ℂ} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (j : Fin n) :
    ContDiffOn ℝ ∞ (dbar j G) Ω := by
  have d : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hG.fderiv_of_isOpen hΩ (by simp)
  unfold dbar
  exact ((d.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (d.clm_apply contDiffOn_const))).div_const _

/-- The derivatives with respect to z̄ⱼ and z̄ₖ commute. -/
lemma dbar_comm {G : Point n → ℂ} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) {z : Point n}
    (hz : z ∈ Ω) (j k : Fin n) : dbar k (dbar j G) z = dbar j (dbar k G) z := by
  have at_z : ContDiffAt ℝ ∞ G z := hG.contDiffAt (hΩ.mem_nhds hz)
  have d : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (((hG.fderiv_of_isOpen (m := ∞) hΩ (by simp)).contDiffAt (hΩ.mem_nhds hz))).differentiableAt
      (by simp)
  have sym : IsSymmSndFDerivAt ℝ G z := at_z.isSymmSndFDerivAt (by simp)
  have e (l : Fin n) (w : Point n) : fderiv ℝ (dbar l G) z w =
      (fderiv ℝ (fderiv ℝ G) z w (Pi.single l 1) +
        I * fderiv ℝ (fderiv ℝ G) z w (Pi.single l I)) / 2 := by
    have a (v : Point n) : HasFDerivAt (fun y => fderiv ℝ G y v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ G) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z d.hasFDerivAt
    have h := ((a (Pi.single l 1)).add ((a (Pi.single l I)).const_mul I)).mul_const (2⁻¹ : ℂ)
    have h' : HasFDerivAt (dbar l G) _ z := h
    rw [h'.fderiv]
    simp
    ring
  simp only [dbar.eq_1 k, dbar.eq_1 j (dbar k G), e]
  rw [sym.eq (Pi.single k 1) (Pi.single j 1), sym.eq (Pi.single k 1) (Pi.single j I),
    sym.eq (Pi.single k I) (Pi.single j 1), sym.eq (Pi.single k I) (Pi.single j I)]
  ring

/-- ana.several-complex.hartogs.proof, step 1: (1-χ)f, which means 0 near K, is corrected by a
smooth u with compact support to a function that is holomorphic on Ω. -/
theorem correction (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hK : IsCompact K)
    {f : Point n → ℂ} (hf : holomorphic (Ω \ K) f) {χ : Point n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (cχ : HasCompactSupport χ) (sχ : tsupport χ ⊆ Ω) (one : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) :
    ∃ G u : Point n → ℂ, (∀ z ∉ K, G z = (1 - χ z) * f z) ∧ ContDiff ℝ ∞ u ∧
      HasCompactSupport u ∧ holomorphic Ω (G - u) ∧ holomorphic (tsupport χ)ᶜ u := by
  classical
  have oΩK : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  let G := fun z => if z ∈ K then 0 else (1 - χ z : ℂ) * f z
  have G_eq (z) (hz : z ∉ K) : G z = (1 - χ z) * f z := by simp [G, hz]
  have sm : ContDiffOn ℝ ∞ G Ω := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases h : z ∈ K
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [one z h] with y hy
      simp [G, hy]
    · have m := oΩK.mem_nhds ⟨hz, h⟩
      have fs : ContDiffAt ℝ ∞ f z :=
        ((analytic_iff oΩK).mp hf z ⟨hz, h⟩).contDiffAt.restrict_scalars ℝ
      have cs : ContDiffAt ℝ ∞ (fun y => (1 - χ y : ℂ)) z :=
        contDiffAt_const.sub (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt
      refine (cs.mul fs).congr_of_eventuallyEq ?_
      filter_upwards [m] with y hy
      exact G_eq y hy.2
  have oL : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
  have KL : K ⊆ tsupport χ := fun x hx =>
    subset_tsupport χ (by rw [mem_support, (one x hx).self_of_nhds]; exact one_ne_zero)
  -- the error is 0 outside the support of χ
  let g := fun (j : Fin n) z => if z ∈ Ω then dbar j G z else 0
  have g0 (j) (z) (hz : z ∉ tsupport χ) : g j z = 0 := by
    by_cases h : z ∈ Ω
    · have zK : z ∉ K := fun h => hz (KL h)
      have e : G =ᶠ[𝓝 z] f := by
        filter_upwards [oL.mem_nhds hz] with y hy
        rw [G_eq y fun h => hy (KL h), image_eq_zero_of_notMem_tsupport hy]
        simp
      simp only [g, h, ite_true]
      rw [dbar_congr e]
      exact (holomorphic_iff fun y hy => (((analytic_iff oΩK).mp hf y hy).differentiableAt
        |>.restrictScalars ℝ)).mpr hf z ⟨h, zK⟩ j
    · simp [g, h]
  have gΩ (j) (z) (hz : z ∈ Ω) : g j =ᶠ[𝓝 z] dbar j G := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    simp [g, hy]
  have g_off (j) (z) (hz : z ∉ Ω) : g j =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [oL.mem_nhds fun h => hz (sχ h)] with y hy
    exact g0 j y hy
  have gs (j) : ContDiff ℝ ∞ (g j) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ Ω
    · exact ((dbar_smooth hΩ sm j).contDiffAt (hΩ.mem_nhds h)).congr_of_eventuallyEq (gΩ j z h)
    · exact contDiffAt_const.congr_of_eventuallyEq (g_off j z h)
  have gc (j) : HasCompactSupport (g j) := HasCompactSupport.intro cχ (g0 j)
  have co (j k) (z) : dbar k (g j) z = dbar j (g k) z := by
    by_cases h : z ∈ Ω
    · rw [dbar_congr (gΩ j z h), dbar_congr (gΩ k z h)]
      exact dbar_comm hΩ sm h j k
    · rw [dbar_congr (g_off j z h), dbar_congr (g_off k z h)]
      simp [dbar]
  obtain ⟨u, us, uc, hu⟩ := solve hn gs gc co
  have ud (z) : DifferentiableAt ℝ u z := us.differentiable (by simp) z
  have Gd (z) (hz : z ∈ Ω) : DifferentiableAt ℝ G z :=
    (sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨G, u, G_eq, us, uc, (holomorphic_iff fun z hz => (Gd z hz).sub (ud z)).mp ?_,
    (holomorphic_iff fun z _ => ud z).mp fun z hz j => (hu j z).trans (g0 j z hz)⟩
  intro z hz j
  have e : dbar j (G - u) z = dbar j G z - dbar j u z := by
    simp only [dbar, fderiv_sub (Gd z hz) (ud z), sub_apply]
    ring
  rw [e, hu j z]
  simp [g, hz]

/-! ### Step 2 -/

/-- A component of the complement of L meets the open set Ω that contains L. -/
theorem overlap (hΩ : IsOpen Ω) (hc : IsCompact L) (hl : L.Nonempty)
    (hs : L ⊆ Ω) {x : Point n} (hx : x ∈ Lᶜ) :
    (connectedComponentIn Lᶜ x ∩ Ω).Nonempty := by
  let W := connectedComponentIn Lᶜ x
  have ho : IsOpen W := hc.isClosed.isOpen_compl.connectedComponentIn
  by_contra hn
  have hclosed : IsClosed W := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    by_cases h : y ∈ L
    · exact mem_of_superset (hΩ.mem_nhds (hs h)) fun z hz hw => hn ⟨z,hw,hz⟩
    · have h' : y ∈ Lᶜ := h
      apply mem_of_superset (hc.isClosed.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn h'))
      intro z hz hw
      have eq : connectedComponentIn Lᶜ y = W :=
        (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hw).symm
      exact hy (by rw [← eq]; exact mem_connectedComponentIn h')
  have he := IsClopen.eq_univ (show IsClopen W from ⟨hclosed,ho⟩)
    ⟨x,mem_connectedComponentIn hx⟩
  obtain ⟨y,hy⟩ := hl
  exact hn ⟨y,show y ∈ W by simp [he],hs hy⟩

/-- The solution u is 0 on the component W of the complement of L that contains all points of
large absolute value. -/
lemma vanish (hn : 1 ≤ n) (hL : IsCompact L) {u : Point n → ℂ} (hu : holomorphic Lᶜ u)
    (cu : HasCompactSupport u) :
    ∃ x ∈ Lᶜ, EqOn u 0 (connectedComponentIn Lᶜ x) := by
  obtain ⟨B, hB⟩ := (hL.union cu).isBounded.exists_norm_le
  let R := max B 1
  have R0 : 0 < R := lt_max_of_lt_right one_pos
  let O := {z : Point n | ‖z‖ ∈ Ioi R}
  have oO : IsOpen O := isOpen_Ioi.preimage continuous_norm
  have cO : IsConnected O := Shared.radial_connected (Shared.rank_pi hn)
    isConnected_Ioi fun _ h => R0.trans h
  have off (z) (hz : z ∈ O) : z ∉ L ∪ tsupport u := fun h =>
    absurd ((hB z h).trans (le_max_left B 1)) (not_le.mpr hz)
  have OL : O ⊆ Lᶜ := fun z hz h => off z hz (Or.inl h)
  obtain ⟨x, hx⟩ := cO.nonempty
  have oW : IsOpen (connectedComponentIn Lᶜ x) := hL.isClosed.isOpen_compl.connectedComponentIn
  refine ⟨x, OL hx, zeros oW (isConnected_connectedComponentIn_iff.mpr (OL hx))
    (hol_mono hu (connectedComponentIn_subset _ _)) oO cO.nonempty
    (cO.isPreconnected.subset_connectedComponentIn hx OL) fun z hz => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h => off z hz (Or.inr h)

/-- ana.several-complex.hartogs.proof, steps 1 and 2: the continuation exists. -/
theorem extension (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hK : IsCompact K) (hsub : K ⊆ Ω)
    (cn : IsConnected (Ω \ K)) {f : Point n → ℂ} (hf : holomorphic (Ω \ K) f) :
    ∃ F, holomorphic Ω F ∧ EqOn F f (Ω \ K) := by
  rcases K.eq_empty_or_nonempty with rfl | nK
  · exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  obtain ⟨χ, hχ, _, cχ, sχ, one⟩ := cutoff hΩ hK hsub
  obtain ⟨G, u, hG, _, uc, hF, hu⟩ := correction hn hΩ hK hf hχ cχ sχ one
  have KL : K ⊆ tsupport χ := fun x hx =>
    subset_tsupport χ (by rw [mem_support, (one x hx).self_of_nhds]; exact one_ne_zero)
  obtain ⟨x, hx, u0⟩ := vanish (by omega) cχ hu uc
  have oW : IsOpen (connectedComponentIn (tsupport χ)ᶜ x) :=
    (isClosed_tsupport χ).isOpen_compl.connectedComponentIn
  have WL := connectedComponentIn_subset (tsupport χ)ᶜ x
  refine ⟨G - u, hF, agree (hΩ.sdiff hK.isClosed) cn (hol_mono hF sdiff_subset) hf
    (oW.inter hΩ) (overlap hΩ cχ (nK.mono KL) sχ hx)
    (fun z hz => ⟨hz.2, fun h => WL hz.1 (KL h)⟩) ?_⟩
  intro z hz
  have zL := WL hz.1
  rw [Pi.sub_apply, u0 hz.1, hG z fun h => zL (KL h), image_eq_zero_of_notMem_tsupport zL]
  simp

/-- Uniqueness, by the same argument. -/
theorem uniqueness (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hK : IsCompact K)
    (cn : IsConnected (Ω \ K)) {f F G : Point n → ℂ}
    (hF : holomorphic Ω F) (hG : holomorphic Ω G)
    (ef : EqOn F f (Ω \ K)) (eg : EqOn G f (Ω \ K)) : EqOn G F Ω :=
  agree hΩ hc hG hF (hΩ.sdiff hK.isClosed) cn.nonempty sdiff_subset (eg.trans ef.symm)

/-! ### Step 3 -/

/-- A ball without its centre is connected. -/
lemma punctured (hn : 1 ≤ n) (a : Point n) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball a r \ {a}) := by
  have h := (Shared.radial_connected (Shared.rank_pi hn) (isConnected_Ioo hr)
    fun _ h => h.1).image (fun z => a + z) (by fun_prop)
  convert h using 1
  ext z
  simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, mem_image, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h, ne⟩
    exact ⟨z - a, ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ne), by rwa [← dist_eq_norm]⟩, by simp⟩
  · rintro ⟨y, ⟨h0, h1⟩, rfl⟩
    exact ⟨by simpa using h1, by simpa using norm_pos_iff.mp h0⟩

/-- No isolated singularities: a ball and its centre. -/
theorem singularity (hn : 2 ≤ n) {U : Set (Point n)} (hU : IsOpen U) {a : Point n}
    (ha : a ∈ U) {f : Point n → ℂ} (hf : holomorphic (U \ {a}) f) :
    ∃ F, holomorphic U F ∧ EqOn F f (U \ {a}) := by
  classical
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨F, hF, e⟩ := extension hn isOpen_ball isCompact_singleton
    (singleton_subset_iff.mpr (mem_ball_self hr)) (punctured (by omega) a hr)
    (hol_mono hf (sdiff_subset_sdiff_left sub))
  have off : EqOn (update f a (F a)) f (U \ {a}) := fun z hz => update_of_ne hz.2 _ _
  refine ⟨update f a (F a), ?_, off⟩
  have oUa : IsOpen (U \ {a}) := hU.sdiff isClosed_singleton
  have h := hol_union oUa isOpen_ball (hol_congr oUa hf off)
    (hol_congr isOpen_ball hF (g := update f a (F a)) fun z hz => by
      by_cases h : z = a
      · subst h; simp
      · rw [update_of_ne h]; exact (e ⟨hz, h⟩).symm)
  refine hol_mono h fun z hz => ?_
  by_cases h : z = a
  · exact Or.inr (h ▸ mem_ball_self hr)
  · exact Or.inl ⟨hz, h⟩

/-- No isolated zeros: otherwise 1/f could be continued. -/
theorem isolated_zero (hn : 2 ≤ n) {U : Set (Point n)} (hU : IsOpen U) {a : Point n}
    (ha : a ∈ U) {f : Point n → ℂ} (hf : holomorphic U f) (h0 : f a = 0) :
    ∃ᶠ z in 𝓝[≠] a, f z = 0 := by
  intro h
  obtain ⟨V, hV, oV, aV⟩ := _root_.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp h).and (hU.mem_nhds ha))
  have Va : holomorphic (V \ {a}) f := hol_mono hf fun z hz => (hV z hz.1).2
  have oVa : IsOpen (V \ {a}) := oV.sdiff isClosed_singleton
  have inv : holomorphic (V \ {a}) fun z => (f z)⁻¹ := (analytic_iff oVa).mpr
    (((analytic_iff oVa).mp Va).inv fun z hz => (hV z hz.1).1 hz.2)
  obtain ⟨F, hF, e⟩ := singularity hn oV aV inv
  have c : Tendsto (fun z => F z * f z) (𝓝[≠] a) (𝓝 (F a * f a)) :=
    (((hF.1.continuousAt (oV.mem_nhds aV)).mul (hf.1.continuousAt (hU.mem_nhds ha))).tendsto).mono_left
      nhdsWithin_le_nhds
  have c1 : Tendsto (fun z => F z * f z) (𝓝[≠] a) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (oV.mem_nhds aV)] with z hz hz'
    rw [e ⟨hz', hz⟩, inv_mul_cancel₀ ((hV z hz').1 hz)]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : (𝓝[≠] a).NeBot := Module.punctured_nhds_neBot ℂ (Point n) a
  have := tendsto_nhds_unique c c1
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- ana.several-complex.hartogs.proof: there is exactly one continuation into the hole, and there
are no isolated singularities and no isolated zeros. -/
theorem hartogs {n : ℕ} (hn : 2 ≤ n) :
    (∀ Ω K : Set (Point n), IsOpen Ω → IsConnected Ω → IsCompact K → K ⊆ Ω →
      IsConnected (Ω \ K) → ∀ f : Point n → ℂ, holomorphic (Ω \ K) f →
      ∃ F, (holomorphic Ω F ∧ EqOn F f (Ω \ K)) ∧
        ∀ G, holomorphic Ω G → EqOn G f (Ω \ K) → EqOn G F Ω) ∧
    (∀ U : Set (Point n), IsOpen U → ∀ a ∈ U, ∀ f : Point n → ℂ, holomorphic (U \ {a}) f →
      ∃ F, holomorphic U F ∧ EqOn F f (U \ {a})) ∧
    ∀ U : Set (Point n), IsOpen U → ∀ a ∈ U, ∀ f : Point n → ℂ, holomorphic U f → f a = 0 →
      ∃ᶠ z in 𝓝[≠] a, f z = 0 := by
  refine ⟨fun Ω K oΩ cΩ hK sub cn f hf => ?_, fun U hU a ha f hf => singularity hn hU ha hf,
    fun U hU a ha f hf h0 => isolated_zero hn hU ha hf h0⟩
  obtain ⟨F, hF, e⟩ := extension hn oΩ hK sub cn hf
  exact ⟨F, ⟨hF, e⟩, fun G hG eg => uniqueness oΩ cΩ hK cn hF hG e eg⟩

end
end Arche.Lessons.SeveralComplex.Hartogs
