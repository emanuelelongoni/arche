import Arche.Lessons.Manifolds.LiftedFlows
import Arche.Lessons.Manifolds.SubmanifoldStructure
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! Proper submersions are locally products. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.LiftedFlows Arche.Lessons.Manifolds.SubmanifoldStructure
namespace Arche.Lessons.Manifolds.Ehresmann

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [T2Space N]

/-- `f` is a smooth proper submersion. -/
structure ProperSubmersion (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (f : M → N) : Prop where
  smooth : ContMDiff I J ∞ f
  surjective : ∀ x, Surjective (mfderiv I J f x)
  proper : ∀ K : Set N, IsCompact K → IsCompact (f ⁻¹' K)

/-- The dimension of the target. -/
abbrev n (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E'] : ℕ := Module.finrank ℝ E'

/-- The dimension of the fibres. -/
abbrev k (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] : ℕ := Module.finrank ℝ E - Module.finrank ℝ E'

/-- A chart around `y` whose image is the cube, with `y` at the centre. -/
lemma cube_chart (J : ModelWithCorners ℝ E' H') [IsManifold J ∞ N] [J.Boundaryless] (y : N) :
    ∃ ψ : Chart J N (Fin (n E') → ℝ), y ∈ ψ.source ∧ ψ y = 0 ∧ ψ.target = Q (n E') := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  let ψ₀ := chart J y
  let A : E' ≃L[ℝ] (Fin (n E') → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  let ψ₁ := ψ₀.trans (Frobenius.shift A (ψ₀ y))
  have hy₀ : y ∈ ψ₀.source := mem_chart y
  have hy₁ : y ∈ ψ₁.source := ⟨hy₀, trivial⟩
  have h0 : ψ₁ y = 0 := by change A (ψ₀ y - ψ₀ y) = 0; rw [sub_self, map_zero]
  have h0t : (0 : Fin (n E') → ℝ) ∈ ψ₁.target := h0 ▸ mem_target ψ₁ hy₁
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 ψ₁.open_target 0 h0t
  let B : (Fin (n E') → ℝ) ≃L[ℝ] (Fin (n E') → ℝ) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  let ψ₂ := ψ₁.trans (Frobenius.shift B 0)
  have hB : ∀ a, B a = r⁻¹ • a := fun a => rfl
  have hy₂ : y ∈ ψ₂.source := ⟨hy₁, trivial⟩
  have h2 : ψ₂ y = 0 := by change B (ψ₁ y - 0) = 0; rw [h0, sub_self, map_zero]
  have ht : Q (n E') ⊆ ψ₂.target := by
    intro a ha
    refine ⟨trivial, hrt ?_⟩
    change B.symm a + 0 ∈ Metric.ball 0 r
    have h3 : B.symm a = r • a := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hB, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [add_zero, h3, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ha)
  exact ⟨restr ψ₂ Metric.isOpen_ball, (restr_source ψ₂ _).2 ⟨hy₂, by
    rw [h2]; exact Metric.mem_ball_self one_pos⟩, h2, restr_target ψ₂ _ ht⟩

variable {f : M → N}

lemma dims (hf : ProperSubmersion I J f) (x : M) :
    Module.finrank ℝ E = k E E' + n E' := by
  have : Module.finrank ℝ E' ≤ Module.finrank ℝ E := LinearMap.finrank_le_finrank_of_surjective
    (f := (mfderiv I J f x : E →L[ℝ] E').toLinearMap) (hf.surjective x)
  simp only [k, n]; omega

/-- Around each point `f` is a projection in suitable charts. -/
lemma local_form (hf : ProperSubmersion I J f) (x : M) {ψ : Chart J N (Fin (n E') → ℝ)}
    (hψ : f x ∈ ψ.source) : ∃ φ : Chart I M (Coord (k E E') (n E')), x ∈ φ.source ∧
      φ.source ⊆ f ⁻¹' ψ.source ∧ ∀ z ∈ φ.source, (φ z).2 = ψ (f z) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  refine submersion_chart (g := ψ ∘ f) (ψ.open_source.preimage hf.smooth.continuous)
    (ψ.contMDiffOn.comp hf.smooth.contMDiffOn fun _ h => h) hψ ?_ (dims hf x)
  rw [mfderiv_comp x (ψ.mdifferentiableAt (by simp) hψ) ((hf.smooth x).mdifferentiableAt (by simp))]
  refine Surjective.comp (g := d ψ (f x)) (fun w => ⟨e ψ (ψ (f x)) w, ?_⟩) (hf.surjective x)
  have := d_e ψ (mem_target ψ hψ) w
  rwa [left_inv ψ hψ] at this

/-- Step 1. The image is open and closed. -/
theorem range_clopen (hf : ProperSubmersion I J f) : IsClopen (range f) := by
  constructor
  · have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
    rw [← image_univ]
    exact (isProperMap_iff_isCompact_preimage.2 ⟨hf.smooth.continuous,
      fun K hK => hf.proper K hK⟩).isClosedMap _ isClosed_univ
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨ψ, hψ, -, -⟩ := cube_chart J (f x)
    obtain ⟨φ, hx, hs, hφ⟩ := local_form hf x hψ
    -- the points over which `φ` has the first coordinates of `x`
    have hc : ContinuousAt (fun y => ((φ x).1, ψ y)) (f x) :=
      continuousAt_const.prodMk (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ)).continuousAt
    have h1 : ∀ᶠ y in 𝓝 (f x), ((φ x).1, ψ y) ∈ φ.target := hc.preimage_mem_nhds
      (φ.open_target.mem_nhds (by rw [← hφ x hx]; exact mem_target φ hx))
    filter_upwards [h1, ψ.open_source.mem_nhds hψ] with y h2 h3
    refine ⟨φ.symm ((φ x).1, ψ y), ?_⟩
    have h4 := hφ _ (mem_source φ h2)
    rw [right_inv φ h2] at h4
    exact ψ.injOn (hs (mem_source φ h2)) h3 h4.symm

/-- The fibres are submanifolds (`geo.manifolds.regular-value`). -/
lemma fibre (hf : ProperSubmersion I J f) (y : N) :
    IsSubmanifold I (k E E') (n E') (f ⁻¹' {y}) := by
  intro q hq
  obtain ⟨ψ, hψ, h0, -⟩ := cube_chart J y
  have hq' : f q = y := hq
  obtain ⟨φ, hx, hs, hφ⟩ := local_form hf q (ψ := ψ) (hq'.symm ▸ hψ)
  refine ⟨φ, hx, fun z hz => ?_⟩
  rw [hφ z hz]
  constructor
  · intro h; rw [show f z = y from h, h0]
  · intro h; exact ψ.injOn (hs hz) hψ (h.trans h0.symm)

/-- The part of `M` over an open set. -/
def part (hf : ProperSubmersion I J f) (V : Opens N) : Opens M :=
  ⟨f ⁻¹' V, V.isOpen.preimage hf.smooth.continuous⟩

/-- Step 4. Over a neighbourhood of `y` the map is a projection from a product. -/
theorem trivial_over (hf : ProperSubmersion I J f) (y : N) :
    letI := charted (fibre hf y)
    ∃ (V : Opens N) (hy : y ∈ V) (Ψ : Diffeomorph (J.prod 𝓘(ℝ, Fin (k E E') → ℝ)) I
      (V × (f ⁻¹' {y} : Set M)) (part hf V) ∞),
      (∀ v x, f (Ψ (v, x)) = v) ∧ ∀ x, (Ψ (⟨y, hy⟩, x) : M) = x := by
  let _ := charted (fibre hf y)
  have := isManifold (fibre hf y)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨ψ, hψ, h0, ht⟩ := cube_chart J y
  let V : Opens N := ⟨ψ.source, ψ.open_source⟩
  let B : Opens M := part hf V
  have : LocallyCompactSpace B := Manifold.locallyCompact_of_finiteDimensional I
  have : IsManifold I 1 B := .of_le (n := ∞) (by simp)
  let g : B → Fin (n E') → ℝ := fun b => ψ (f b)
  have hg : ContMDiff I 𝓘(ℝ, Fin (n E') → ℝ) ∞ g := fun b =>
    (ContMDiffAt.comp (b : M) (g := ψ) (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds b.2))
      (hf.smooth b)).comp b contMDiff_subtypeVal.contMDiffAt
  have hs : ∀ b, Surjective (mfderiv I 𝓘(ℝ, Fin (n E') → ℝ) g b) := by
    intro b
    have h1 : MDifferentiableAt I 𝓘(ℝ, Fin (n E') → ℝ) (ψ ∘ f) (b : M) :=
      (ψ.mdifferentiableAt (by simp) b.2).comp _ ((hf.smooth b).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp b h1
      ((contMDiff_subtypeVal (I := I) (n := ∞) b).mdifferentiableAt (by simp))
    rw [show g = (ψ ∘ f) ∘ Subtype.val from rfl, h2]
    have h3 : Surjective (mfderiv I 𝓘(ℝ, Fin (n E') → ℝ) (ψ ∘ f) (b : M)) := by
      rw [mfderiv_comp (b : M) (ψ.mdifferentiableAt (by simp) b.2)
        ((hf.smooth b).mdifferentiableAt (by simp))]
      refine Surjective.comp (g := d ψ (f b)) (fun w => ⟨e ψ (ψ (f b)) w, ?_⟩) (hf.surjective b)
      have := d_e ψ (mem_target ψ b.2) w
      rwa [left_inv ψ b.2] at this
    intro w
    obtain ⟨v, hv⟩ := h3 w
    obtain ⟨u, hu⟩ := (TauCeti.bijective_mfderiv_subtype_val b).2 v
    exact ⟨u, (congrArg (mfderiv I 𝓘(ℝ, Fin (n E') → ℝ) (ψ ∘ f) (b : M)) hu).trans hv⟩
  have hp : ∀ K ⊆ Q (n E'), IsCompact K → IsCompact (g ⁻¹' K) := by
    intro K hK hKc
    rw [Subtype.isCompact_iff]
    have h1 : IsCompact (ψ.symm '' K) :=
      hKc.image_of_continuousOn (ψ.symm.contMDiffOn.continuousOn.mono
        fun a ha => (show a ∈ ψ.target from ht ▸ hK ha))
    convert hf.proper _ h1 using 1
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨ψ (f b), hb, left_inv ψ b.2⟩
    · rintro ⟨a, ha, hz⟩
      have h2 : a ∈ ψ.target := ht ▸ hK ha
      have h3 : f z ∈ ψ.source := by rw [← hz]; exact mem_source ψ h2
      refine ⟨⟨z, h3⟩, ?_, rfl⟩
      change ψ (f z) ∈ K
      rw [← hz, right_inv ψ h2]; exact ha
  have hQ : ∀ b, g b ∈ Q (n E') := fun b => ht ▸ mem_target ψ b.2
  have hinj : ∀ b : B, g b = 0 → f b = y := fun b hb => ψ.injOn b.2 hψ (hb.trans h0.symm)
  -- the statement is about the fibre only if it is not empty; the dimensions agree in any case
  by_cases hne : Nonempty B
  swap
  · have hF : IsEmpty (f ⁻¹' {y} : Set M) := ⟨fun x => hne ⟨⟨x, by
      change f x ∈ ψ.source; rw [show f x = y from x.2]; exact hψ⟩⟩⟩
    have hB : IsEmpty B := not_nonempty_iff.1 hne
    refine ⟨V, hψ, { toEquiv := Equiv.equivOfIsEmpty _ _
                     contMDiff_toFun := fun p => hF.elim p.2
                     contMDiff_invFun := fun b => hB.elim b }, fun v x => hF.elim x,
      fun x => hF.elim x⟩
  obtain ⟨b₀⟩ := hne
  obtain ⟨P, Ξ, h1, h2, h3, h4⟩ := product hg hs (dims hf b₀) hQ hp
  let ι : (f ⁻¹' {y} : Set M) → B := fun x =>
    ⟨x, by change f x ∈ ψ.source; rw [show f x = y from x.2]; exact hψ⟩
  have hι : ∀ x, g (ι x) = 0 := fun x => by
    change ψ (f x) = 0; rw [show f x = y from x.2, h0]
  have sι : ContMDiff 𝓘(ℝ, Fin (k E E') → ℝ) I ∞ ι :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff B ι).1 (inclusion_smooth (fibre hf y))
  have hvQ : ∀ v : V, ψ v ∈ Q (n E') := fun v => ht ▸ mem_target ψ v.2
  let Ψ : Diffeomorph (J.prod 𝓘(ℝ, Fin (k E E') → ℝ)) I (V × (f ⁻¹' {y} : Set M)) B ∞ :=
    { toFun := fun p => P (ψ p.1) (ι p.2)
      invFun := fun u => (⟨f u, u.2⟩, ⟨Ξ u, hinj _ (h4 u).1⟩)
      left_inv := by
        rintro ⟨v, x⟩
        obtain ⟨-, a, b⟩ := h1 (ψ v) (hvQ v) (ι x) (hι x)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact ψ.injOn (P (ψ v) (ι x)).2 v.2 a
        · change ((Ξ (P (ψ v) (ι x)) : B) : M) = x
          rw [b]
      right_inv := fun u => (h4 u).2
      contMDiff_toFun := fun p => by
        have e1 : ContMDiffAt (J.prod 𝓘(ℝ, Fin (k E E') → ℝ)) 𝓘(ℝ, Fin (n E') → ℝ) ∞
            (fun p : V × (f ⁻¹' {y} : Set M) => ψ p.1) p :=
          ContMDiffAt.comp p (g := ψ) (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds p.1.2))
            (contMDiff_subtypeVal.contMDiffAt.comp p contMDiffAt_fst)
        exact ContMDiffAt.comp p (g := uncurry P)
          (f := fun p : V × (f ⁻¹' {y} : Set M) => (ψ p.1, ι p.2))
          (h1 (ψ p.1) (hvQ p.1) (ι p.2) (hι p.2)).1 (e1.prodMk ((sι p.2).comp p contMDiffAt_snd))
      contMDiff_invFun := by
        refine ContMDiff.prodMk ?_ ?_
        · exact (TauCeti.ContMDiff.subtypeVal_comp_iff V _).1 (hf.smooth.comp contMDiff_subtypeVal)
        · exact lift_smooth (fibre hf y) (contMDiff_subtypeVal.comp h3) }
  refine ⟨V, hψ, Ψ, fun v x => ?_, fun x => ?_⟩
  · exact ψ.injOn (P (ψ v) (ι x)).2 v.2 (h1 (ψ v) (hvQ v) (ι x) (hι x)).2.1
  · change ((P (ψ y) (ι x) : B) : M) = x
    rw [h0, h2]

/-- Two fibres are diffeomorphic. -/
def Same (hf : ProperSubmersion I J f) (y z : N) : Prop :=
  letI := charted (fibre hf y)
  letI := charted (fibre hf z)
  Nonempty (Diffeomorph 𝓘(ℝ, Fin (k E E') → ℝ) 𝓘(ℝ, Fin (k E E') → ℝ)
    (f ⁻¹' {y} : Set M) (f ⁻¹' {z} : Set M) ∞)

lemma Same.symm {hf : ProperSubmersion I J f} {y z : N} (h : Same hf y z) : Same hf z y := by
  let _ := charted (fibre hf y)
  let _ := charted (fibre hf z)
  exact h.map Diffeomorph.symm

lemma Same.trans {hf : ProperSubmersion I J f} {y z w : N} (h : Same hf y z)
    (h' : Same hf z w) : Same hf y w := by
  let _ := charted (fibre hf y)
  let _ := charted (fibre hf z)
  let _ := charted (fibre hf w)
  exact ⟨h.some.trans h'.some⟩

/-- The fibres over the neighbourhood of step 4 are diffeomorphic to the fibre over `y`. -/
lemma same_near (hf : ProperSubmersion I J f) (y : N) : ∀ᶠ z in 𝓝 y, Same hf y z := by
  obtain ⟨V, hy, Ψ, h1, -⟩ := trivial_over hf y
  filter_upwards [V.isOpen.mem_nhds hy] with z hz
  let _ := charted (fibre hf y)
  let _ := charted (fibre hf z)
  let v : V := ⟨z, hz⟩
  let ι : (f ⁻¹' {z} : Set M) → part hf V := fun u =>
    ⟨u, by change f u ∈ V; rw [show f u = z from u.2]; exact hz⟩
  have sι : ContMDiff 𝓘(ℝ, Fin (k E E') → ℝ) I ∞ ι :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (part hf V) ι).1 (inclusion_smooth (fibre hf z))
  have hv : ∀ u, (Ψ.symm (ι u)).1 = v := fun u => Subtype.ext (by
    have := h1 (Ψ.symm (ι u)).1 (Ψ.symm (ι u)).2
    rw [Prod.mk.eta, Ψ.apply_symm_apply] at this
    exact this.symm.trans u.2)
  exact ⟨{
    toFun := fun x => ⟨Ψ (v, x), h1 v x⟩
    invFun := fun u => (Ψ.symm (ι u)).2
    left_inv := fun x => by
      change (Ψ.symm (Ψ (v, x))).2 = x
      rw [Ψ.symm_apply_apply]
    right_inv := fun u => Subtype.ext (by
      change ((Ψ (v, (Ψ.symm (ι u)).2) : part hf V) : M) = u
      rw [← hv u, Prod.mk.eta, Ψ.apply_symm_apply])
    contMDiff_toFun := lift_smooth (fibre hf z)
      (contMDiff_subtypeVal.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))
    contMDiff_invFun := contMDiff_snd.comp (Ψ.symm.contMDiff.comp sι) }⟩

/-- geo.manifolds.ehresmann.proof. Let `f` be a smooth proper submersion. (a) Its image is open and
closed, and `f` is surjective if the target is connected and the source is not empty. (b) Over a
neighbourhood `V` of `y` it is the projection of `V × f⁻¹(y)`, by a diffeomorphism that is the
identity on the fibre. (c) If the target is connected, all fibres are diffeomorphic. -/
theorem ehresmann (hf : ProperSubmersion I J f) :
    (IsClopen (range f) ∧ (ConnectedSpace N → Nonempty M → Surjective f)) ∧
    (∀ y ∈ range f, letI := charted (fibre hf y)
      ∃ (V : Opens N) (hy : y ∈ V) (Ψ : Diffeomorph (J.prod 𝓘(ℝ, Fin (k E E') → ℝ)) I
        (V × (f ⁻¹' {y} : Set M)) (part hf V) ∞),
        (∀ v x, f (Ψ (v, x)) = v) ∧ ∀ x, (Ψ (⟨y, hy⟩, x) : M) = x) ∧
    (ConnectedSpace N → ∀ y y' : N, Same hf y y') := by
  refine ⟨⟨range_clopen hf, fun _ _ => range_eq_univ.1
    ((range_clopen hf).eq_univ (range_nonempty f))⟩, fun y _ => trivial_over hf y, ?_⟩
  -- step 5: the points whose fibre is diffeomorphic to the one over `y` form an open set, and so
  -- do the others
  intro _ y y'
  have hc : IsClopen {z | Same hf y z} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [same_near hf z] with w hw h using hz (h.trans hw.symm)
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [same_near hf z] with w hw using Same.trans hz hw
  have := hc.eq_univ ⟨y, (same_near hf y).self_of_nhds⟩
  exact (this ▸ mem_univ y' : y' ∈ {z | Same hf y z})

end Arche.Lessons.Manifolds.Ehresmann
