import Arche.Lessons.Manifolds.ChartFields

/-! Submanifolds, their tangent spaces, and rule (c) of `geo.manifolds.bracket`: the bracket of
two fields that are tangent to a submanifold is tangent to it. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function VectorField
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields
namespace Arche.Lessons.Manifolds.Submanifolds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinates `x₁, …, x_k` and `x_{k+1}, …, x_{k+l}`. -/
abbrev Coord (k l : ℕ) := (Fin k → ℝ) × (Fin l → ℝ)

/-- In the chart `φ` the set `L` is given by `x_{k+1} = ⋯ = x_m = 0`. -/
def Adapted {k l : ℕ} (φ : Chart I M (Coord k l)) (L : Set M) : Prop :=
  ∀ x ∈ φ.source, x ∈ L ↔ (φ x).2 = 0

/-- `L` is a submanifold of dimension `k` and codimension `l`. -/
def IsSubmanifold (I : ModelWithCorners ℝ E H) (k l : ℕ) (L : Set M) : Prop :=
  ∀ q ∈ L, ∃ φ : Chart I M (Coord k l), q ∈ φ.source ∧ Adapted φ L

/-- The tangent vectors at `q` of the smooth curves in `L`. -/
def TangentVectors (I : ModelWithCorners ℝ E H) (L : Set M) (q : M) : Set (TangentSpace I q) :=
  {v | ∃ γ : ℝ → M, ContMDiffAt 𝓘(ℝ) I ∞ γ 0 ∧ γ 0 = q ∧ (∀ᶠ t in 𝓝 0, γ t ∈ L) ∧
    @Eq E (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ)) v}

/-- In an adapted chart `T_q L` is the space of the first `k` coordinates. -/
lemma mem_tangent_iff {k l : ℕ} {φ : Chart I M (Coord k l)} {L : Set M} (hL : Adapted φ L)
    {q : M} (hq : q ∈ φ.source) (hqL : q ∈ L) (v : TangentSpace I q) :
    v ∈ TangentVectors I L q ↔ (d φ q v).2 = 0 := by
  constructor
  · rintro ⟨γ, hγ, h0, hin, hv⟩
    have hφ : MDifferentiableAt I 𝓘(ℝ, Coord k l) φ (γ 0) := by
      rw [h0]; exact φ.mdifferentiableAt (by simp) hq
    have hc := mfderiv_comp_apply (0 : ℝ) hφ (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
    have hd : DifferentiableAt ℝ (φ ∘ γ) 0 :=
      (hφ.comp 0 (hγ.mdifferentiableAt (by simp))).differentiableAt
    have hz : (fun t => (φ (γ t)).2) =ᶠ[𝓝 0] fun _ => 0 := by
      have : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ φ.source :=
        hγ.continuousAt.preimage_mem_nhds (by rw [h0]; exact φ.open_source.mem_nhds hq)
      filter_upwards [this, hin] with t ht htL using (hL _ ht).1 htL
    have hs : HasFDerivAt (fun t => (φ (γ t)).2)
        ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)).comp (fderiv ℝ (φ ∘ γ) 0)) 0 :=
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)).hasFDerivAt.comp 0 hd.hasFDerivAt
    have h1 := (hs.congr_of_eventuallyEq hz.symm).unique (hasFDerivAt_const 0 0)
    have h2 : (fderiv ℝ (φ ∘ γ) 0 1).2 = 0 := DFunLike.congr_fun h1 1
    rw [mfderiv_eq_fderiv] at hc
    subst h0
    have h3 : fderiv ℝ (φ ∘ γ) 0 1 = d φ (γ 0) v := hc.trans (congrArg (d φ (γ 0)) hv)
    rw [← h3]; exact h2
  · intro hv
    have hu : φ q ∈ φ.target := φ.map_source hq
    let c : ℝ → Coord k l := fun t => φ q + t • d φ q v
    have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
    have hc0 : c 0 = φ q := by simp [c]
    have hs : ContMDiffAt 𝓘(ℝ, Coord k l) I ∞ φ.symm (c 0) := by
      rw [hc0]; exact φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hu)
    refine ⟨φ.symm ∘ c, hs.comp 0 hc.contMDiff.contMDiffAt, ?_, ?_, ?_⟩
    · change φ.symm (c 0) = q
      rw [hc0]; exact φ.left_inv hq
    · have : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ φ.target :=
        hc.continuous.continuousAt.preimage_mem_nhds
          (by rw [hc0]; exact φ.open_target.mem_nhds hu)
      filter_upwards [this] with t ht
      refine (hL _ (φ.map_target ht)).2 ?_
      have h1 : φ (φ.symm (c t)) = c t := φ.right_inv ht
      have h2 : (φ q).2 = 0 := (hL q hq).1 hqL
      change (φ (φ.symm (c t))).2 = 0
      rw [h1]; simp [c, h2, hv]
    · have h := mfderiv_comp_apply (0 : ℝ) (hs.mdifferentiableAt (by simp))
        (hc.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)) (1 : ℝ)
      have hc' : mfderiv 𝓘(ℝ) 𝓘(ℝ, Coord k l) c 0 (1 : ℝ) = d φ q v := by
        rw [mfderiv_eq_fderiv]
        have : HasDerivAt c ((1 : ℝ) • d φ q v) 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
        exact (fderiv_apply_one_eq_deriv (f := c) (x := 0)).trans (this.deriv.trans (one_smul _ _))
      refine h.trans ?_
      refine (congrArg (e φ (c 0)) hc').trans ?_
      rw [hc0]; exact e_d φ hq v

variable [IsManifold I ∞ M] [IsManifold I 1 M]

/-- Rule (c) of `geo.manifolds.bracket`. Only the values on `L` near `p` matter. -/
theorem bracket_tangent {k l : ℕ} {L W : Set M} (hL : IsSubmanifold I k l L) (hW : IsOpen W)
    {X Y : (x : M) → TangentSpace I x} (hX : ∀ q ∈ W, SmoothAt I X q)
    (hY : ∀ q ∈ W, SmoothAt I Y q) (tX : ∀ q ∈ L ∩ W, X q ∈ TangentVectors I L q)
    (tY : ∀ q ∈ L ∩ W, Y q ∈ TangentVectors I L q) {p : M} (hp : p ∈ L ∩ W) :
    mlieBracket I X Y p ∈ TangentVectors I L p := by
  obtain ⟨φ, hφ, hA⟩ := hL p hp.1
  rw [mem_tangent_iff hA hφ hp.1]
  have hu : φ p ∈ φ.target := φ.map_source hφ
  have hpp : φ.symm (φ p) = p := φ.left_inv hφ
  -- near `φ p` the second components of the fields vanish where `x_{k+1} = ⋯ = x_m = 0`
  have key : ∀ Z : (x : M) → TangentSpace I x, (∀ q ∈ L ∩ W, Z q ∈ TangentVectors I L q) →
      ∀ᶠ u in 𝓝 (φ p), u.2 = 0 → (loc φ Z u).2 = 0 := by
    intro Z hZ
    have hW' : ∀ᶠ u in 𝓝 (φ p), φ.symm u ∈ W :=
      (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hu)).continuousAt.preimage_mem_nhds
        (by rw [show φ.symm (φ p) = p from hpp]; exact hW.mem_nhds hp.2)
    filter_upwards [hW', φ.open_target.mem_nhds hu] with u h1 h2 h3
    have hs : φ.symm u ∈ φ.source := φ.map_target h2
    have hr : φ (φ.symm u) = u := φ.right_inv h2
    have hm : φ.symm u ∈ L := (hA _ hs).2 (by rw [hr]; exact h3)
    exact (mem_tangent_iff hA hs hm _).1 (hZ _ ⟨hm, h1⟩)
  -- so their derivatives in directions along `L` have vanishing second components
  have h0 : (φ p).2 = 0 := (hA p hφ).1 hp.1
  have der : ∀ Z : (x : M) → TangentSpace I x, (∀ q ∈ L ∩ W, Z q ∈ TangentVectors I L q) →
      SmoothAt I Z p → ∀ a : Coord k l, a.2 = 0 → (fderiv ℝ (loc φ Z) (φ p) a).2 = 0 := by
    intro Z hZ sZ a ha
    have hd : HasFDerivAt (loc φ Z) (fderiv ℝ (loc φ Z) (φ p)) (φ p + (0 : ℝ) • a) := by
      simpa using ((loc_smooth φ hu (by rw [hpp]; exact sZ)).differentiableAt
        (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun t : ℝ => φ p + t • a) ((1 : ℝ) • a) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
    have h1 := (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)).hasFDerivAt.comp_hasDerivAt 0
      (hd.comp_hasDerivAt 0 hc)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), (loc φ Z (φ p + t • a)).2 = 0 := by
      have ht : Tendsto (fun t : ℝ => φ p + t • a) (𝓝 0) (𝓝 (φ p)) := by
        simpa using hc.continuousAt.tendsto
      filter_upwards [ht.eventually (key Z hZ)] with t h using h (by simp [h0, ha])
    have h3 := (h1.congr_of_eventuallyEq (f₁ := fun _ => 0)
      (h2.mono fun t h => h.symm)).unique (hasDerivAt_const 0 0)
    simpa using h3
  have hb := loc_bracket φ (X := X) (Y := Y) hu (by rw [hpp]; exact hX p hp.2)
    (by rw [hpp]; exact hY p hp.2)
  have h4 : d φ p (mlieBracket I X Y p) = loc φ (mlieBracket I X Y) (φ p) := by
    unfold loc; rw [hpp]
  rw [h4, hb, lieBracket_eq]
  change (fderiv ℝ (loc φ Y) (φ p) (loc φ X (φ p))).2
    - (fderiv ℝ (loc φ X) (φ p) (loc φ Y (φ p))).2 = 0
  rw [der Y tY (hY p hp.2) _ ((key X tX).self_of_nhds h0),
    der X tX (hX p hp.2) _ ((key Y tY).self_of_nhds h0), sub_zero]

end Arche.Lessons.Manifolds.Submanifolds
