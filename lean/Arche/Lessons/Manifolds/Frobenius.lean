import Arche.Lessons.Manifolds.FlowCoordinates
import Arche.Lessons.Manifolds.Submanifolds
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A smooth field of planes consists of tangent planes exactly if it is involutive. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function VectorField TauCeti
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.FlowCoordinates
namespace Arche.Lessons.Manifolds.Frobenius

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]

/-- A smooth field of `k`-dimensional subspaces of the tangent spaces. -/
structure PlaneField (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (k : ℕ)
    (D : (p : M) → Submodule ℝ (TangentSpace I p)) : Prop where
  dim : ∀ p, Module.finrank ℝ (D p) = k
  smooth : ∀ p, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ Z : Fin k → (x : M) → TangentSpace I x,
    (∀ i, ∀ q ∈ W, SmoothAt I (Z i) q) ∧ ∀ q ∈ W, Submodule.span ℝ (range fun i => Z i q) = D q

/-- Property (a). -/
def Involutive (D : (p : M) → Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ W : Set M, IsOpen W → ∀ X Y : (x : M) → TangentSpace I x,
    (∀ q ∈ W, SmoothAt I X q) → (∀ q ∈ W, SmoothAt I Y q) →
    (∀ q ∈ W, X q ∈ D q) → (∀ q ∈ W, Y q ∈ D q) → ∀ q ∈ W, mlieBracket I X Y q ∈ D q

/-- The coordinate field `∂_i`, `i ≤ k`, of a chart. -/
def partialField {k l : ℕ} (φ : Chart I M (Coord k l)) (i : Fin k) (q : M) : TangentSpace I q :=
  e φ (φ q) (Pi.single i 1, 0)

/-- The cube `(-r, r)^{k+l}`. -/
def cube (k l : ℕ) (r : ℝ) : Set (Coord k l) :=
  {u | (∀ i, u.1 i ∈ Ioo (-r) r) ∧ ∀ j, u.2 j ∈ Ioo (-r) r}

/-- A chart as in property (b). -/
def Flat {k l : ℕ} (D : (p : M) → Submodule ℝ (TangentSpace I p)) (φ : Chart I M (Coord k l)) :
    Prop :=
  (∃ r > 0, φ.target = cube k l r) ∧
    ∀ q ∈ φ.source, Submodule.span ℝ (range fun i => partialField φ i q) = D q

/-- Property (b). -/
def HasFlatCharts (k l : ℕ) (D : (p : M) → Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ p, ∃ φ : Chart I M (Coord k l), p ∈ φ.source ∧ Flat D φ

/-- `L` is a submanifold whose tangent spaces are the given planes. -/
def IsLeaf (k l : ℕ) (D : (p : M) → Submodule ℝ (TangentSpace I p)) (L : Set M) : Prop :=
  IsSubmanifold I k l L ∧ ∀ q ∈ L, TangentVectors I L q = D q

/-- Property (c). -/
def HasLeaves (k l : ℕ) (D : (p : M) → Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ p, ∃ L : Set M, p ∈ L ∧ IsLeaf k l D L

variable {k l : ℕ} {D : (p : M) → Submodule ℝ (TangentSpace I p)}

lemma sum_single (a : Fin k → ℝ) :
    ∑ i, a i • ((Pi.single i 1, 0) : Coord k l) = (a, 0) := by
  refine Prod.ext ?_ (by rw [Prod.snd_sum]; simp)
  rw [Prod.fst_sum]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma mem_flat {φ : Chart I M (Coord k l)} {q : M} (hq : q ∈ φ.source)
    (v : TangentSpace I q) : v ∈ Submodule.span ℝ (range fun i => partialField φ i q) ↔ (d φ q v).2 = 0 := by
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).trans ?_
  have h : ∀ a : Fin k → ℝ, ∑ i, a i • partialField φ i q = e φ (φ q) (a, 0) := by
    intro a
    rw [← sum_single, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha, h]
    have := d_e φ (mem_target φ hq) (a, 0)
    rw [left_inv φ hq] at this
    rw [this]
  · intro hv
    refine ⟨(d φ q v).1, ?_⟩
    rw [h, ← hv]
    exact e_d φ hq v

/-- The translation that moves `c` to `0`. -/
def shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (A : F ≃L[ℝ] F') (c : F) :
    PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F') F F' ∞ where
  toFun u := A (u - c)
  invFun w := A.symm w + c
  source := univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' u _ := by simp
  right_inv' w _ := by simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (A.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn
  contMDiffOn_invFun := (A.symm.contDiff.add contDiff_const).contMDiff.contMDiffOn

lemma d_shift {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (φ : Chart I M F) (A : F ≃L[ℝ] F') (c : F) {p : M}
    (hp : p ∈ φ.source) (v : E) : d (φ.trans (shift A c)) p v = A (d φ p v) := by
  rw [d_trans φ _ hp (mem_univ _)]
  have h : HasFDerivAt (shift A c) (A : F →L[ℝ] F') (φ p) := by
    have := A.hasFDerivAt.comp (φ p) ((hasFDerivAt_id (φ p)).sub_const c)
    exact this
  rw [h.fderiv]; rfl

/-- Step 1. The sets on which `x_{k+1}, …, x_m` are constant are submanifolds as in (c). -/
theorem slice_leaf {φ : Chart I M (Coord k l)} (hφ : Flat D φ) (c : Fin l → ℝ) :
    IsLeaf k l D {q ∈ φ.source | (φ q).2 = c} := by
  let L := {q ∈ φ.source | (φ q).2 = c}
  let ψ : Chart I M (Coord k l) := φ.trans (shift (.refl ℝ (Coord k l)) (0, c))
  have hs : ∀ q, q ∈ ψ.source ↔ q ∈ φ.source := fun q => and_iff_left trivial
  have hψ : ∀ q, (ψ q).2 = (φ q).2 - c := fun q => rfl
  have ad : Adapted ψ L := fun q hq => by
    rw [hψ, sub_eq_zero]; exact and_iff_right ((hs q).1 hq)
  refine ⟨fun q hq => ⟨ψ, (hs q).2 hq.1, ad⟩, fun q hq => Set.ext fun v => ?_⟩
  have h1 : d ψ q v = d φ q v := d_shift φ (.refl ℝ (Coord k l)) (0, c) hq.1 v
  rw [mem_tangent_iff ad ((hs q).2 hq.1) hq, h1, ← hφ.2 q hq.1]
  exact (mem_flat hq.1 v).symm

theorem charts_leaves (h : HasFlatCharts k l D) : HasLeaves k l D := fun p => by
  obtain ⟨φ, hp, hφ⟩ := h p
  exact ⟨{q ∈ φ.source | (φ q).2 = (φ p).2}, ⟨hp, rfl⟩, slice_leaf hφ (φ p).2⟩

/-- Step 2. The bracket stays tangent to a submanifold. -/
theorem leaves_involutive (h : HasLeaves k l D) : Involutive D := by
  intro W hW X Y hX hY tX tY p hp
  obtain ⟨L, hpL, hL, hT⟩ := h p
  have := bracket_tangent hL hW hX hY (fun q hq => by rw [hT q hq.1]; exact tX q hq.2)
    (fun q hq => by rw [hT q hq.1]; exact tY q hq.2) ⟨hpL, hp⟩
  rwa [hT p hpL] at this

/-- Coordinates in which a given subspace is spanned by the first `k` unit vectors. -/
lemma exists_linear (V : Submodule ℝ E) (hV : Module.finrank ℝ V = k)
    (hm : Module.finrank ℝ E = k + l) : ∃ A : E ≃L[ℝ] Coord k l, ∀ v, v ∈ V ↔ (A v).2 = 0 := by
  obtain ⟨Q, hQ⟩ := V.exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hQ
  let a : V ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
  let b : Q ≃ₗ[ℝ] (Fin l → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let A : E ≃ₗ[ℝ] Coord k l := (V.prodEquivOfIsCompl Q hQ).symm.trans (a.prodCongr b)
  refine ⟨A.toContinuousLinearEquiv, fun v => ?_⟩
  change _ ↔ b ((V.prodEquivOfIsCompl Q hQ).symm v).2 = 0
  rw [b.map_eq_zero_iff, Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]

/-- The chart of step 3: `p` is at `0` and `E_p` is spanned by `∂₁, …, ∂_k`. -/
lemma start_chart [I.Boundaryless] (hD : PlaneField I k D) (hm : Module.finrank ℝ E = k + l)
    (p : M) : ∃ φ : Chart I M (Coord k l), p ∈ φ.source ∧ φ p = 0 ∧
      ∀ v : E, v ∈ D p ↔ (d φ p v).2 = 0 := by
  let φ₀ := chart I p
  have hp : p ∈ φ₀.source := mem_chart p
  obtain ⟨A, hA⟩ := exists_linear (E := E) (D p) (hD.dim p) hm
  let L := (eEquiv φ₀ (mem_target φ₀ hp)).trans A
  refine ⟨φ₀.trans (shift L (φ₀ p)), ⟨hp, trivial⟩, ?_, fun v => ?_⟩
  · change L (φ₀ p - φ₀ p) = 0
    rw [sub_self, map_zero]
  · rw [d_shift φ₀ L _ hp]
    change _ ↔ (A (e φ₀ (φ₀ p) (d φ₀ p v))).2 = 0
    rw [e_d φ₀ hp]
    exact hA v

/-- Step 3. In the chart of `start_chart` there are smooth fields `X₁, …, X_k` near `0` that lie in
the planes, have the first `k` components of `∂₁, …, ∂_k`, and have brackets zero. -/
lemma commuting_fields (hD : PlaneField I k D) (inv : Involutive D) {φ : Chart I M (Coord k l)}
    {p : M} (hp : p ∈ φ.source) (h0 : φ p = 0) (hA : ∀ v : E, v ∈ D p ↔ (d φ p v).2 = 0) :
    ∃ X : Fin k → Coord k l → Coord k l, ∀ᶠ u in 𝓝 (0 : Coord k l), u ∈ φ.target ∧
      (∀ i, ContDiffAt ℝ ∞ (X i) u) ∧ (∀ i, e φ u (X i u) ∈ D (φ.symm u)) ∧
      (∀ i, (X i u).1 = Pi.single i 1) ∧ ∀ i j, lieBracket ℝ (X i) (X j) u = 0 := by
  obtain ⟨W, hW, hpW, Z, hZ, hspan⟩ := hD.smooth p
  have h0t : (0 : Coord k l) ∈ φ.target := h0 ▸ mem_target φ hp
  have hs0 : φ.symm 0 = p := by rw [← h0]; exact left_inv φ hp
  -- `B u` has the columns `Y_i(u)`, the given fields in the chart
  let B : Coord k l → (Fin k → ℝ) →L[ℝ] Coord k l := fun u =>
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (loc φ (Z i) u)
  have hB : ∀ u a, B u a = ∑ i, a i • loc φ (Z i) u := fun u a => by simp [B]
  have hran : ∀ u ∈ φ.target, φ.symm u ∈ W → ∀ w, e φ u w ∈ D (φ.symm u) ↔ ∃ a, B u a = w := by
    intro u hu huW w
    rw [← hspan _ huW]
    refine (Submodule.mem_span_range_iff_exists_fun (M := TangentSpace I (φ.symm u)) ℝ).trans
      (exists_congr fun a => ?_)
    have h1 : @Eq (TangentSpace I (φ.symm u)) (e φ u (B u a))
        (∑ i, a i • Z i (φ.symm u)) := by
      refine (congrArg (e φ u) (hB u a)).trans ((map_sum (e φ u) _ _).trans ?_)
      refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg (a i • ·) ?_)
      have := e_d φ (mem_source φ hu) (Z i (φ.symm u))
      rwa [right_inv φ hu] at this
    exact ⟨fun h => (eEquiv φ hu).injective (h1.trans h),
      fun h => h1.symm.trans (congrArg (e φ u) h)⟩
  -- `C u = P B u` is invertible at `0`, and so near `0`
  let C : Coord k l → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := fun u =>
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin l → ℝ)).comp (B u)
  have nW : ∀ᶠ u in 𝓝 (0 : Coord k l), φ.symm u ∈ W :=
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds h0t)).continuousAt.preimage_mem_nhds
      (by rw [show φ.symm (0 : Coord k l) = p from hs0]; exact hW.mem_nhds hpW)
  have hC0 : IsUnit (C 0) := by
    have hsurj : Surjective (C 0) := fun a => by
      have h1 : e φ 0 (a, 0) ∈ D (φ.symm 0) := by
        rw [hs0]
        refine (hA _).2 ?_
        have := d_e φ h0t (a, 0)
        rw [hs0] at this
        rw [this]
      obtain ⟨b, hb⟩ := (hran 0 h0t (hs0 ▸ hpW) _).1 h1
      exact ⟨b, congrArg Prod.fst hb⟩
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨LinearMap.injective_iff_surjective (f := (C 0 : (Fin k → ℝ) →ₗ[ℝ] _)).2 hsurj, hsurj⟩
  have sY : ∀ u ∈ φ.target, φ.symm u ∈ W → ∀ i, ContDiffAt ℝ ∞ (loc φ (Z i)) u :=
    fun u hu huW i => loc_smooth φ hu (hZ i _ huW)
  have sB : ∀ u ∈ φ.target, φ.symm u ∈ W → ContDiffAt ℝ ∞ B u := fun u hu huW =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (sY u hu huW i)
  have sC : ∀ u ∈ φ.target, φ.symm u ∈ W → ContDiffAt ℝ ∞ C u := fun u hu huW =>
    contDiffAt_const.clm_comp (sB u hu huW)
  have nC : ∀ᶠ u in 𝓝 (0 : Coord k l), IsUnit (C u) :=
    (sC 0 h0t (hs0 ▸ hpW)).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hC0)
  -- the unique `X_i(u)` in the plane with `P X_i(u) = e_i`
  let X : Fin k → Coord k l → Coord k l := fun i u => B u (Ring.inverse (C u) (Pi.single i 1))
  have ev : ∀ᶠ u in 𝓝 (0 : Coord k l), u ∈ φ.target ∧ φ.symm u ∈ W ∧ IsUnit (C u) :=
    Filter.Eventually.and (φ.open_target.mem_nhds h0t) (nW.and nC)
  obtain ⟨G, hG, hGo, h0G⟩ := eventually_nhds_iff.1 ev
  have sX : ∀ u ∈ G, ∀ i, ContDiffAt ℝ ∞ (X i) u := by
    intro u hu i
    obtain ⟨h1, h2, U, hU⟩ := hG u hu
    have h3 : ContDiffAt ℝ ∞ (fun u => Ring.inverse (C u)) u :=
      ContDiffAt.comp u (g := Ring.inverse) (hU ▸ contDiffAt_ringInverse ℝ U) (sC u h1 h2)
    exact (sB u h1 h2).clm_apply (h3.clm_apply contDiffAt_const)
  have pX : ∀ u ∈ G, ∀ i, (X i u).1 = Pi.single i 1 := by
    intro u hu i
    change (C u * Ring.inverse (C u)) (Pi.single i 1) = _
    rw [Ring.mul_inverse_cancel _ (hG u hu).2.2]; rfl
  have dX : ∀ u ∈ G, ∀ i, e φ u (X i u) ∈ D (φ.symm u) := fun u hu i =>
    (hran u (hG u hu).1 (hG u hu).2.1 _).2 ⟨_, rfl⟩
  refine ⟨X, ?_⟩
  filter_upwards [hGo.mem_nhds h0G] with u hu
  refine ⟨(hG u hu).1, sX u hu, dX u hu, pX u hu, fun i j => ?_⟩
  -- the bracket lies in the plane by (a)
  let V : Set M := φ.source ∩ φ ⁻¹' G
  have hV : IsOpen V := φ.toOpenPartialHomeomorph.isOpen_inter_preimage hGo
  have sV : ∀ i, ∀ q ∈ V, SmoothAt I (push φ (X i)) q := fun i q hq =>
    push_smooth φ hq.1 (sX _ hq.2 i)
  have dV : ∀ i, ∀ q ∈ V, push φ (X i) q ∈ D q := fun i q hq => by
    have := dX _ hq.2 i
    rwa [left_inv φ hq.1] at this
  have hut := (hG u hu).1
  have huV : φ.symm u ∈ V := ⟨mem_source φ hut, by
    change φ (φ.symm u) ∈ G; rw [right_inv φ hut]; exact hu⟩
  have h1 := inv V hV _ _ (sV i) (sV j) (dV i) (dV j) _ huV
  have h2 : loc φ (mlieBracket I (push φ (X i)) (push φ (X j))) u = lieBracket ℝ (X i) (X j) u := by
    rw [loc_bracket φ hut (sV i _ huV) (sV j _ huV)]
    apply Filter.EventuallyEq.lieBracket_vectorField_eq
    all_goals filter_upwards [φ.open_target.mem_nhds hut] with z hz using loc_push φ hz
  have h3 : e φ u (lieBracket ℝ (X i) (X j) u) ∈ D (φ.symm u) := by
    rw [← h2]
    have := e_d φ (mem_source φ hut) (mlieBracket I (push φ (X i)) (push φ (X j)) (φ.symm u))
    rw [right_inv φ hut] at this
    unfold loc
    rw [this]; exact h1
  -- its first `k` components are `0`, since those of `X_i` and `X_j` are constant
  have h4 : ∀ i v, (fderiv ℝ (X i) u v).1 = 0 := by
    intro i v
    have a := (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin l → ℝ)).hasFDerivAt.comp u
      ((sX u hu i).differentiableAt (by simp)).hasFDerivAt
    have b : (fun u => (X i u).1) =ᶠ[𝓝 u] fun _ => Pi.single i 1 := by
      filter_upwards [hGo.mem_nhds hu] with z hz using pX z hz i
    exact DFunLike.congr_fun ((a.congr_of_eventuallyEq b.symm).unique (hasFDerivAt_const _ u)) v
  have h5 : (lieBracket ℝ (X i) (X j) u).1 = 0 := by
    rw [lieBracket_eq]
    change (fderiv ℝ (X j) u (X i u)).1 - (fderiv ℝ (X i) u (X j u)).1 = 0
    rw [h4, h4, sub_zero]
  -- and `P` is injective on the plane
  obtain ⟨a, ha⟩ := (hran u hut (hG u hu).2.1 _).1 h3
  have h6 : C u a = 0 := by change (B u a).1 = 0; rw [ha, h5]
  have h7 : a = 0 := (ContinuousLinearMap.isUnit_iff_bijective.1 (hG u hu).2.2).1
    (h6.trans (map_zero _).symm)
  rw [← ha, h7, map_zero]

/-- Step 4. The times along the flows of the commuting fields are the new coordinates. -/
theorem involutive_charts [I.Boundaryless] (hD : PlaneField I k D)
    (hm : Module.finrank ℝ E = k + l) (inv : Involutive D) : HasFlatCharts k l D := by
  intro p
  obtain ⟨φ, hp, h0, hA⟩ := start_chart hD hm p
  obtain ⟨X, hX⟩ := commuting_fields hD inv hp h0 hA
  have hs0 : φ.symm 0 = p := by rw [← h0]; exact left_inv φ hp
  obtain ⟨G, hG, hGo, h0G⟩ := eventually_nhds_iff.1 hX
  -- the fields are continued to the whole space by a bump function
  obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.1 hGo 0 h0G
  let ρ : ContDiffBump (0 : Coord k l) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let X' : Fin k → Coord k l → Coord k l := fun i u => ρ u • X i u
  have sX' : ∀ i, ContDiff ℝ ∞ (X' i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : Coord k l) (R / 2)
    · exact ρ.contDiffAt.smul
        ((hG u (hRG (Metric.closedBall_subset_ball (by linarith) hu))).2.1 i)
    · have : X' i =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu] with z hz
        have : ρ z = 0 := ρ.zero_of_le_dist (by
          have := not_le.1 (fun h => hz (Metric.mem_closedBall.2 h)); exact this.le)
        simp [X', this]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have eqX : ∀ᶠ u in 𝓝 (0 : Coord k l), ∀ i, X' i u = X i u := by
    filter_upwards [Metric.ball_mem_nhds (0 : Coord k l) (show 0 < R / 4 by linarith)] with u hu i
    have : ρ u = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
    simp [X', this]
  have hb : ∀ i j, ∀ᶠ u in 𝓝 (0 : Coord k l), lieBracket ℝ (X' i) (X' j) u = 0 := by
    intro i j
    filter_upwards [eqX.eventually_nhds, hGo.mem_nhds h0G] with u h1 h2
    rw [← (hG u h2).2.2.2.2 i j]
    exact Filter.EventuallyEq.lieBracket_vectorField_eq (h1.mono fun z h => h i)
      (h1.mono fun z h => h j)
  -- the map `Φ(θ, z) = φ¹_{θ₁} ∘ ⋯ ∘ φᵏ_{θₖ} (0, z)`
  let ι : Coord k l →L[ℝ] (Fin k → ℝ) × Coord k l :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.inr ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let Φ : Coord k l → Coord k l := fun w => run X' (List.finRange k) w.1 (0, w.2)
  have hι : Tendsto ι (𝓝 0) (𝓝 (0, 0)) := by
    have := ι.continuous.tendsto 0; rwa [map_zero] at this
  have Φ0 : ∀ z, Φ (0, z) = (0, z) := fun z => run_zero _ _
  have sΦ : ∀ᶠ w in 𝓝 (0 : Coord k l), ContDiffAt ℝ ∞ Φ w := by
    filter_upwards [hι.eventually (run_smooth sX' (List.finRange k) 0)] with w hw
    exact ContDiffAt.comp w (f := ι) hw ι.contDiff.contDiffAt
  have dΦ : ∀ᶠ w in 𝓝 (0 : Coord k l), ∀ i, fderiv ℝ Φ w (Pi.single i 1, 0) = X' i (Φ w) := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [hι.eventually (run_smooth sX' (List.finRange k) 0), hι.eventually
      (run_deriv sX' 0 hb (List.finRange k) (List.nodup_finRange k) i (List.mem_finRange i))]
      with w h1 h2
    have h3 := ((h1.differentiableAt (by simp)).hasFDerivAt.comp w ι.hasFDerivAt).fderiv
    refine (DFunLike.congr_fun h3 _).trans (Eq.trans ?_ h2)
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
  have cΦ : ∀ᶠ w in 𝓝 (0 : Coord k l), Φ w ∈ G ∧ ∀ i, X' i (Φ w) = X i (Φ w) := by
    have h1 : Tendsto Φ (𝓝 0) (𝓝 0) := by
      have := sΦ.self_of_nhds.continuousAt.tendsto
      rwa [show Φ 0 = 0 from Φ0 0] at this
    have h2 : ∀ᶠ u in 𝓝 (0 : Coord k l), u ∈ G := hGo.mem_nhds h0G
    exact h1.eventually (h2.and eqX)
  obtain ⟨S, hS, hSo, h0S⟩ := eventually_nhds_iff.1 (sΦ.and (dΦ.and cΦ))
  -- its derivative at `0`
  have D0 : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ _ := by
    have h1 : ∀ i, fderiv ℝ Φ 0 (Pi.single i 1, 0) = (Pi.single i 1, 0) := by
      intro i
      obtain ⟨_, a, b, c⟩ := hS 0 h0S
      rw [a i, c i, show Φ 0 = 0 from Φ0 0]
      refine Prod.ext ((hG 0 h0G).2.2.2.1 i) ?_
      have h2 := (hG 0 h0G).2.2.1 i
      rw [hs0] at h2
      have h3 := d_e φ (hG 0 h0G).1 (X i 0)
      rw [hs0] at h3
      have h4 := (hA _).1 h2
      rwa [h3] at h4
    have h2 : ∀ z, fderiv ℝ Φ 0 (0, z) = (0, z) := by
      intro z
      have i₂ : HasFDerivAt (fun z : Fin l → ℝ => ((0 : Fin k → ℝ), z))
        (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin l → ℝ)) 0 :=
        (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin l → ℝ)).hasFDerivAt
      have a := HasFDerivAt.comp (0 : Fin l → ℝ) (f := fun z => ((0 : Fin k → ℝ), z))
        ((hS 0 h0S).1.differentiableAt (by simp)).hasFDerivAt i₂
      have b : (Φ ∘ fun z => ((0 : Fin k → ℝ), z)) = ContinuousLinearMap.inr ℝ _ _ :=
        funext Φ0
      rw [b] at a
      exact DFunLike.congr_fun
        (a.unique (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin l → ℝ)).hasFDerivAt) z
    refine ContinuousLinearMap.ext fun w => ?_
    have h3 : w = ∑ i, w.1 i • ((Pi.single i 1, 0) : Coord k l) + (0, w.2) := by
      rw [sum_single]; ext <;> simp
    conv_lhs => rw [h3]
    rw [map_add, map_sum, h2]
    simp only [map_smul, h1]
    exact h3.symm
  obtain ⟨Θ, hΘ, h0Θ, hΘS, hΘs⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (fun w hw => (hS w hw).1.contDiffWithinAt) hSo h0S (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    (e := ContinuousLinearEquiv.refl ℝ (Coord k l)) D0.symm
  let T : PartialDiffeomorph 𝓘(ℝ, Coord k l) 𝓘(ℝ, Coord k l) (Coord k l) (Coord k l) ∞ :=
    { toPartialEquiv := Θ.toPartialEquiv.symm
      open_source := Θ.open_target
      open_target := Θ.open_source
      contMDiffOn_toFun := hΘs.contMDiffOn
      contMDiffOn_invFun := by
        have : ContDiffOn ℝ ∞ Θ Θ.source := by
          rw [hΘ]; exact fun w hw => (hS w (hΘS hw)).1.contDiffWithinAt
        exact this.contMDiffOn }
  have hTs : ∀ w, T.symm w = Φ w := fun w => congrFun hΘ w
  let χ₀ : Chart I M (Coord k l) := φ.trans T
  have ht₀ : ∀ w, w ∈ Θ.source → w ∈ χ₀.target := fun w hw =>
    ⟨hw, by change T.symm w ∈ φ.target; rw [hTs]; exact (hG _ (hS w (hΘS hw)).2.2.1).1⟩
  -- a cube on which `Φ` is a diffeomorphism
  obtain ⟨r, hr, hrΘ⟩ := Metric.isOpen_iff.1 Θ.open_source 0 h0Θ
  have hcube : cube k l r = Metric.ball (0 : Coord k l) r := by
    ext u
    simp only [cube, mem_ofPred_eq, mem_ball_zero_iff, Prod.norm_def, max_lt_iff,
      pi_norm_lt_iff hr, Real.norm_eq_abs, abs_lt, mem_Ioo]
  have hco : IsOpen (cube k l r) := hcube ▸ Metric.isOpen_ball
  have hcS : cube k l r ⊆ Θ.source := hcube ▸ hrΘ
  let χ : Chart I M (Coord k l) := restr χ₀ hco
  have T0 : T 0 = 0 := by
    have h1 : Θ 0 = 0 := by rw [hΘ]; exact Φ0 0
    have := Θ.left_inv h0Θ
    rwa [h1] at this
  refine ⟨χ, (restr_source χ₀ hco).2 ⟨⟨hp, ?_⟩, ?_⟩, ⟨r, hr, restr_target χ₀ hco
    fun w hw => ht₀ w (hcS hw)⟩, fun q hq => ?_⟩
  · change φ p ∈ Θ.target
    rw [h0]
    have := Θ.map_source h0Θ
    rwa [show Θ 0 = 0 by rw [hΘ]; exact Φ0 0] at this
  · change T (φ p) ∈ cube k l r
    rw [h0, T0, hcube]; exact Metric.mem_ball_self hr
  · -- in this chart the field `X_i` is `∂_i`
    obtain ⟨hq₀, hqc⟩ := (restr_source χ₀ hco).1 hq
    have hu : χ q ∈ Θ.source := hcS hqc
    have hq2 : φ.symm (T.symm (χ q)) = q := left_inv χ₀ hq₀
    have hin : ∀ i, partialField χ i q ∈ D q := by
      intro i
      obtain ⟨_, a, b, c⟩ := hS _ (hΘS hu)
      have h1 : partialField χ i q = e φ (Φ (χ q)) (X i (Φ (χ q))) := by
        have h2 := e_trans φ T (u := χ q) hu
          (by rw [hTs]; exact (hG _ b).1) (Pi.single i 1, 0)
        have h3 : (T.symm : Coord k l → Coord k l) = Φ := funext hTs
        rw [h3, a i, c i] at h2
        exact h2
      have h4 := (hG _ b).2.2.1 i
      rw [hTs] at hq2
      rw [hq2] at h4
      rw [h1]; exact h4
    have hli : LinearIndependent ℝ (fun i => partialField χ i q) := by
      have h1 : LinearIndependent ℝ (fun i : Fin k => (Pi.single i (1 : ℝ) : Fin k → ℝ)) := by
        convert (Pi.basisFun ℝ (Fin k)).linearIndependent using 1
        ext i; simp
      have h2 := h1.map' (LinearMap.inl ℝ (Fin k → ℝ) (Fin l → ℝ))
        (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)
      exact h2.map' ((eEquiv χ (mem_target χ hq)).toLinearEquiv : Coord k l →ₗ[ℝ] E)
        (LinearEquiv.ker _)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hin i
    · rw [finrank_span_eq_card hli, hD.dim q, Fintype.card_fin]

/-- geo.manifolds.frobenius.proof. For a smooth field `D` of `k`-planes on a manifold of dimension
`k + l` the properties (a), (b) and (c) are equivalent, and in the charts of (b) the sets on which
the last `l` coordinates are constant are submanifolds as in (c). -/
theorem frobenius [I.Boundaryless] (hD : PlaneField I k D) (hm : Module.finrank ℝ E = k + l) :
    List.TFAE [Involutive D, HasFlatCharts k l D, HasLeaves k l D] ∧
      ∀ φ : Chart I M (Coord k l), Flat D φ → ∀ c : Fin l → ℝ,
        IsLeaf k l D {q ∈ φ.source | (φ q).2 = c} := by
  refine ⟨?_, fun φ hφ c => slice_leaf hφ c⟩
  tfae_have 2 → 3 := charts_leaves
  tfae_have 3 → 1 := leaves_involutive
  tfae_have 1 → 2 := involutive_charts hD hm
  tfae_finish

end Arche.Lessons.Manifolds.Frobenius
