import Arche.Lessons.ManifoldForms.Space

/-! The derivative of a form of degree one on two vector fields: Step 4 of `geo.manifolds.forms.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open ContinuousAlternatingMap (constOfIsEmpty ofSubsingleton compContinuousLinearMap_apply)
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Fields
open Wedge Charts Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {k l : ℕ}

variable [IsManifold I ∞ M]

/-! ### Step 4, part (d) -/

lemma upd (v : E) : Function.update (0 : Fin 1 → E) 0 v = fun _ => v := by
  funext i; rw [Subsingleton.elim i 0, Function.update_self]

/-- The value of a form of degree `1`, linear in the form and in the vector. -/
def evalB : Λ E 1 →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun a => LinearMap.toContinuousLinearMap
      { toFun := fun v => a fun _ => v
        map_add' := fun u v => by
          have h := a.map_update_add 0 0 u v
          rwa [upd, upd, upd] at h
        map_smul' := fun c v => by
          have h := a.map_update_smul 0 0 c v
          rwa [upd, upd] at h }
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma evalB_apply (a : Λ E 1) (v : E) : evalB a v = a fun _ => v := rfl

/-- The product rule for `x ↦ a(x)(V(x))`. -/
lemma field_rule {a : E → Λ E 1} {V : E → E} {s : Set E} {x : E} (ha : DifferentiableWithinAt ℝ a s x)
    (hV : DifferentiableWithinAt ℝ V s x) (hs : UniqueDiffWithinAt ℝ s x) (u : E) :
    fderivWithin ℝ (fun y => a y fun _ => V y) s x u =
      evalB (fderivWithin ℝ a s x u) (V x) + evalB (a x) (fderivWithin ℝ V s x u) := by
  have h := ((evalB.hasFDerivAt.comp_hasFDerivWithinAt x ha.hasFDerivWithinAt).clm_apply
    hV.hasFDerivWithinAt).fderivWithin hs
  have h' : fderivWithin ℝ (fun y => a y fun _ => V y) s x = _ := h
  rw [h', add_comm]
  rfl

/-- The derivative of a form of degree `1` on an open set. -/
lemma flat_two (a : E → Λ E 1) (s : Set E) (x u v : E) : extDerivWithin a s x ![u, v] =
    evalB (fderivWithin ℝ a s x u) v - evalB (fderivWithin ℝ a s x v) u := by
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth ![u, v] = fun _ => v := by funext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth ![u, v] = fun _ => u := by funext i; fin_cases i; rfl
  rw [h0, h1, evalB_apply, evalB_apply]
  simp [sub_eq_add_neg]

/-- A smooth vector field. -/
def SmoothField (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (X : (p : M) → TangentSpace I p) : Prop :=
  ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I M)

/-- A field in the chart at `p`. -/
def fieldIn (p : M) (X : (p : M) → TangentSpace I p) : E → E :=
  VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm X (range I)

lemma field_diff {X : (p : M) → TangentSpace I p} (hX : SmoothField I X) (p : M) :
    DifferentiableWithinAt ℝ (fieldIn p X) (range I) (extChartAt I p p) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := by simp; exact .of_le (n := ∞) (by simp)
  have h := MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_vectorField (s := univ)
    ((hX p).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rwa [preimage_univ, univ_inter] at h

lemma ic_field {p : M} (X : (p : M) → TangentSpace I p) {x : E}
    (hx : x ∈ ((chartAt H p).extend I).target) :
    ic I (chartAt H p) x (fieldIn p X x) = X (((chartAt H p).extend I).symm x) := by
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  exact ((isInvertible_mfderivWithin_extend_symm (one_atlas hφ) hx).inverse_apply_eq.1 rfl).symm

lemma dc_field (p : M) (X : (p : M) → TangentSpace I p) :
    dc I (chartAt H p) p (X p) = fieldIn p X (extChartAt I p p) := by
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  have h := ic_field (I := I) (p := p) X (image_mem hp)
  let X' : M → E := X
  have h' : ic I (chartAt H p) ((chartAt H p).extend I p) (fieldIn p X ((chartAt H p).extend I p)) =
    X' (((chartAt H p).extend I).symm ((chartAt H p).extend I p)) := h
  rw [leftInv hp] at h'
  change dc I (chartAt H p) p (X' p) = _
  rw [← h']
  exact DFunLike.congr_fun (dc_ic hφ hp) _

/-- The derivative of `ω(Y)` in the direction of a vector, in a chart. -/
lemma along (w : Ω I M 1) {Y : (p : M) → TangentSpace I p} (hY : SmoothField I Y) (p : M) (v : E) :
    grad I (fun q => w.1 q fun _ => Y q) p v =
      fderivWithin ℝ (fun x => read I (chartAt H p) w.1 x fun _ => fieldIn p Y x) (range I)
        (extChartAt I p p) (dc I (chartAt H p) p v) := by
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  let G : E → ℝ := fun x => read I (chartAt H p) w.1 x fun _ => fieldIn p Y x
  have e1 : (fun q => w.1 q fun _ => Y q) =ᶠ[𝓝 p] G ∘ (chartAt H p).extend I := by
    filter_upwards [(chartAt H p).open_source.mem_nhds hp] with q hq
    let Y' : M → E := Y
    change _ = w.1 (((chartAt H p).extend I).symm ((chartAt H p).extend I q)) fun _ =>
      ic I (chartAt H p) ((chartAt H p).extend I q) (fieldIn p Y ((chartAt H p).extend I q))
    have h : ic I (chartAt H p) ((chartAt H p).extend I q) (fieldIn p Y ((chartAt H p).extend I q)) =
      Y' (((chartAt H p).extend I).symm ((chartAt H p).extend I q)) := ic_field Y (image_mem hq)
    rw [h, leftInv hq]
  have hG : DifferentiableWithinAt ℝ G (range I) ((chartAt H p).extend I p) :=
    (evalB.differentiableAt.comp_differentiableWithinAt _
      ((sm w _ hφ _ (image_mem hp)).differentiableWithinAt (by simp))).clm_apply (field_diff hY p)
  have e2 := mfderivWithin_comp (s := univ) p hG.mdifferentiableWithinAt
    ((chartAt H p).mdifferentiableAt_extend (one_atlas hφ) hp).mdifferentiableWithinAt
    (fun q _ => in_range) (uniqueMDiffWithinAt_univ I)
  rw [mfderivWithin_univ, mfderivWithin_univ] at e2
  have e3 : (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ) G (range I) ((chartAt H p).extend I p) : E →L[ℝ] ℝ) =
    fderivWithin ℝ G (range I) ((chartAt H p).extend I p) := mfderivWithin_eq_fderivWithin
  unfold grad
  rw [e1.mfderiv_eq]
  refine (DFunLike.congr_fun e2 v).trans ?_
  exact DFunLike.congr_fun e3 _

/-- Step 4, part (d). -/
theorem partD (w : Ω I M 1) {X Y : (p : M) → TangentSpace I p} (hX : SmoothField I X)
    (hY : SmoothField I Y) (p : M) :
    (dL 1 w).1 p ![(X p : E), (Y p : E)] =
      grad I (fun q => w.1 q fun _ => Y q) p (X p) - grad I (fun q => w.1 q fun _ => X q) p (Y p) -
        w.1 p fun _ => VectorField.mlieBracket I X Y p := by
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  have hu := I.uniqueDiffOn _ (in_range (φ := chartAt H p) (p := p))
  let a := read I (chartAt H p) w.1
  have ha : DifferentiableWithinAt ℝ a (range I) (extChartAt I p p) :=
    (sm w _ hφ _ (image_mem hp)).differentiableWithinAt (by simp)
  have e0 : (dL 1 w).1 p ![(X p : E), (Y p : E)] = extDerivWithin a (range I) (extChartAt I p p)
      ![fieldIn p X (extChartAt I p p), fieldIn p Y (extChartAt I p p)] := by
    rw [← dc_field, ← dc_field]
    change extDerivWithin a (range I) (extChartAt I p p) (_ ∘ _) = _
    congr 1
    funext i; fin_cases i <;> rfl
  have e1 : (w.1 p fun _ => VectorField.mlieBracket I X Y p) = evalB (a (extChartAt I p p))
      (VectorField.lieBracketWithin ℝ (fieldIn p X) (fieldIn p Y) (range I) (extChartAt I p p)) := by
    have h : dc I (chartAt H p) p (VectorField.mlieBracket I X Y p) =
        VectorField.lieBracketWithin ℝ (fieldIn p X) (fieldIn p Y) (range I) (extChartAt I p p) := by
      have h1 : VectorField.mlieBracket I X Y p = (dc I (chartAt H p) p).inverse
          (VectorField.lieBracketWithin ℝ (fieldIn p X) (fieldIn p Y)
            ((extChartAt I p).symm ⁻¹' univ ∩ range I) (extChartAt I p p)) := rfl
      rw [preimage_univ, univ_inter] at h1
      exact ((isInvertible_mfderiv_extend (one_atlas hφ) hp).inverse_apply_eq.1 h1.symm).symm
    rw [← h, ← read_back hφ hp w.1]
    rfl
  refine e0.trans (Eq.trans ?_ (congrArg₂ (· - ·) (congrArg₂ (· - ·) (along w hY p (X p))
    (along w hX p (Y p))) e1).symm)
  rw [dc_field, dc_field, flat_two]
  change _ = fderivWithin ℝ (fun x => a x fun _ => fieldIn p Y x) _ _ _ -
    fderivWithin ℝ (fun x => a x fun _ => fieldIn p X x) _ _ _ - _
  rw [field_rule ha (field_diff hY p) hu, field_rule ha (field_diff hX p) hu,
    VectorField.lieBracketWithin, map_sub]
  ring

end Arche.Lessons.ManifoldForms.Fields
