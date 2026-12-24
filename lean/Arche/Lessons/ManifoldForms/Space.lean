import Arche.Lessons.ManifoldForms.Charts

/-! The spaces of forms and the derivative on them: Steps 1 and 2 of `geo.manifolds.forms.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open ContinuousAlternatingMap (constOfIsEmpty ofSubsingleton compContinuousLinearMap_apply)
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Space
open Wedge Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {k l : ℕ}

/-! ### The vector spaces of forms -/

lemma smooth_add {a b : M → Λ E k} (ha : Smooth I a) (hb : Smooth I b) : Smooth I (a + b) :=
  fun φ hφ x hx => (ha φ hφ x hx).add (hb φ hφ x hx)

lemma smooth_smul (c : ℝ) {a : M → Λ E k} (ha : Smooth I a) : Smooth I (c • a) :=
  fun φ hφ x hx => (ha φ hφ x hx).const_smul c

/-- The space `Ω^k(M)`. -/
def Ω (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (k : ℕ) :
    Submodule ℝ (M → Λ E k) where
  carrier := {w | Smooth I w}
  add_mem' := smooth_add
  zero_mem' := fun _ _ _ _ => contDiffWithinAt_const (c := (0 : Λ E k))
  smul_mem' := fun c _ => smooth_smul c

lemma mem_Ω {w : M → Λ E k} : w ∈ Ω I M k ↔ Smooth I w := Iff.rfl
lemma sm (a : Ω I M k) : Smooth I a.1 := mem_Ω.1 a.2

lemma read_wedge (φ : OpenPartialHomeomorph M H) (a : M → Λ E k) (b : M → Λ E l) (x : E) :
    read I φ (fun p => wedge (a p) (b p)) x = wedge (read I φ a x) (read I φ b x) :=
  word_wedge_comp _ _ _

/-- The product of forms, point by point. -/
def mul (a : Ω I M k) (b : Ω I M l) : Ω I M (k + l) :=
  ⟨fun p => wedge (a.1 p) (b.1 p), mem_Ω.2 fun φ hφ x hx => by
    rw [show read I φ (fun p => wedge (a.1 p) (b.1 p)) = _ from funext (read_wedge φ a.1 b.1)]
    exact ((wedgeL k l).contDiff.contDiffAt.comp_contDiffWithinAt x (sm a φ hφ x hx)).clm_apply
      (sm b φ hφ x hx)⟩

/-- A number as an alternating function of no vectors. -/
def num (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) : Λ E 0 :=
  constOfIsEmpty ℝ E (Fin 0) c

/-- A linear function as an alternating function of one vector. -/
def lin (ξ : E →L[ℝ] ℝ) : Λ E 1 := ofSubsingleton ℝ E ℝ (0 : Fin 1) ξ

/-- The forms of degree `0` are the smooth functions. -/
theorem smooth_num [IsManifold I ∞ M] {h : M → ℝ} :
    Smooth I (fun p => num E (h p)) ↔ ContMDiff I 𝓘(ℝ) ∞ h := by
  constructor
  · intro H' p
    have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
    have hp := mem_chart_source H p
    have h1 := smooth_apply (H' _ hφ _ (image_mem hp)) (contDiffWithinAt_const (c := fun _ => 0))
    have h2 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => h (((chartAt H p).extend I).symm x)) (range I)
        ((chartAt H p).extend I p) := contMDiffWithinAt_iff_contDiffWithinAt.2 h1
    have h3 := h2.comp p ((chartAt H p).contMDiffAt_extend hφ hp).contMDiffWithinAt
      (s := univ) (fun y _ => in_range)
    rw [contMDiffWithinAt_univ] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H p).open_source.mem_nhds hp] with q hq
    simp only [comp_apply]
    rw [leftInv hq]
  · intro hh φ hφ x hx
    obtain ⟨p, hp, rfl⟩ : ∃ p, p ∈ φ.source ∧ φ.extend I p = x := ⟨_, symm_mem hx, rightInv hx⟩
    refine smooth_values fun v => ?_
    have h1 : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ (φ.extend I).symm (range I) (φ.extend I p) :=
      (contMDiffOn_extend_symm hφ _ ⟨φ p, φ.map_source hp, rfl⟩).mono_of_mem_nhdsWithin
        (φ.extend_image_target_mem_nhds hp)
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 ((hh _).comp_contMDiffWithinAt _ h1)

/-- A smooth function as a form. -/
def fn [IsManifold I ∞ M] (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) : Ω I M 0 :=
  ⟨fun p => num E (h p), mem_Ω.2 (smooth_num.2 hh)⟩

/-- The derivative of a function, as a linear function on the model space. -/
def grad (I : ModelWithCorners ℝ E H) (h : M → ℝ) (p : M) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) h p

variable [IsManifold I ∞ M]

lemma d_add {a b : M → Λ E k} (ha : Smooth I a) (hb : Smooth I b) : d I (a + b) = d I a + d I b := by
  funext p
  have hx := image_mem (I := I) (mem_chart_source H p)
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  exact congrArg (fun a : Λ E (k + 1) => a.compContinuousLinearMap (dc I (chartAt H p) p))
    (extDerivWithin_add (I.uniqueDiffOn _ in_range) ((ha _ hφ _ hx).differentiableWithinAt (by simp))
      ((hb _ hφ _ hx).differentiableWithinAt (by simp)))

lemma d_smul (c : ℝ) {a : M → Λ E k} : d I (c • a) = c • d I a := by
  funext p
  exact congrArg (fun a : Λ E (k + 1) => a.compContinuousLinearMap (dc I (chartAt H p) p))
    (extDerivWithin_smul c (read I (chartAt H p) a) (I.uniqueDiffOn _ in_range))

/-- The derivative as a linear map. -/
def dL (k : ℕ) : Ω I M k →ₗ[ℝ] Ω I M (k + 1) where
  toFun a := ⟨d I a.1, mem_Ω.2 (d_smooth (sm a))⟩
  map_add' a b := Subtype.ext (d_add (sm a) (sm b))
  map_smul' c _ := Subtype.ext (d_smul c)

/-- The property that defines `d`: in each chart it is the derivative on open sets. -/
def InCharts (d : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1)) : Prop :=
  ∀ φ ∈ maximalAtlas I ∞ M, ∀ k (w : Ω I M k), ∀ x ∈ (φ.extend I).target,
    read I φ (d k w).1 x = extDerivWithin (read I φ w.1) (range I) x

/-- Step 1, part (a). -/
theorem partA : ∃! d : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1), InCharts d := by
  refine ⟨dL, fun φ hφ k w x hx => read_d hφ (sm w) hx, fun d' h => ?_⟩
  funext k
  refine LinearMap.ext fun w => Subtype.ext (ext_read (I := I) fun φ hφ x hx => ?_)
  rw [h φ hφ k w x hx]
  exact (read_d hφ (sm w) hx).symm

/-! ### Step 2, part (b) -/

/-- The derivative of a function. -/
theorem d_fn (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (p : M) :
    (dL 0 (fn h hh)).1 p = lin (grad I h p) := by
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  have e1 : read I (chartAt H p) (fn (I := I) h hh).1 =
      fun x => constOfIsEmpty ℝ E (Fin 0) (h (((chartAt H p).extend I).symm x)) := by
    funext x; ext v; rfl
  change (extDerivWithin _ _ _).compContinuousLinearMap _ = _
  rw [e1, extDerivWithin_constOfIsEmpty _ (I.uniqueDiffOn _ in_range)]
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) ((chartAt H p).extend I p) := I.uniqueMDiffOn _ in_range
  have h1 := mfderiv_comp_mfderivWithin_of_eq ((hh p).mdifferentiableAt (by simp))
    (mdifferentiableWithinAt_extend_symm (one_atlas hφ) (image_mem hp)) hu (leftInv hp)
  have h2 : fderivWithin ℝ (fun x => h (((chartAt H p).extend I).symm x)) (range I)
      ((chartAt H p).extend I p) = (grad I h p).comp (ic I (chartAt H p) ((chartAt H p).extend I p)) := by
    have h3 : (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ) (h ∘ ((chartAt H p).extend I).symm) (range I)
        ((chartAt H p).extend I p) : E →L[ℝ] ℝ) = fderivWithin ℝ (h ∘ ((chartAt H p).extend I).symm)
          (range I) ((chartAt H p).extend I p) := mfderivWithin_eq_fderivWithin
    exact h3.symm.trans h1
  ext v
  change fderivWithin ℝ (fun x => h (((chartAt H p).extend I).symm x)) (range I)
    ((chartAt H p).extend I p) (dc I (chartAt H p) p (v 0)) = grad I h p (v 0)
  rw [h2]
  exact congrArg (grad I h p) (DFunLike.congr_fun (ic_dc hφ hp) (v 0))

lemma comp_cast {p q : ℕ} (h : p = q) (a : Λ E p) (A : F →L[ℝ] E) :
    (castΛ h a).compContinuousLinearMap A = castΛ h (a.compContinuousLinearMap A) := by subst h; rfl

/-- The product rule. -/
theorem d_mul (a : Ω I M k) (b : Ω I M l) (p : M) : (dL (k + l) (mul a b)).1 p =
    castΛ (deg k l) (wedge ((dL k a).1 p) (b.1 p)) +
      (-1 : ℝ) ^ k • wedge (l := l + 1) (a.1 p) ((dL l b).1 p) := by
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  have hx := image_mem (I := I) hp
  change (extDerivWithin (read I _ fun p => wedge (a.1 p) (b.1 p)) _ _).compContinuousLinearMap _ = _
  rw [show read I (chartAt H p) (fun p => wedge (a.1 p) (b.1 p)) = _ from
    funext (read_wedge _ a.1 b.1), leibniz ((sm a _ hφ _ hx).differentiableWithinAt (by simp))
      ((sm b _ hφ _ hx).differentiableWithinAt (by simp)) (I.uniqueDiffOn _ in_range)]
  change (castΛ _ _).compContinuousLinearMap _ +
    (-1 : ℝ) ^ k • (wedge (l := l + 1) _ _).compContinuousLinearMap _ = _
  rw [comp_cast, word_wedge_comp, word_wedge_comp, read_back hφ hp, read_back hφ hp]
  rfl

theorem d_d (a : Ω I M k) : dL (k + 1) (dL k a) = 0 := by
  refine Subtype.ext (funext fun p => ?_)
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  change (extDerivWithin (read I _ (d I a.1)) _ _).compContinuousLinearMap _ = 0
  rw [(read_d_near hφ (sm a) hp).extDerivWithin_eq_of_mem in_range,
    extDerivWithin_extDerivWithin_apply (sm a _ hφ _ (image_mem hp)) (by simp) I.uniqueDiffOn
      (I.range_subset_closure_interior in_range) in_range]
  rfl

/-- The pullback as a map of forms. -/
def pb (f : N → M) (hf : ContMDiff J I ∞ f) (a : Ω I M k) : Ω J N k := ⟨pull J I f a.1, mem_Ω.2 (pull_smooth hf (sm a))⟩

theorem d_pb [IsManifold J ∞ N] (f : N → M) (hf : ContMDiff J I ∞ f) (a : Ω I M k) :
    dL k (pb f hf a) = pb f hf (dL k a) :=
  Subtype.ext (funext fun p => dAt_pull hf (chart_mem_maximalAtlas p) (chart_mem_maximalAtlas (f p))
    (mem_chart_source _ p) (mem_chart_source _ (f p)) (sm a))

end Arche.Lessons.ManifoldForms.Space
