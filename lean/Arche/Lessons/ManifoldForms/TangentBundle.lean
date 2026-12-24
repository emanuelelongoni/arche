import Arche.Lessons.ManifoldForms.Total
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The tangent bundle and the cotangent bundle of a manifold of dimension `m`
(`geo.manifolds.tangent-bundle.proof`). The general part of Step 2 is in `Total.lean`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.VectorBundles.Shared (Pt Frame)
namespace Arche.Lessons.ManifoldForms.TangentBundle
open Total

variable {m n l : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E m) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (E l) P]

/-- The set `TM` of all pairs `(p, v)`. It has no topology yet. -/
abbrev TM (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E m) M] :=
  Pt fun p : M => TangentSpace 𝓘(ℝ, E m) p

/-- The set `T^*M` of all pairs `(p, α)`. -/
abbrev TS (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E m) M] :=
  Pt fun p : M => TangentSpace 𝓘(ℝ, E m) p →L[ℝ] ℝ

lemma md (φ : Ch m M) : φ.1.MDifferentiable 𝓘(ℝ, E m) 𝓘(ℝ, E m) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas φ.2).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas φ.2).mdifferentiableOn (by simp)⟩

/-- `Dφ(p)`. -/
def D (φ : Ch m M) (p : M) (hp : p ∈ φ.1.source) : TangentSpace 𝓘(ℝ, E m) p ≃L[ℝ] E m :=
  (md φ).mfderiv hp

lemma D_apply (φ : Ch m M) {p : M} (hp : p ∈ φ.1.source) (v : TangentSpace 𝓘(ℝ, E m) p) :
    D φ p hp v = mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 p v := rfl

/-- The change `g = ψ ∘ φ⁻¹`. -/
def g (φ ψ : Ch m M) : E m → E m := ψ.1 ∘ φ.1.symm

lemma overlap (φ ψ : Ch m M) : IsOpen (φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) :=
  φ.1.isOpen_inter_preimage_symm ψ.1.open_source

lemma g_smooth (φ ψ : Ch m M) : ContDiffOn ℝ ∞ (g φ ψ) (φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (contMDiffOn_of_mem_maximalAtlas ψ.2).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas φ.2).mono inter_subset_left) fun x hx => hx.2

lemma mem_overlap (φ ψ : Ch m M) {p : M} (hp : p ∈ φ.1.source) (hq : p ∈ ψ.1.source) :
    φ.1 p ∈ φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source :=
  ⟨φ.1.map_source hp, by rw [mem_preimage, φ.1.left_inv hp]; exact hq⟩

lemma fderiv_g_smooth (φ ψ : Ch m M) :
    ContDiffOn ℝ ∞ (fderiv ℝ (g φ ψ)) (φ.1.target ∩ φ.1.symm ⁻¹' ψ.1.source) :=
  (g_smooth φ ψ).fderiv_of_isOpen (overlap φ ψ) (by simp)

/-- Step 1: the chain rule, `Dψ(p) (Dφ(p))⁻¹ = Dg(φ(p))`. -/
lemma D_change (φ ψ : Ch m M) {p : M} (hp : p ∈ φ.1.source) (hq : p ∈ ψ.1.source) (v : E m) :
    D ψ p hq ((D φ p hp).symm v) = fderiv ℝ (g φ ψ) (φ.1 p) v := by
  obtain ⟨u, rfl⟩ := (D φ p hp).surjective v
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hg : MDifferentiableAt 𝓘(ℝ, E m) 𝓘(ℝ, E m) (g φ ψ) (φ.1 p) :=
    (((g_smooth φ ψ).contDiffAt ((overlap φ ψ).mem_nhds (mem_overlap φ ψ hp hq))).differentiableAt
      (by simp)).mdifferentiableAt
  have h := mfderiv_comp_apply p hg ((md φ).mdifferentiableAt hp) u
  have e : (g φ ψ ∘ φ.1) =ᶠ[𝓝 p] ψ.1 := by
    filter_upwards [φ.1.open_source.mem_nhds hp] with q hq
    exact congrArg ψ.1 (φ.1.left_inv hq)
  rw [e.mfderiv_eq] at h
  refine h.trans ?_
  have e2 : (mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) (g φ ψ) (φ.1 p) : E m →L[ℝ] E m) =
    fderiv ℝ (g φ ψ) (φ.1 p) := mfderiv_eq_fderiv
  exact DFunLike.congr_fun e2 _

/-- The coordinates on tangent vectors. -/
def cT (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E m) M] :
    Coords m fun p : M => TangentSpace 𝓘(ℝ, E m) p where
  L φ p hp := (D φ p hp).toLinearEquiv
  change φ ψ := ⟨fderiv ℝ (g φ ψ), fderiv_g_smooth φ ψ, fun _ hp hq v => D_change φ ψ hp hq v⟩

/-- The vector `∂_i` at `p` that belongs to the chart `φ`. -/
def partial' (φ : Ch m M) (p : M) (hp : p ∈ φ.1.source) (i : Fin m) : TangentSpace 𝓘(ℝ, E m) p :=
  (D φ p hp).symm (EuclideanSpace.single i 1)

lemma sum_single (x : E m) : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  have := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x
  simpa using this.symm

lemma sum_partial (φ : Ch m M) {p : M} (hp : p ∈ φ.1.source) (v : TangentSpace 𝓘(ℝ, E m) p) :
    v = ∑ i, (D φ p hp v) i • partial' φ p hp i := by
  conv_lhs => rw [← (D φ p hp).symm_apply_apply v, sum_single (D φ p hp v), map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- The coordinates `y_i = α(∂_i)` of a linear function. -/
def coordS (φ : Ch m M) (p : M) (hp : p ∈ φ.1.source) :
    (TangentSpace 𝓘(ℝ, E m) p →L[ℝ] ℝ) ≃ₗ[ℝ] E m where
  toFun α := WithLp.toLp 2 fun i => α (partial' φ p hp i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ((innerSL ℝ y : E m →L[ℝ] ℝ)).comp (D φ p hp : TangentSpace 𝓘(ℝ, E m) p →L[ℝ] E m)
  left_inv α := by
    ext v
    conv_rhs => rw [sum_partial φ hp v, map_sum]
    change inner ℝ (WithLp.toLp 2 _) (D φ p hp v) = _
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => (map_smul α _ _).symm
  right_inv y := by
    ext i
    change inner ℝ y (D φ p hp ((D φ p hp).symm (EuclideanSpace.single i 1))) = y i
    rw [ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_single_right]
    simp

/-- `(A⁻¹)ᵀ`, as a function of the linear map `A`. -/
def invT (A : E m →L[ℝ] E m) : E m →L[ℝ] E m := ContinuousLinearMap.adjoint A.inverse

lemma coordS_change (φ ψ : Ch m M) {p : M} (hp : p ∈ φ.1.source) (hq : p ∈ ψ.1.source) (y : E m) :
    coordS ψ p hq ((coordS φ p hp).symm y) = invT (fderiv ℝ (g φ ψ) (φ.1 p)) y := by
  let A : E m ≃L[ℝ] E m := (D φ p hp).symm.trans (D ψ p hq)
  have hA : fderiv ℝ (g φ ψ) (φ.1 p) = A := by
    ext1 v; exact (D_change φ ψ hp hq v).symm
  unfold invT
  rw [hA, ContinuousLinearMap.inverse_equiv]
  ext i
  change inner ℝ y (D φ p hp ((D ψ p hq).symm (EuclideanSpace.single i 1))) = _
  have h := ContinuousLinearMap.adjoint_inner_left (A.symm : E m →L[ℝ] E m)
    (EuclideanSpace.single i (1 : ℝ)) y
  rw [EuclideanSpace.inner_single_right] at h
  simp only [one_mul, conj_trivial] at h
  exact h.symm

/-- The coordinates on linear functions. -/
def cS (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E m) M] :
    Coords m fun p : M => TangentSpace 𝓘(ℝ, E m) p →L[ℝ] ℝ where
  L := coordS
  change φ ψ := ⟨fun x => invT (fderiv ℝ (g φ ψ) x), by
    intro x hx
    have hp := φ.1.map_target hx.1
    let A : E m ≃L[ℝ] E m := (D φ _ hp).symm.trans (D ψ _ hx.2)
    have hA : fderiv ℝ (g φ ψ) x = A := by
      ext1 v; have := D_change φ ψ hp hx.2 v; rw [φ.1.right_inv hx.1] at this; exact this.symm
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E m →L[ℝ] E m) → _)
      (fderiv ℝ (g φ ψ) x) := by rw [hA]; exact contDiffAt_map_inverse A
    have h2 : ContDiff ℝ ∞ (ContinuousLinearMap.adjoint : (E m →L[ℝ] E m) → (E m →L[ℝ] E m)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E m) (F := E m)).toContinuousLinearEquiv.contDiff
    exact h2.contDiffAt.comp_contDiffWithinAt x
      (h1.comp_contDiffWithinAt x (fderiv_g_smooth φ ψ x hx)), fun _ hp hq y => coordS_change φ ψ hp hq y⟩

variable [IsManifold 𝓘(ℝ, E m) ∞ M] [IsManifold 𝓘(ℝ, E n) ∞ N] [IsManifold 𝓘(ℝ, E l) ∞ P]

/-- `Tf`. -/
def Tmap (m n : ℕ) {M N : Type*} [TopologicalSpace M] [ChartedSpace (E m) M] [TopologicalSpace N]
    [ChartedSpace (E n) N] (f : M → N) (e : TM m M) : TM n N :=
  ⟨f e.base, mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E n) f e.base e.vec⟩

/-- A function between total spaces is smooth. -/
abbrev Smooth {Fib : M → Type*} [∀ p, AddCommGroup (Fib p)] [∀ p, Module ℝ (Fib p)]
    {Fib' : N → Type*} [∀ p, AddCommGroup (Fib' p)] [∀ p, Module ℝ (Fib' p)]
    (c : Coords m Fib) (c' : Coords n Fib') (F : Pt Fib → Pt Fib') : Prop :=
  letI := c.top; letI := c.charted; letI := c'.top; letI := c'.charted
  ContMDiff 𝓘(ℝ, E m × E m) 𝓘(ℝ, E n × E n) ∞ F

/-- Step 3: in charts `Tf` is `(x, v) ↦ (F(x), DF(x)v)`. -/
theorem Tmap_smooth {f : M → N} (hf : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f) :
    Smooth (cT m M) (cT n N) (Tmap m n f) := by
  let _ := (cT m M).top; let _ := (cT m M).charted
  intro e
  let φ : Ch m M := Coords.at' e.base
  let ψ : Ch n N := Coords.at' (f e.base)
  have hp : e.base ∈ φ.1.source := Coords.mem_at' (m := m) e.base
  have hq : f e.base ∈ ψ.1.source := Coords.mem_at' (m := n) (f e.base)
  let F : E m → E n := ψ.1 ∘ f ∘ φ.1.symm
  let S : Set M := φ.1.source ∩ f ⁻¹' ψ.1.source
  have hS : IsOpen S := φ.1.open_source.inter (ψ.1.open_source.preimage hf.continuous)
  have cF (p : M) (hp : p ∈ S) : ContDiffAt ℝ ∞ F (φ.1 p) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have e1 := φ.1.left_inv hp.1
    refine ContMDiffAt.comp (φ.1 p) (g := ψ.1) (f := f ∘ φ.1.symm) ?_ ((hf _).comp (φ.1 p)
      (contMDiffAt_symm_of_mem_maximalAtlas φ.2 (φ.1.map_source hp.1)))
    rw [comp_apply, e1]
    exact contMDiffAt_of_mem_maximalAtlas ψ.2 hp.2
  have dF (p : M) (hp : p ∈ S) (v : TangentSpace 𝓘(ℝ, E m) p) :
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) ψ.1 (f p) (mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E n) f p v) : E n) =
        fderiv ℝ F (φ.1 p) (D φ p hp.1 v) := by
    have h1 := mfderiv_comp_apply p ((md ψ).mdifferentiableAt hp.2)
      ((hf p).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply p (((cF p hp).differentiableAt (by simp)).mdifferentiableAt)
      ((md φ).mdifferentiableAt hp.1) v
    have e1 : (F ∘ φ.1) =ᶠ[𝓝 p] ψ.1 ∘ f := by
      filter_upwards [φ.1.open_source.mem_nhds hp.1] with q hq
      exact congrArg (ψ.1 ∘ f) (φ.1.left_inv hq)
    rw [e1.mfderiv_eq] at h2
    refine h1.symm.trans (h2.trans ?_)
    have e2 : (mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E n) F (φ.1 p) : E m →L[ℝ] E n) =
      fderiv ℝ F (φ.1 p) := mfderiv_eq_fderiv
    exact DFunLike.congr_fun e2 _
  refine (cT n N).smooth_into ψ hq ((hf _).comp e ((cT m M).base_smooth e)) ?_
  have h3 : ContDiffAt ℝ ∞ (fun y : E m × E m => fderiv ℝ F y.1 y.2) ((cT m M).homeo φ e) :=
    (((cF _ ⟨hp, hq⟩).fderiv_right (m := ∞) (by simp)).comp ((cT m M).homeo φ e)
      contDiffAt_fst).clm_apply contDiffAt_snd
  refine (h3.contMDiffAt.comp e (((cT m M).homeo_smooth φ).contMDiffAt
    (((cT m M).homeo φ).open_source.mem_nhds hp))).congr_of_eventuallyEq ?_
  filter_upwards [(hS.preimage (cT m M).cont_base).mem_nhds ⟨hp, hq⟩] with e' he'
  rw [comp_apply]
  change ((cT n N).chart ψ ⟨f e'.base, _⟩).2 = fderiv ℝ F ((cT m M).chart φ ⟨e'.base, e'.vec⟩).1
    ((cT m M).chart φ ⟨e'.base, e'.vec⟩).2
  rw [Coords.chart_apply _ ψ he'.2, Coords.chart_apply _ φ he'.1]
  exact dF e'.base he' e'.vec

theorem Tmap_comp {f : M → N} {h : N → P} (hf : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f)
    (hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E l) ∞ h) : Tmap m l (h ∘ f) = Tmap n l h ∘ Tmap m n f := by
  funext e
  refine congrArg (Pt.mk (h (f e.base))) ?_
  exact mfderiv_comp_apply e.base ((hh _).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp)) e.vec

theorem Tmap_id : Tmap m m (id : M → M) = id := by
  funext e
  refine congrArg (Pt.mk e.base) ?_
  rw [mfderiv_id]; rfl

/-- The components of a field in a chart. -/
def comps (φ : Ch m M) (X : (p : M) → TangentSpace 𝓘(ℝ, E m) p) (x : E m) : E m :=
  mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 (φ.1.symm x) (X (φ.1.symm x))

theorem fields (X : (p : M) → TangentSpace 𝓘(ℝ, E m) p) :
    (letI := (cT m M).top; letI := (cT m M).charted
      ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m × E m) ∞ (fun p => (⟨p, X p⟩ : TM m M))) ↔
      ∀ (φ : Ch m M) (i : Fin m), ContDiffOn ℝ ∞ (fun x => comps φ X x i) φ.1.target := by
  rw [(cT m M).section_iff X]
  refine forall_congr' fun φ => ?_
  rw [contDiffOn_congr (f := comps φ X) fun x hx => by
    rw [Coords.chart_apply _ φ (φ.1.map_target hx)]; rfl]
  exact contDiffOn_euclidean

/-- `p ↦ (p, Df(p))` is smooth: its components in a chart are the partial derivatives. -/
theorem df_smooth {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ) ∞ f) :
    letI := (cS m M).top; letI := (cS m M).charted
    ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m × E m) ∞
      (fun p => (⟨p, mfderiv 𝓘(ℝ, E m) 𝓘(ℝ) f p⟩ : TS m M)) := by
  refine ((cS m M).section_iff fun p => mfderiv 𝓘(ℝ, E m) 𝓘(ℝ) f p).2 fun φ => ?_
  let F : E m → ℝ := f ∘ φ.1.symm
  have cF : ContDiffOn ℝ ∞ F φ.1.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas φ.2)
  have h : ContDiffOn ℝ ∞ (fun x => WithLp.toLp 2 fun i => fderiv ℝ F x (EuclideanSpace.single i 1) : E m → E m)
      φ.1.target := contDiffOn_euclidean.2 fun i =>
    (cF.fderiv_of_isOpen φ.1.open_target (by simp)).clm_apply contDiffOn_const
  refine h.congr fun x hx => ?_
  have hp := φ.1.map_target hx
  refine (congrArg Prod.snd (Coords.chart_apply (cS m M) φ hp
    (mfderiv 𝓘(ℝ, E m) 𝓘(ℝ) f (φ.1.symm x) : TangentSpace 𝓘(ℝ, E m) (φ.1.symm x) →L[ℝ] ℝ))).trans ?_
  ext i
  change mfderiv 𝓘(ℝ, E m) 𝓘(ℝ) f (φ.1.symm x) (partial' φ _ hp i) = fderiv ℝ F x _
  have dx : DifferentiableAt ℝ F (φ.1 (φ.1.symm x)) := by
    rw [φ.1.right_inv hx]
    exact (cF.contDiffAt (φ.1.open_target.mem_nhds hx)).differentiableAt (by simp)
  have h2 := mfderiv_comp_apply (φ.1.symm x) dx.mdifferentiableAt ((md φ).mdifferentiableAt hp)
    (partial' φ _ hp i)
  have e1 : (F ∘ φ.1) =ᶠ[𝓝 (φ.1.symm x)] f := by
    filter_upwards [φ.1.open_source.mem_nhds hp] with q hq
    exact congrArg f (φ.1.left_inv hq)
  rw [e1.mfderiv_eq] at h2
  refine h2.trans ?_
  have e2 : (mfderiv 𝓘(ℝ, E m) 𝓘(ℝ) F (φ.1 (φ.1.symm x)) : E m →L[ℝ] ℝ) =
    fderiv ℝ F (φ.1 (φ.1.symm x)) := mfderiv_eq_fderiv
  refine (DFunLike.congr_fun e2 _).trans ?_
  rw [φ.1.right_inv hx]
  exact congrArg (fderiv ℝ F x) ((D φ _ hp).apply_symm_apply _)

/-- The form `λ(ξ) = α(Dπ ξ)` on `T^*M`. The definition uses no chart. -/
def lam (e : TS m M) (ξ : E m × E m) : ℝ :=
  letI := (cS m M).top; letI := (cS m M).charted
  e.vec (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Pt.base : TS m M → M) e ξ)

/-- Step 4: `λ = ∑ y_i dq_i` in each chart. -/
theorem lam_eq (φ : Ch m M) (e : TS m M) (he : e.base ∈ φ.1.source) (ξ : E m × E m) :
    letI := (cS m M).top; letI := (cS m M).charted
    lam e ξ = ∑ i, ((cS m M).homeo φ e).2 i *
      (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) ((cS m M).homeo φ) e ξ : E m × E m).1 i := by
  let _ := (cS m M).top; let _ := (cS m M).charted
  unfold lam
  rw [sum_partial φ he (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Pt.base : TS m M → M) e ξ), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((cS m M).homeo φ e).2 i = e.vec (partial' φ e.base he i) := by
    change ((cS m M).chart φ ⟨e.base, e.vec⟩).2 i = _
    rw [Coords.chart_apply _ φ he]; rfl
  have h2 := congrArg (fun x : E m => x i) ((cS m M).base_deriv φ e he ξ)
  rw [h1, ← h2, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- What part (a) says about `TM` and about `T^*M`: with the topology and the atlas of all `Tφ` the
total space is a manifold with a countable base in which the `Tφ` are charts, no other topology and
no other maximal atlas has this property, `π` is a smooth submersion, and there are frames. -/
def PartA {Fib : M → Type*} [∀ p, AddCommGroup (Fib p)] [∀ p, Module ℝ (Fib p)] (c : Coords m Fib) : Prop :=
  letI := c.top; letI := c.charted
  T2Space (Pt Fib) ∧ SecondCountableTopology (Pt Fib) ∧ IsManifold 𝓘(ℝ, E m × E m) ∞ (Pt Fib) ∧
  (∀ φ, ∃ e ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e.toPartialEquiv = c.chart φ) ∧
  (∀ (t : TopologicalSpace (Pt Fib)) (_ : ChartedSpace (E m × E m) (Pt Fib)),
    IsManifold 𝓘(ℝ, E m × E m) ∞ (Pt Fib) →
    (∀ φ, ∃ e ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e.toPartialEquiv = c.chart φ) →
    t = c.top ∧ ∀ e : PartialEquiv (Pt Fib) (E m × E m),
      (∃ e' ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e'.toPartialEquiv = e) ↔
      letI := c.top; letI := c.charted
      ∃ e' ∈ maximalAtlas 𝓘(ℝ, E m × E m) ∞ (Pt Fib), e'.toPartialEquiv = e) ∧
  ContMDiff 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) ∞ (Pt.base : Pt Fib → M) ∧
  (∀ e, Surjective (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m) (Pt.base : Pt Fib → M) e)) ∧
  ∀ φ : Ch m M, ∃ F : Frame ℝ Fib φ.1.source m, ∀ (p : φ.1.source) v,
    c.chart φ ⟨p, F.equiv p v⟩ = (φ.1 p, WithLp.toLp 2 v)

theorem partA [T2Space M] [SecondCountableTopology M] {Fib : M → Type*} [∀ p, AddCommGroup (Fib p)]
    [∀ p, Module ℝ (Fib p)] (c : Coords m Fib) : PartA c := by
  refine ⟨c.hausdorff, c.countable_base, c.manifold, fun φ => ⟨c.homeo φ, c.homeo_mem φ, rfl⟩,
    c.unique, c.base_smooth, c.submersion, fun φ => ⟨c.frame φ, fun p v => ?_⟩⟩
  rw [Coords.chart_apply c φ p.2]
  exact congrArg _ ((c.L φ p p.2).apply_symm_apply _)

/-- `geo.manifolds.tangent-bundle.proof`. The charts `Tφ` and `T^*φ` are those of the atom (first
two lines), then the parts (a), (b), (c), (d). -/
theorem certificate [T2Space M] [SecondCountableTopology M] :
    (∀ (φ : Ch m M) p, p ∈ φ.1.source → ∀ v,
      (cT m M).chart φ ⟨p, v⟩ = (φ.1 p, mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 p v)) ∧
    (∀ (φ : Ch m M) p, p ∈ φ.1.source → ∃ b : Fin m → TangentSpace 𝓘(ℝ, E m) p,
      (∀ i, mfderiv 𝓘(ℝ, E m) 𝓘(ℝ, E m) φ.1 p (b i) = EuclideanSpace.single i (1 : ℝ)) ∧
      ∀ α, (cS m M).chart φ ⟨p, α⟩ = (φ.1 p, WithLp.toLp 2 fun i => α (b i))) ∧
    PartA (cT m M) ∧ PartA (cS m M) ∧
    (∀ f : M → N, ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f → Smooth (cT m M) (cT n N) (Tmap m n f)) ∧
    (∀ (f : M → N) (h : N → P), ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f →
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E l) ∞ h → Tmap m l (h ∘ f) = Tmap n l h ∘ Tmap m n f) ∧
    Tmap m m (id : M → M) = id ∧
    (∀ X : (p : M) → TangentSpace 𝓘(ℝ, E m) p,
      (letI := (cT m M).top; letI := (cT m M).charted
        ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m × E m) ∞ (fun p => (⟨p, X p⟩ : TM m M))) ↔
        ∀ (φ : Ch m M) (i : Fin m), ContDiffOn ℝ ∞ (fun x => comps φ X x i) φ.1.target) ∧
    (∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ) ∞ f →
      letI := (cS m M).top; letI := (cS m M).charted
      ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m × E m) ∞ (fun p => (⟨p, mfderiv 𝓘(ℝ, E m) 𝓘(ℝ) f p⟩ : TS m M))) ∧
    ∀ (φ : Ch m M) (e : TS m M), e.base ∈ φ.1.source → ∀ ξ,
      letI := (cS m M).top; letI := (cS m M).charted
      lam e ξ = ∑ i, ((cS m M).homeo φ e).2 i *
        (mfderiv 𝓘(ℝ, E m × E m) 𝓘(ℝ, E m × E m) ((cS m M).homeo φ) e ξ : E m × E m).1 i :=
  ⟨fun φ _ hp v => Coords.chart_apply _ φ hp v,
    fun φ p hp => ⟨partial' φ p hp, fun _ => (D φ p hp).apply_symm_apply _, fun α =>
      Coords.chart_apply (cS m M) φ hp α⟩,
    partA _, partA _, fun _ => Tmap_smooth, fun _ _ => Tmap_comp, Tmap_id, fields, fun _ => df_smooth,
    lam_eq⟩

end Arche.Lessons.ManifoldForms.TangentBundle
