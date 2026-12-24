import Arche.Lessons.HilbertSpaces.Orthonormal

/-! Scaled and translated functions, multiresolution analyses and wavelets, as in the definition
`ana.wavelets.scaling`, with the unitary maps that carry one level into another. -/

noncomputable section
open MeasureTheory Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Scaling

/-- The square integrable functions for a measure on the line. -/
abbrev L2 (μ : Measure ℝ) := Lp ℂ 2 μ
/-- `L²(ℝ)`. -/
abbrev H := L2 volume

/-- `f_{j,k}(x) = 2^{j/2} f(2^j x - k)`. -/
def scaled (j k : ℤ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => (((2:ℝ) ^ ((j:ℝ)/2) : ℝ) : ℂ) * f ((2:ℝ)^j * x - k)

/-- The class of a function in `L²`; it is `0` for functions that are not square integrable. -/
def cls (μ : Measure ℝ) (f : ℝ → ℂ) : L2 μ :=
  open Classical in if h : MemLp f 2 μ then h.toLp f else 0

/-- The functions `v i` are square integrable, and their classes are an orthonormal basis
of the closed subspace `W`. -/
def Basis {ι : Type*} (μ : Measure ℝ) (W : Submodule ℂ (L2 μ)) (v : ι → ℝ → ℂ) : Prop :=
  (∀ i, MemLp (v i) 2 μ) ∧ Orthonormal ℂ (fun i => cls μ (v i)) ∧
    (span ℂ (Set.range fun i => cls μ (v i))).topologicalClosure = W

/-- The function `f` is square integrable and lies in `W`. -/
def Lies (W : Submodule ℂ H) (f : ℝ → ℂ) : Prop := MemLp f 2 volume ∧ cls volume f ∈ W

/-- A multiresolution analysis with the scaling function `φ`. -/
structure Multiresolution (V : ℤ → Submodule ℂ H) (φ : ℝ → ℂ) : Prop where
  closed : ∀ j, IsClosed (V j : Set H)
  mem : Lies (V 0) φ
  increasing : ∀ j, V j ≤ V (j+1)
  scale : ∀ j (f : ℝ → ℂ), Lies (V j) f ↔ Lies (V (j+1)) (fun x => f (2*x))
  dense : Dense (⋃ j, (V j : Set H))
  inter : ⋂ j, (V j : Set H) = {0}
  basis : Basis volume (V 0) (fun (k : ℤ) x => φ (x - k))

/-- A wavelet: the `ψ_{j,k}` are an orthonormal basis of `L²(ℝ)`. -/
def Wavelet (ψ : ℝ → ℂ) : Prop :=
  Basis volume ⊤ (fun (p : ℤ × ℤ) => scaled p.1 p.2 ψ)

section Classes
variable {μ : Measure ℝ}

lemma cls_eq {f : ℝ → ℂ} (h : MemLp f 2 μ) : cls μ f = h.toLp f := by simp [cls, h]

lemma cls_ae {f : ℝ → ℂ} (h : MemLp f 2 μ) : cls μ f =ᵐ[μ] f := by
  rw [cls_eq h]; exact h.coeFn_toLp

lemma cls_self (f : L2 μ) : cls μ f = f := by
  rw [cls_eq (Lp.memLp f)]; exact Lp.toLp_coeFn _ _

lemma cls_congr {f g : ℝ → ℂ} (h : f =ᵐ[μ] g) : cls μ f = cls μ g := by
  by_cases hf : MemLp f 2 μ
  · rw [cls_eq hf, cls_eq (hf.ae_eq h)]; exact MemLp.toLp_congr _ _ h
  · have : ¬ MemLp g 2 μ := fun hg => hf (hg.ae_eq h.symm)
    simp [cls, hf, this]

lemma cls_add {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cls μ (fun x => f x + g x) = cls μ f + cls μ g := by
  rw [cls_eq hf, cls_eq hg, ← MemLp.toLp_add]; exact cls_eq (hf.add hg)

lemma cls_smul (c : ℂ) {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    cls μ (fun x => c * f x) = c • cls μ f := by
  rw [cls_eq hf, ← MemLp.toLp_const_smul]; exact cls_eq (hf.const_smul c)

lemma cls_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    cls μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cls μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [cls_eq (MemLp.zero' (ε := ℂ))]; exact MemLp.toLp_zero _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [cls_add (hf a (by simp)) (memLp_finsetSum s fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]

/-- `⟨g, f⟩` of the text, that is `∫ g \bar f`. -/
lemma cls_inner {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪cls μ f, cls μ g⟫_ℂ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cls_ae hf, cls_ae hg] with x h1 h2
  rw [h1, h2]; simp

lemma cls_norm_sq {f : ℝ → ℂ} (hf : MemLp f 2 μ) : ‖cls μ f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := cls_inner hf hf
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : (fun x => f x * conj (f x)) = fun x => ((‖f x‖^2 : ℝ) : ℂ) := by
    funext x; simp [RCLike.mul_conj]
  rw [e, integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [← h]; simp

end Classes

section Maps

lemma two_pos (j : ℤ) : (0:ℝ) < (2:ℝ)^j := by positivity

lemma root_sq (j : ℤ) : ((2:ℝ) ^ ((j:ℝ)/2)) * ((2:ℝ) ^ ((j:ℝ)/2)) = (2:ℝ)^j := by
  rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_intCast]

lemma root_add (i j : ℤ) :
    ((2:ℝ) ^ (((i+j : ℤ):ℝ)/2)) = ((2:ℝ) ^ ((i:ℝ)/2)) * ((2:ℝ) ^ ((j:ℝ)/2)) := by
  rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf

/-- Substitution in an integral. -/
lemma substitute (j k : ℤ) (F : ℝ → ℂ) :
    ∫ x, F ((2:ℝ)^j * x - k) = (((2:ℝ)^j)⁻¹ : ℝ) * ∫ x, F x := by
  rw [Measure.integral_comp_mul_left (fun y => F (y - k)), integral_sub_right_eq_self,
    abs_of_pos (inv_pos.mpr (two_pos j)), Complex.real_smul]

lemma quasi (j k : ℤ) :
    QuasiMeasurePreserving (fun x : ℝ => (2:ℝ)^j * x - k) volume volume := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) (k:ℝ)).quasiMeasurePreserving
  refine h.comp ⟨by fun_prop, ?_⟩
  rw [Real.map_volume_mul_left (two_pos j).ne']
  exact Measure.smul_absolutelyContinuous

lemma memLp_affine (j k : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => f ((2:ℝ)^j * x - k)) 2 volume := by
  have m : AEStronglyMeasurable (fun x => f ((2:ℝ)^j * x - k)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasi j k)
  rw [memLp_two_iff_integrable_sq_norm m]
  have i := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact (i.comp_sub_right (k:ℝ)).comp_mul_left' (two_pos j).ne'

lemma memLp_scaled (j k : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (scaled j k f) 2 volume := (memLp_affine j k hf).const_mul _

lemma scaled_ae (j k : ℤ) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    scaled j k f =ᵐ[volume] scaled j k g := by
  filter_upwards [(quasi j k).ae_eq_comp h] with x hx
  simp only [Function.comp_apply] at hx
  simp only [scaled]; rw [hx]

/-- The inner product does not change. -/
lemma scaled_inner (j k : ℤ) (f g : ℝ → ℂ) :
    ∫ x, scaled j k g x * conj (scaled j k f x) = ∫ x, g x * conj (f x) := by
  have e : (fun x => scaled j k g x * conj (scaled j k f x)) =
      fun x => (((2:ℝ)^j : ℝ) : ℂ) * ((fun y => g y * conj (f y)) ((2:ℝ)^j * x - k)) := by
    funext x
    simp only [scaled, map_mul, Complex.conj_ofReal]
    rw [← root_sq j]; push_cast; ring
  rw [e, integral_const_mul,
    substitute j k (fun y => g y * conj (f y)), ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (two_pos j).ne']
  simp

/-- The isometry `f ↦ f_{j,k}` of `L²(ℝ)`. -/
def S (j k : ℤ) : H →ₗᵢ[ℂ] H where
  toFun f := cls volume (scaled j k f)
  map_add' f g := by
    rw [← cls_add (memLp_scaled j k (Lp.memLp f)) (memLp_scaled j k (Lp.memLp g))]
    apply cls_congr
    refine (scaled_ae j k (Lp.coeFn_add f g)).trans (Eventually.of_forall fun x => ?_)
    simp [scaled, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← cls_smul c (memLp_scaled j k (Lp.memLp f))]
    apply cls_congr
    refine (scaled_ae j k (Lp.coeFn_smul c f)).trans (Eventually.of_forall fun x => ?_)
    simp [scaled]; ring
  norm_map' f := by
    have a := memLp_scaled j k (Lp.memLp f)
    have h : ⟪cls volume (scaled j k f), cls volume (scaled j k f)⟫_ℂ = ⟪f, f⟫_ℂ := by
      rw [cls_inner a a, scaled_inner, ← cls_inner (Lp.memLp f) (Lp.memLp f), cls_self]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

lemma S_cls (j k : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    S j k (cls volume f) = cls volume (scaled j k f) :=
  cls_congr (scaled_ae j k (cls_ae hf))

lemma scaled_dilate (i j l : ℤ) (f : ℝ → ℂ) :
    scaled j 0 (scaled i l f) = scaled (i+j) l f := by
  funext x
  simp only [scaled, root_add i j]
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  push_cast; ring_nf

lemma scaled_zero (k : ℤ) (f : ℝ → ℂ) : scaled 0 k f = fun x => f (x - k) := by
  funext x; simp [scaled]

lemma scaled_translate (k n : ℤ) (f : ℝ → ℂ) :
    scaled 0 k (scaled 1 n f) = scaled 1 (n + 2*k) f := by
  funext x
  simp only [scaled]; push_cast
  norm_num
  congr 1; ring

lemma S_dilate (i j l : ℤ) (x : H) : S j 0 (S i l x) = S (i+j) l x := by
  rw [← cls_self x, S_cls i l (Lp.memLp x), S_cls j 0 (memLp_scaled i l (Lp.memLp x)),
    scaled_dilate, S_cls _ _ (Lp.memLp x)]

lemma S_translate (k n : ℤ) (x : H) : S 0 k (S 1 n x) = S 1 (n+2*k) x := by
  rw [← cls_self x, S_cls 1 n (Lp.memLp x), S_cls 0 k (memLp_scaled 1 n (Lp.memLp x)),
    scaled_translate, S_cls _ _ (Lp.memLp x)]

lemma S_id (x : H) : S 0 0 x = x := by
  rw [← cls_self x, S_cls 0 0 (Lp.memLp x), scaled_zero]; simp

/-- The unitary map `f ↦ 2^{j/2} f(2^j x)`. -/
def D (j : ℤ) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (S j 0) fun y =>
    ⟨S (-j) 0 y, by rw [S_dilate, neg_add_cancel, S_id]⟩

lemma D_apply (j : ℤ) (x : H) : D j x = S j 0 x := rfl

lemma D_scaled (i j l : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    D j (cls volume (scaled i l f)) = cls volume (scaled (i+j) l f) := by
  rw [D_apply, S_cls j 0 (memLp_scaled i l hf), scaled_dilate]

end Maps

section Abstract
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- An isometry carries closed spans to closed spans. -/
lemma span_map [CompleteSpace E] (U : E →ₗᵢ[ℂ] F) (e : ι → E) :
    (span ℂ (Set.range fun i => U (e i))).topologicalClosure =
      (span ℂ (Set.range e)).topologicalClosure.map U.toLinearMap := by
  have r : (Set.range fun i => U (e i)) = U.toLinearMap '' Set.range e := by
    rw [← Set.range_comp]; rfl
  apply SetLike.coe_injective
  rw [r, span_image, topologicalClosure_coe, map_coe, map_coe, topologicalClosure_coe]
  exact (U.isometry.isClosedEmbedding.closure_image_eq _)

/-- A vector perpendicular to a family is perpendicular to its closed span. -/
lemma perp_span {e : ι → E} {y : E} (h : ∀ i, ⟪e i, y⟫_ℂ = 0) {x : E}
    (hx : x ∈ (span ℂ (Set.range e)).topologicalClosure) : ⟪x, y⟫_ℂ = 0 := by
  have hy : y ∈ (span ℂ (Set.range e)).topologicalClosureᗮ := by
    rw [orthogonal_closure, mem_orthogonal]
    intro z hz
    induction hz using span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, zero_add]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  exact inner_right_of_mem_orthogonal hx hy

/-- Increasing closed subspaces with a dense union: if `f` is perpendicular to the first one
and the projections do not change, then `f = 0`. -/
lemma ladder [CompleteSpace E] (V : ℕ → Submodule ℂ E) [∀ n, (V n).HasOrthogonalProjection]
    (mono : Monotone V) (dense : Dense (⋃ n, (V n : Set E))) (f u : E)
    (h : ∀ n, (V n).starProjection f = u) : f = u := by
  have d : ⊤ ≤ (⨆ n, V n).topologicalClosure := fun x _ =>
    closure_mono (Set.iUnion_subset fun n => (le_iSup V n : V n ≤ _)) (dense x)
  have t := starProjection_tendsto_self V mono f d
  simp only [h] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

/-- If the coefficients of `f` for a part of an orthonormal basis vanish, the projection of `f`
to the whole span is that to the span of the other part. -/
lemma drop [CompleteSpace E] {κ : Type*} {a : ι → E} {b : κ → E} {V W : Submodule ℂ E}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (o : Orthonormal ℂ (Sum.elim a b))
    (hW : (span ℂ (Set.range (Sum.elim a b))).topologicalClosure = W)
    (hV : (span ℂ (Set.range a)).topologicalClosure = V)
    (f : E) (hf : ∀ k, ⟪b k, f⟫_ℂ = 0) : W.starProjection f = V.starProjection f := by
  subst hW hV
  have oa : Orthonormal ℂ a := by simpa using! o.comp Sum.inl Sum.inl_injective
  have h1 := (HilbertSpaces.Orthonormal.projection o f).2.2.1
  have h2 := (HilbertSpaces.Orthonormal.projection oa f).2.2.1
  have h3 : HasSum (fun i => ⟪Sum.elim a b i, f⟫_ℂ • Sum.elim a b i)
      ((span ℂ (Set.range a)).topologicalClosure.starProjection f) := by
    rw [← Sum.inl_injective.hasSum_iff]
    · exact h2
    · rintro (i | k) hi
      · exact absurd ⟨i, rfl⟩ hi
      · simp [hf k]
  exact h1.unique h3

end Abstract

end Arche.Lessons.Wavelets.Scaling
