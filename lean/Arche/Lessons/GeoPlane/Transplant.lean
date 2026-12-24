import Arche.Lessons.GeoPlane.Lipschitz
import Arche.Lessons.GeoPlane.PieceOperators
import Arche.Lessons.GeoPlane.Tones
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Transplantation: a matrix that respects the gluing carries the vibrations of one domain made
of copies of a triangle to those of another. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Transplant
open MeasureTheory Filter Set Shared Gluing PieceOperators Tones Lipschitz Module
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {b : AffineBasis (Fin 3) ℝ E} {n : ℕ} {D D' : Drum b n}
  {T : Matrix (Fin n) (Fin n) ℝ}

lemma sum_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    (c : Fin n → ℝ) (f : Fin n → Lp F 2 μ) :
    ⇑(∑ i, c i • f i) =ᵐ[μ] fun y => ∑ i, c i • f i y := by
  have a := ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (f i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => c i • f i, a] with y h k
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => k i

lemma mat_sum (D : Drum b n) (s : Fin 3) (j : Fin n) (u : Fin n → ℝ) :
    ∑ k, D.mat s j k * u k = if D.π s j = j then - u j else u (D.π s j) := by
  rw [Finset.sum_eq_single (D.π s j)]
  · by_cases h : D.π s j = j <;> simp [Drum.mat, h]
  · intro k _ hk; simp [Drum.mat, hk]
  · simp

/-- The matrices `A_s` are symmetric, because `π_s² = 1`. -/
lemma mat_symm (D : Drum b n) (s : Fin 3) : (D.mat s).transpose = D.mat s := by
  ext i j
  simp only [Matrix.transpose_apply, Drum.mat]
  by_cases h : i = D.π s j
  · have k : j = D.π s i := by rw [h, D.invol]
    rw [ite_eq_left h, ite_eq_left k, ← h, ← k]
    by_cases e : i = j
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  · have k : j ≠ D.π s i := fun k => h (by rw [k, D.invol])
    rw [ite_eq_right h, ite_eq_right k]

/-- Step 1. The pieces of a test function satisfy `u = A_s u` on the side `s`. -/
lemma pieces_test {φ : E → ℝ} (hφ : Test D.dom φ) (s : Fin 3) {y : E} (hy : y ∈ side b s)
    (i : Fin n) : φ (D.g i y) = ∑ k, D.mat s i k * φ (D.g k y) := by
  rw [mat_sum D s i fun k => φ (D.g k y)]
  split_ifs with h
  · have : D.g i y ∉ tsupport φ := fun k =>
      (dom_open D).inter_frontier_eq.subset ⟨hφ.inside k, D.free s i h ⟨y, hy, rfl⟩⟩
    rw [image_eq_zero_of_notMem_tsupport this, neg_zero]
  · rw [(D.glued s i h).1 y hy]

/-- The identity on functions. -/
def Id (n : ℕ) : Fin n → ℝ ≃ₗᵢ[ℝ] ℝ := fun _ => LinearIsometryEquiv.refl ℝ ℝ
/-- The linear part of the inverse of `g_j`, which acts on gradients. -/
def Lin (D : Drum b n) : Fin n → E ≃ₗᵢ[ℝ] E := fun j => (D.g j).linearIsometryEquiv.symm

/-- The transplantation `(u, ∇u) ↦ (Tu, ∇(Tu))`. -/
def plant (D D' : Drum b n) (T : Matrix (Fin n) (Fin n) ℝ) :
    L2 D.dom × G2 D.dom →L[ℝ] L2 D'.dom × G2 D'.dom :=
  (carry D D' (Id n) (Id n) T).prodMap (carry D D' (Lin D) (Lin D') T)

lemma apply_eq (g : E ≃ᵃⁱ[ℝ] E) (z : E) : g z = g.linearIsometryEquiv z + g 0 := by
  have := g.map_vadd 0 z
  simpa using this

lemma gradient_comp (g : E ≃ᵃⁱ[ℝ] E) (f : E → ℝ) (y : E) :
    gradient (fun z => f (g z)) y = g.linearIsometryEquiv.symm (gradient f (g y)) := by
  have e : fderiv ℝ (fun z => f (g z)) y =
      (fderiv ℝ f (g y)).comp (g.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E) := by
    have h1 : (fun z => f (g z)) = (fun z => f (z + g 0)) ∘ g.linearIsometryEquiv := by
      funext z
      simp only [Function.comp_apply]
      rw [apply_eq g z]
    rw [h1]
    have := g.linearIsometryEquiv.toContinuousLinearEquiv.comp_right_fderiv
      (f := fun z => f (z + g 0)) (x := y)
    refine this.trans ?_
    rw [fderiv_comp_add_right, apply_eq g y]; rfl
  refine ext_inner_right ℝ fun w => ?_
  have r : ⟪g.linearIsometryEquiv.symm (gradient f (g y)), w⟫ =
      ⟪gradient f (g y), g.linearIsometryEquiv w⟫ := by
    rw [← LinearIsometryEquiv.inner_map_map g.linearIsometryEquiv,
      LinearIsometryEquiv.apply_symm_apply]
  rw [r]
  refine (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)).trans ?_
  rw [e]
  have k : ⟪gradient f (g y), g.linearIsometryEquiv w⟫ =
      fderiv ℝ f (g y) (g.linearIsometryEquiv w) := InnerProductSpace.toDual_symm_apply
  exact k.symm

/-- The pieces of the transplanted test function fit together. -/
lemma fit (h : ∀ s, T * D.mat s = D'.mat s * T) {φ : E → ℝ} (hφ : Test D.dom φ) :
    ∃ K : ℝ≥0, Pieces D' (fun j y => ∑ i, T j i * φ (D.g i y)) K := by
  obtain ⟨L, hL⟩ := hφ.smooth.lipschitzWith_of_hasCompactSupport hφ.compact (by simp)
  have on : ∀ s j, ∀ y ∈ side b s, ∑ i, T j i * φ (D.g i y) =
      ∑ k, D'.mat s j k * ∑ i, T k i * φ (D.g i y) := by
    intro s j y hy
    calc _ = ∑ i, T j i * ∑ k, D.mat s i k * φ (D.g k y) :=
          Finset.sum_congr rfl fun i _ => by rw [← pieces_test hφ s hy i]
      _ = ((T * D.mat s).mulVec fun k => φ (D.g k y)) j := by
          rw [← Matrix.mulVec_mulVec]; rfl
      _ = _ := by rw [h, ← Matrix.mulVec_mulVec]; rfl
  refine ⟨∑ j, ∑ i, ‖T j i‖₊ * L, ?_, ?_, ?_⟩
  · intro j
    refine LipschitzWith.weaken (K := ∑ i, ‖T j i‖₊ * L) ?_
      (Finset.single_le_sum (f := fun j => ∑ i, ‖T j i‖₊ * L) (fun _ _ => bot_le)
        (Finset.mem_univ j))
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    have := hL.dist_le_mul (D.g i y) (D.g i z)
    rw [(D.g i).dist_map, Real.dist_eq] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · intro s j hj y hy
    have := on s j y hy
    rwa [mat_sum D' s j fun k => ∑ i, T k i * φ (D.g i y), ite_eq_right hj] at this
  · intro s j hj y hy
    have := on s j y hy
    rw [mat_sum D' s j fun k => ∑ i, T k i * φ (D.g i y), ite_eq_left hj] at this
    change ∑ i, T j i * φ (D.g i y) = 0
    linarith

lemma avoid {C : Set E} (hC : C.Finite) (g : E ≃ᵃⁱ[ℝ] E) (s : Set E) :
    ∀ᵐ y ∂volume.restrict s, g y ∉ C := by
  have z : volume (g ⁻¹' C) = 0 := (hC.preimage g.injective.injOn).measure_zero _
  exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp z)

lemma no_corner (D : Drum b n) (j : Fin n) :
    ∀ᵐ y ∂volume.restrict (tri b), D.g j y ∉ corners D :=
  avoid (corners_finite D) (D.g j) (tri b)

lemma glued_values {φ f : E → ℝ} (fv : ∀ j, ∀ y ∈ tri b, D'.g j y ∉ corners D' →
      f (D'.g j y) = ∑ i, T j i * φ (D.g i y))
    {p : L2 D.dom} {q : L2 D'.dom} (hp : p =ᵐ[volume.restrict D.dom] φ)
    (hq : q =ᵐ[volume.restrict D'.dom] f) : carry D D' (Id n) (Id n) T p = q := by
  refine carry_unique fun j => Lp.ext ?_
  have a := ae_all_iff.mpr fun i => piece_eq D (Id n) i hp
  filter_upwards [piece_eq D' (Id n) j hq, a, no_corner D' j, ae_restrict_mem
    tri_compact.measurableSet, sum_ae (T j) fun i => piece D (Id n) i p] with y b1 a1 c hy s
  rw [b1, s, show Id n j (f (D'.g j y)) = f (D'.g j y) from rfl, fv j y hy c]
  exact Finset.sum_congr rfl fun i _ => by rw [a1 i]; rfl

lemma glued_gradients {φ f : E → ℝ} (dφ : Differentiable ℝ φ)
    (fv : ∀ j, ∀ y ∈ tri b, D'.g j y ∉ corners D' → f (D'.g j y) = ∑ i, T j i * φ (D.g i y))
    {p : G2 D.dom} {q : G2 D'.dom} (hp : p =ᵐ[volume.restrict D.dom] gradient φ)
    (hq : q =ᵐ[volume.restrict D'.dom] gradient f) : carry D D' (Lin D) (Lin D') T p = q := by
  have dg : ∀ i, Differentiable ℝ (fun y => φ (D.g i y)) := fun i =>
    by
    have e : (fun y => φ (D.g i y)) = fun y => φ ((D.g i).linearIsometryEquiv y + D.g i 0) :=
      funext fun y => by rw [← apply_eq]
    rw [e]
    exact dφ.comp ((D.g i).linearIsometryEquiv.differentiable.add_const _)
  refine carry_unique fun j => Lp.ext ?_
  have a := ae_all_iff.mpr fun i => piece_eq D (Lin D) i hp
  filter_upwards [piece_eq D' (Lin D') j hq, a, no_corner D' j, ae_interior,
    sum_ae (T j) fun i => piece D (Lin D) i p] with y b1 a1 c hy s
  rw [b1, s]
  have near : (fun z => f (D'.g j z)) =ᶠ[𝓝 y] fun z => ∑ i, T j i * φ (D.g i z) := by
    have o1 := isOpen_interior.mem_nhds hy
    have o2 := (D'.g j).continuous.continuousAt.preimage_mem_nhds
      ((corners_finite D').isClosed.isOpen_compl.mem_nhds c)
    filter_upwards [o1, o2] with z z1 z2 using fv j z (interior_subset z1) z2
  calc Lin D' j (gradient f (D'.g j y)) = gradient (fun z => f (D'.g j z)) y :=
        (gradient_comp _ _ _).symm
    _ = gradient (fun z => ∑ i, T j i * φ (D.g i z)) y := by
        simp only [gradient, near.fderiv_eq]
    _ = ∑ i, T j i • gradient (fun z => φ (D.g i z)) y := by
        simp only [gradient]
        rw [fderiv_fun_sum fun i _ => (dg i y).const_mul _, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fderiv_const_mul (dg i y), map_smul]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [a1 i, gradient_comp]; rfl

/-- Step 2. The transplanted test function belongs to `H¹₀(D')`. -/
lemma plant_test (h : ∀ s, T * D.mat s = D'.mat s * T) {p : L2 D.dom × G2 D.dom}
    (hp : p ∈ tests D.dom) : plant D D' T p ∈ H D'.dom := by
  obtain ⟨φ, hφ, p1, p2⟩ := hp
  obtain ⟨K, P⟩ := fit h hφ
  obtain ⟨f, lf, f0, fv⟩ := P.glue
  obtain ⟨q, hq, q1, q2⟩ := lipschitz_rep (dom_bounded D') (dom_open D') lf f0
  have e : plant D D' T p = q := Prod.ext (glued_values fv p1 q1)
    (glued_gradients (hφ.smooth.differentiable (by simp)) fv p2 q2)
  rw [e]; exact hq

/-- Step 3. All of `H¹₀(D)` is carried to `H¹₀(D')`, because the test functions are dense. -/
lemma plant_mem (h : ∀ s, T * D.mat s = D'.mat s * T) {p : L2 D.dom × G2 D.dom}
    (hp : p ∈ H D.dom) : plant D D' T p ∈ H D'.dom := by
  have cl : IsClosed (plant D D' T ⁻¹' (H D'.dom : Set _)) :=
    (tests D'.dom).isClosed_topologicalClosure.preimage (plant D D' T).continuous
  exact closure_minimal (fun q hq => plant_test h hq) cl hp

lemma transposed (h : ∀ s, T * D.mat s = D'.mat s * T) (s : Fin 3) :
    T.transpose * D'.mat s = D.mat s * T.transpose := by
  have := congrArg Matrix.transpose (h s)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mat_symm, mat_symm] at this
  exact this.symm

/-- Step 4. The eigenfunctions are carried to eigenfunctions. -/
lemma plant_eigen (h : ∀ s, T * D.mat s = D'.mat s * T) {t : ℝ} {u : L2 D.dom × G2 D.dom}
    (hu : u ∈ eigenspace D.dom t) : plant D D' T u ∈ eigenspace D'.dom t := by
  refine ⟨plant_mem h hu.1, fun w hw => ?_⟩
  have := hu.2 _ (plant_mem (transposed h) hw)
  change ⟪carry D D' (Lin D) (Lin D') T u.2, w.2⟫ = t * ⟪carry D D' (Id n) (Id n) T u.1, w.1⟫
  rw [carry_inner, carry_inner]
  exact this

/-- The space of the eigenfunctions for `t` on `D` is carried isomorphically to that on `D'`. -/
lemma eigen_equiv (h : ∀ s, T * D.mat s = D'.mat s * T) {S : Matrix (Fin n) (Fin n) ℝ}
    (back : ∀ s, S * D'.mat s = D.mat s * S) (h1 : S * T = 1) (h2 : T * S = 1) (t : ℝ) :
    Nonempty (eigenspace D.dom t ≃ₗ[ℝ] eigenspace D'.dom t) :=
  ⟨LinearEquiv.ofLinearMap
    ((plant D D' T).toLinearMap.restrict fun _ hu => plant_eigen h hu)
    ((plant D' D S).toLinearMap.restrict fun _ hu => plant_eigen back hu)
    (LinearMap.ext fun u => Subtype.ext
      (Prod.ext (carry_carry _ _ h2 u.1.1) (carry_carry _ _ h2 u.1.2)))
    (LinearMap.ext fun u => Subtype.ext
      (Prod.ext (carry_carry _ _ h1 u.1.1) (carry_carry _ _ h1 u.1.2)))⟩

/-- `Ω` and `Ω'` have the same tones with the same multiplicities: for every number `t` the spaces
of the eigenfunctions are isomorphic, and any lists of the tones are equal. -/
def SameTones (Ω Ω' : Set E) : Prop :=
  (∀ t, Nonempty (eigenspace Ω t ≃ₗ[ℝ] eigenspace Ω' t)) ∧
  ∀ (e : HilbertBasis ℕ ℝ (L2 Ω)) (g : ℕ → G2 Ω) (l : ℕ → ℝ)
    (e' : HilbertBasis ℕ ℝ (L2 Ω')) (g' : ℕ → G2 Ω') (l' : ℕ → ℝ),
    IsTones Ω e g l → IsTones Ω' e' g' l' → l = l'

/-- geo.drums.transplant.proof. Two domains `D` and `D'` made of `n` copies of one triangle, with
the matrices `A_s` and `B_s`, and an invertible matrix `T` with `T A_s = B_s T` for the three
sides, have the same tones with the same multiplicities. -/
theorem transplant (D D' : Drum b n) (T : Matrix (Fin n) (Fin n) ℝ) (inv : IsUnit T)
    (h : ∀ s, T * D.mat s = D'.mat s * T) : SameTones D.dom D'.dom := by
  obtain ⟨S, h1, h2⟩ : ∃ S, S * T = 1 ∧ T * S = 1 :=
    ⟨T⁻¹, Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp inv),
      Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp inv)⟩
  have back : ∀ s, S * D'.mat s = D.mat s * S := fun s => by
    calc S * D'.mat s = S * D'.mat s * (T * S) := by rw [h2, mul_one]
      _ = S * (D'.mat s * T) * S := by simp only [mul_assoc]
      _ = S * T * D.mat s * S := by rw [← h s]; simp only [mul_assoc]
      _ = _ := by rw [h1, one_mul]
  have iso := eigen_equiv h back h1 h2
  refine ⟨iso, fun e g l e' g' l' A A' => ?_⟩
  refine same_list A.mono A'.mono
    (fun t => (finite_le A t).subset fun k hk => le_of_eq hk)
    (fun t => (finite_le A' t).subset fun k hk => le_of_eq hk) fun t => ?_
  rw [← (multiplicity A t).2, ← (multiplicity A' t).2]
  exact (iso t).some.finrank_eq

end Arche.Lessons.GeoPlane.Transplant
