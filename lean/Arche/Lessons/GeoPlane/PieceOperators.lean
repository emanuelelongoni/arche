import Arche.Lessons.GeoPlane.Gluing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A square integrable function on a domain made of `n` copies of a triangle is a list of `n`
square integrable functions on the triangle, and a matrix acts on such lists. These are the
formulas for the integrals in geo.drums.transplant.proof. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.PieceOperators
open MeasureTheory Filter Set Shared Gluing
open scoped Topology ENNReal RealInnerProductSpace

variable {b : AffineBasis (Fin 3) ℝ E} {n : ℕ} (D : Drum b n)
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma preserves (g : E ≃ᵃⁱ[ℝ] E) : MeasurePreserving g (volume : Measure E) volume := by
  have : (g : E → E) = (fun x => x + g 0) ∘ g.linearIsometryEquiv := by
    funext x
    have := g.map_vadd 0 x
    simpa using this
  rw [this]
  exact (measurePreserving_add_right volume (g 0)).comp g.linearIsometryEquiv.measurePreserving

lemma emb (g : E ≃ᵃⁱ[ℝ] E) : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding

lemma tri_ae : tri b =ᵐ[volume] interior (tri b) :=
  (interior_ae_eq_of_null_frontier (tri_convex.addHaar_frontier volume)).symm

lemma image_ae (g : E ≃ᵃⁱ[ℝ] E) : (g '' tri b : Set E) =ᵐ[volume] g '' interior (tri b) := by
  rw [← image_int]
  exact (interior_ae_eq_of_null_frontier
    ((tri_convex.affine_image g.toAffineEquiv.toAffineMap).addHaar_frontier volume)).symm

lemma ae_interior : ∀ᵐ y ∂volume.restrict (tri b), y ∈ interior (tri b) := by
  rw [Measure.restrict_congr_set tri_ae]
  exact self_mem_ae_restrict isOpen_interior.measurableSet

/-- The domain is the disjoint union of the open triangles, up to a set of area `0`. -/
lemma dom_ae : D.dom =ᵐ[volume] ⋃ j, D.g j '' interior (tri b) := by
  have h1 : D.dom ≤ᵐ[volume] ⋃ j, D.g j '' interior (tri b) := by
    have a : (⋃ j, D.g j '' tri b) =ᵐ[volume] ⋃ j, D.g j '' interior (tri b) :=
      EventuallyEqSet.countable_iUnion fun j => image_ae (D.g j)
    filter_upwards [a] with x hx h using hx.mp (interior_subset h)
  have h2 : (⋃ j, D.g j '' interior (tri b)) ≤ᵐ[volume] D.dom :=
    Eventually.of_forall fun _ h => iUnion_subset (fun j => int_dom D j) h
  exact h1.antisymm h2

/-- The copy `g j` carries the area of the triangle to the area of `D` on its image. -/
lemma piece_preserving (j : Fin n) : MeasurePreserving (D.g j) (volume.restrict (tri b))
    ((volume.restrict D.dom).restrict (D.g j '' interior (tri b))) := by
  have e : (volume.restrict D.dom).restrict (D.g j '' interior (tri b)) =
      volume.restrict (D.g j '' interior (tri b)) := by
    rw [Measure.restrict_restrict_of_subset (int_dom D j)]
  rw [e, Measure.restrict_congr_set tri_ae]
  exact (preserves (D.g j)).restrict_image_emb (emb _) _

/-- The piece `u_j = M (u ∘ g_j)`. For a function `M` is the identity, and for a gradient it is
the linear part of the inverse of `g_j`. -/
def piece (M : Fin n → F ≃ₗᵢ[ℝ] F) (j : Fin n) :
    Lp F 2 (volume.restrict D.dom) →L[ℝ] Lp F 2 (volume.restrict (tri b)) :=
  ((M j).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 _) ∘L
  (Lp.compMeasurePreservingₗᵢ ℝ (D.g j) (piece_preserving D j)).toContinuousLinearMap ∘L
  (LpToLpRestrictCLM E F ℝ (volume.restrict D.dom) 2 (D.g j '' interior (tri b)))

lemma piece_spec (M : Fin n → F ≃ₗᵢ[ℝ] F) (j : Fin n) (u : Lp F 2 (volume.restrict D.dom)) :
    piece D M j u =ᵐ[volume.restrict (tri b)] fun y => M j (u (D.g j y)) := by
  have a := (M j).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (Lp.compMeasurePreserving (D.g j) (piece_preserving D j)
      (LpToLpRestrictCLM E F ℝ (volume.restrict D.dom) 2 (D.g j '' interior (tri b)) u))
  have c := Lp.coeFn_compMeasurePreserving
    (LpToLpRestrictCLM E F ℝ (volume.restrict D.dom) 2 (D.g j '' interior (tri b)) u)
    (piece_preserving D j)
  have d := (piece_preserving D j).quasiMeasurePreserving.ae
    (LpToLpRestrictCLM_coeFn ℝ (D.g j '' interior (tri b)) u)
  filter_upwards [a, c, d] with y a c d
  refine a.trans ?_
  rw [c, Function.comp_apply, d]; rfl

lemma piece_eq (M : Fin n → F ≃ₗᵢ[ℝ] F) (j : Fin n) {u : Lp F 2 (volume.restrict D.dom)}
    {f : E → F} (h : u =ᵐ[volume.restrict D.dom] f) :
    piece D M j u =ᵐ[volume.restrict (tri b)] fun y => M j (f (D.g j y)) := by
  have d := (piece_preserving D j).quasiMeasurePreserving.ae (ae_restrict_of_ae h)
  filter_upwards [piece_spec D M j u, d] with y a d
  rw [a, d]

lemma disj_int : Pairwise (Function.onFun Disjoint fun j => D.g j '' interior (tri b)) :=
  fun i j ij => by
    have := D.disj i j ij
    rwa [image_int, image_int] at this

/-- `∫_D ⟨u, w⟩ = ∑ ∫_Δ ⟨u_j, w_j⟩`. -/
lemma piece_inner (M : Fin n → F ≃ₗᵢ[ℝ] F) (u w : Lp F 2 (volume.restrict D.dom)) :
    ⟪u, w⟫ = ∑ j, ⟪piece D M j u, piece D M j w⟫ := by
  have ms : ∀ j, MeasurableSet (D.g j '' interior (tri b)) := fun j => by
    rw [← image_int]; exact isOpen_interior.measurableSet
  have int := L2.integrable_inner (𝕜 := ℝ) u w
  rw [L2.inner_def]
  have : volume.restrict D.dom =
      (volume.restrict D.dom).restrict (⋃ j, D.g j '' interior (tri b)) := by
    rw [Measure.restrict_restrict_of_subset (iUnion_subset fun j => int_dom D j)]
    exact Measure.restrict_congr_set (dom_ae D)
  refine (congrArg (fun μ => ∫ x, ⟪u x, w x⟫ ∂μ) this).trans ?_
  rw [integral_iUnion_fintype ms (disj_int D) fun j => int.integrableOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_def, ← (piece_preserving D j).integral_comp (emb _)]
  refine integral_congr_ae ?_
  filter_upwards [piece_spec D M j u, piece_spec D M j w] with y a c
  rw [a, c, LinearIsometryEquiv.inner_map_map]

/-- Every list of functions on the triangle comes from a function on `D`. -/
lemma piece_onto (M : Fin n → F ≃ₗᵢ[ℝ] F) (w : Fin n → Lp F 2 (volume.restrict (tri b))) :
    ∃ u, ∀ j, piece D M j u = w j := by
  let W : E → F := fun x =>
    ∑ j, (D.g j '' interior (tri b)).indicator (fun x => (M j).symm (w j ((D.g j).symm x))) x
  have ms : ∀ j, MeasurableSet (D.g j '' interior (tri b)) := fun j => by
    rw [← image_int]; exact isOpen_interior.measurableSet
  have back : ∀ j, MeasurePreserving (D.g j).symm (volume.restrict (D.g j '' interior (tri b)))
      (volume.restrict (tri b)) := fun j => by
    rw [Measure.restrict_congr_set tri_ae]
    have := (preserves (D.g j).symm).restrict_image_emb (emb _) (D.g j '' interior (tri b))
    rwa [image_image, show (fun x => (D.g j).symm (D.g j x)) = id from
      funext (D.g j).symm_apply_apply, image_id] at this
  have mW : MemLp W 2 (volume.restrict D.dom) := by
    refine MemLp.restrict _ (memLp_finsetSum _ fun j _ => ?_)
    rw [memLp_indicator_iff_restrict (ms j).nullMeasurableSet]
    exact ((M j).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (Lp.memLp
      (w j))).comp_measurePreserving (back j)
  refine ⟨mW.toLp W, fun j => Lp.ext ?_⟩
  refine (piece_eq D M j mW.coeFn_toLp).trans ?_
  filter_upwards [ae_interior] with y hy
  have : W (D.g j y) = (M j).symm (w j y) := by
    simp only [W]
    rw [Finset.sum_eq_single j]
    · rw [indicator_of_mem (mem_image_of_mem _ hy), (D.g j).symm_apply_apply]
    · intro i _ ij
      exact indicator_of_notMem (fun h => disjoint_left.mp (disj_int D ij) h
        (mem_image_of_mem _ hy)) _
    · simp
  rw [this, LinearIsometryEquiv.apply_symm_apply]

/-- Lists of `n` elements of `L²(Δ)`. -/
abbrev Lists (b : AffineBasis (Fin 3) ℝ E) (n : ℕ) (F : Type*) [NormedAddCommGroup F] :=
  PiLp 2 fun _ : Fin n => Lp F 2 (volume.restrict (tri b))

/-- A function on `D` as the list of its pieces. -/
def list (M : Fin n → F ≃ₗᵢ[ℝ] F) : Lp F 2 (volume.restrict D.dom) ≃ₗᵢ[ℝ] Lists b n F :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
        LinearMap.pi fun j => (piece D M j).toLinearMap
      norm_map' := fun u => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, piece_inner D M, PiLp.inner_apply]
        rfl }
    (fun w => by
      obtain ⟨u, hu⟩ := piece_onto D M w
      exact ⟨u, PiLp.ext hu⟩)

lemma list_apply (M : Fin n → F ≃ₗᵢ[ℝ] F) (u : Lp F 2 (volume.restrict D.dom)) (j : Fin n) :
    list D M u j = piece D M j u := rfl

/-- The matrix `T` acts on lists. -/
def mix (T : Matrix (Fin n) (Fin n) ℝ) : Lists b n F →L[ℝ] Lists b n F :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => ∑ i, T j i • PiLp.proj 2 _ i

lemma mix_apply (T : Matrix (Fin n) (Fin n) ℝ) (w : Lists b n F) (j : Fin n) :
    mix T w j = ∑ i, T j i • w i := by
  change (∑ i, T j i • PiLp.proj (𝕜 := ℝ) 2 _ i : Lists b n F →L[ℝ] _) w = _
  simp

lemma mix_mix (S T : Matrix (Fin n) (Fin n) ℝ) (w : Lists b n F) :
    mix S (mix T w) = mix (S * T) w := by
  refine PiLp.ext fun j => ?_
  simp only [mix_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

lemma mix_one (w : Lists b n F) : mix 1 w = w := by
  refine PiLp.ext fun j => ?_
  simp [mix_apply, Matrix.one_apply]

lemma mix_inner (T : Matrix (Fin n) (Fin n) ℝ) (u w : Lists b n F) :
    ⟪mix T u, w⟫ = ⟪u, mix T.transpose w⟫ := by
  simp only [PiLp.inner_apply, mix_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.transpose_apply]
  exact Finset.sum_comm

variable (D' : Drum b n)

/-- `v_j = ∑ T_{ji} u_i`, as a map from `L²(D)` to `L²(D')`. -/
def carry (M M' : Fin n → F ≃ₗᵢ[ℝ] F) (T : Matrix (Fin n) (Fin n) ℝ) :
    Lp F 2 (volume.restrict D.dom) →L[ℝ] Lp F 2 (volume.restrict D'.dom) :=
  (list D' M').symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L mix T ∘L
    (list D M).toContinuousLinearEquiv.toContinuousLinearMap

variable {D D'}

lemma list_carry (M M' : Fin n → F ≃ₗᵢ[ℝ] F) (T : Matrix (Fin n) (Fin n) ℝ)
    (u : Lp F 2 (volume.restrict D.dom)) : list D' M' (carry D D' M M' T u) = mix T (list D M u) :=
  (list D' M').apply_symm_apply _

lemma carry_unique {M M' : Fin n → F ≃ₗᵢ[ℝ] F} {T : Matrix (Fin n) (Fin n) ℝ}
    {u : Lp F 2 (volume.restrict D.dom)} {v : Lp F 2 (volume.restrict D'.dom)}
    (h : ∀ j, piece D' M' j v = ∑ i, T j i • piece D M i u) : carry D D' M M' T u = v := by
  refine (list D' M').injective ?_
  rw [list_carry]
  refine PiLp.ext fun j => ?_
  rw [mix_apply]; exact (h j).symm

lemma carry_inner (M M' : Fin n → F ≃ₗᵢ[ℝ] F) (T : Matrix (Fin n) (Fin n) ℝ)
    (u : Lp F 2 (volume.restrict D.dom)) (w : Lp F 2 (volume.restrict D'.dom)) :
    ⟪carry D D' M M' T u, w⟫ = ⟪u, carry D' D M' M T.transpose w⟫ := by
  rw [← (list D' M').inner_map_map, list_carry, mix_inner, ← list_carry M' M,
    (list D M).inner_map_map]

lemma carry_carry (M M' : Fin n → F ≃ₗᵢ[ℝ] F) {S T : Matrix (Fin n) (Fin n) ℝ} (h : S * T = 1)
    (u : Lp F 2 (volume.restrict D.dom)) : carry D' D M' M S (carry D D' M M' T u) = u := by
  refine (list D M).injective ?_
  rw [list_carry, list_carry, mix_mix, h, mix_one]

end Arche.Lessons.GeoPlane.PieceOperators
