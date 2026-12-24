import Arche.Lessons.IntegralGeometry.Between
import Arche.Lessons.IntegralGeometry.Nested

/-!
# Shared lemmas on the surface area of convex bodies

A body lies between a polyhedron with different unit normals and a smaller copy of it, and the
surface area behaves well under translations and dilations.
-/

namespace Arche.Lessons.IntegralGeometry.SharedC
open Set Real MeasureTheory Metric Measure CauchyMean CauchySurface SurfacePolyhedron
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section

variable {K L : Set Space} {r ε : ℝ}

/-- A polyhedron `Q` with `K ⊆ Q ⊆ (1+ε)K`, from `geo.integral.between`, described by finitely many
different half-spaces with unit normal vectors. -/
theorem enclose (hK : Convex ℝ K) (hc : IsCompact K) (h0 : (0 : Space) ∈ interior K) (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → Space) (c : ι → ℝ), (∀ i, ‖n i‖ = 1) ∧
      Function.Injective (fun i => (n i,c i)) ∧ Bornology.IsBounded (poly n c) ∧
      (interior (poly n c)).Nonempty ∧ K ⊆ poly n c ∧ poly n c ⊆ (1+ε) • K := by
  classical
  obtain ⟨s,hs,hb,hin,hout,-⟩ := Between.between hK hc h0 hε
  -- divide every inequality by the length of its normal vector and remove repetitions
  let g : Space × ℝ → Space × ℝ := fun p => (‖p.1‖⁻¹ • p.1,‖p.1‖⁻¹*p.2)
  let t : Finset (Space × ℝ) := s.image g
  have key : poly (fun i : t => i.1.1) (fun i : t => i.1.2) = {z | ∀ p ∈ s, ⟪p.1,z⟫ ≤ p.2} := by
    ext z
    simp only [poly,mem_ofPred_eq,Subtype.forall,t,Finset.forall_mem_image]
    refine forall₂_congr fun p hp => ?_
    have := inv_pos.mpr (norm_pos_iff.mpr (hs p hp))
    simp only [g,real_inner_smul_left]
    exact mul_le_mul_iff_right₀ this
  refine ⟨t,inferInstance,fun i => i.1.1,fun i => i.1.2,?_,fun i j h => Subtype.ext h,?_,?_,?_,?_⟩
  · rintro ⟨q,hq⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact norm_smul_inv_norm (𝕜 := ℝ) (hs p hp)
  all_goals rw [key]
  · exact hb
  · exact ⟨0,interior_mono hin h0⟩
  · exact hin
  · exact hout

lemma frontier_smul (hr : r ≠ 0) (K : Set Space) : frontier (r • K) = r • frontier K :=
  ((Homeomorph.smulOfNeZero r hr).image_frontier K).symm

/-- `α(rs) = r²α(s)`. -/
lemma ar_smul (hr : 0 < r) (s : Set Space) : ar (r • s) = r^2 * ar s := by
  rw [ar,euclideanHausdorffMeasure_smul₀ _ hr.ne',ENNReal.toReal_smul,ar]
  simp [NNReal.smul_def,abs_of_pos hr]

/-- `S(rK) = r²S(K)`. -/
lemma S_smul (hr : 0 < r) (K : Set Space) : ar (frontier (r • K)) = r^2 * ar (frontier K) := by
  rw [frontier_smul hr.ne',ar_smul hr]

/-- A surjective map that keeps distances does not change the surface area. -/
lemma S_isometry (f : Space ≃ᵢ Space) (K : Set Space) :
    ar (frontier (f '' K)) = ar (frontier K) := by
  have h : f '' frontier K = frontier (f '' K) := f.toHomeomorph.image_frontier K
  rw [← h,ar,f.isometry.euclideanHausdorffMeasure_image,ar]

lemma volume_smul (hr : 0 ≤ r) (K : Set Space) :
    volume.real (r • K) = r^3 * volume.real K := by
  rw [measureReal_def,addHaar_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    dim_space,abs_of_nonneg (by positivity),measureReal_def]

lemma volume_isometry (f : Space ≃ᵢ Space) (K : Set Space) :
    volume.real (f '' K) = volume.real K := by
  have h := f.isometry.euclideanHausdorffMeasure_image (d := 3) K
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3] at h
  rw [measureReal_def,h,measureReal_def]

lemma S_vadd (a : Space) (K : Set Space) : ar (frontier (a +ᵥ K)) = ar (frontier K) :=
  S_isometry (IsometryEquiv.constVAdd a) K

lemma volume_vadd (a : Space) (K : Set Space) : volume.real (a +ᵥ K) = volume.real K := by
  rw [measureReal_def,measure_vadd,measureReal_def]

lemma isBody_vadd (hK : Convex ℝ K) (cK : IsCompact K) (iK : (interior K).Nonempty) (a : Space) :
    Convex ℝ (a +ᵥ K) ∧ IsCompact (a +ᵥ K) ∧ (interior (a +ᵥ K)).Nonempty :=
  ⟨hK.vadd a,cK.vadd a,by rw [interior_vadd]; exact iK.vadd_set⟩

lemma S_mono (hK : Convex ℝ K) (cK : IsCompact K) (iK : (interior K).Nonempty)
    (hL : Convex ℝ L) (cL : IsCompact L) (h : K ⊆ L) : ar (frontier K) ≤ ar (frontier L) :=
  (Nested.nested hK cK iK).2.2.2.2 L hL cL (iK.mono (interior_mono h)) h

lemma isBody_smul (hK : Convex ℝ K) (cK : IsCompact K) (iK : (interior K).Nonempty) (hr : 0 < r) :
    Convex ℝ (r • K) ∧ IsCompact (r • K) ∧ (interior (r • K)).Nonempty :=
  ⟨hK.smul r,cK.smul r,by rw [interior_smul₀ hr.ne']; exact iK.smul_set⟩

/-! ### Boxes -/

/-- The box with the lowest corner `z` and the edges `a₀,a₁,a₂` in the directions of the axes. -/
def box (z a : Space) : Set Space := {x | ∀ i, x i ∈ Icc (z i) (z i + a i)}

/-- A rectangle in the plane `xᵢ = t`. -/
def rect (i : Fin 3) (t : ℝ) (z a : Space) : Set Space :=
  {x | x i = t ∧ ∀ j, j ≠ i → x j ∈ Icc (z j) (z j + a j)}

/-- The usual area of a rectangle, obtained from the plane by a map that keeps distances. -/
lemma measure_rect (i : Fin 3) (t : ℝ) (z a : Space) :
    μHE[2] (rect i t z a) = ∏ j : Fin 2, ENNReal.ofReal (a (i.succAbove j)) := by
  let g : EuclideanSpace ℝ (Fin 2) → Space := fun y => WithLp.toLp 2 (i.insertNth t y.ofLp)
  have hg : Isometry g := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succAbove _ i]
    simp [g]
  have e : rect i t z a = g '' (WithLp.ofLp ⁻¹'
      univ.pi fun j : Fin 2 => Icc (z (i.succAbove j)) (z (i.succAbove j) + a (i.succAbove j))) := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp),fun j _ => h2 _ (i.succAbove_ne j),?_⟩
      simp only [g]
      rw [← h1,Fin.insertNth_self_removeNth]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨by simp [g],fun j hj => ?_⟩
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [g] using hy k trivial
  rw [e,hg.euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,volume_pi_pi]
  simp

/-- The numbers `cᵢ` of a box, for the normals of a cube. -/
def bc (z a : Space) (p : Fin 3 × Bool) : ℝ := if p.2 then z p.1 + a p.1 else -z p.1

lemma box_eq (z a : Space) : box z a = poly cn (bc z a) := by
  ext x
  simp only [box,poly,mem_ofPred_eq,cn_inner,bc,Prod.forall,Bool.forall_bool,mem_Icc]
  simp

lemma box_face {z a : Space} (ha : ∀ i, 0 ≤ a i) (p : Fin 3 × Bool) :
    face cn (bc z a) p = rect p.1 (if p.2 then z p.1 + a p.1 else z p.1) z a := by
  ext x
  rw [face,← box_eq]
  obtain ⟨i,b⟩ := p
  simp only [box,rect,mem_ofPred_eq,cn_inner,bc]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨?_,fun j _ => h j⟩
    cases b <;> simp at e ⊢ <;> exact e
  · rintro ⟨e,h⟩
    refine ⟨fun j => ?_,by rw [e]; cases b <;> simp⟩
    by_cases hj : j = i
    · subst hj; rw [e]; cases b <;> simp [ha]
    · exact h j hj

lemma isBody_box (z : Space) {a : Space} (ha : ∀ i, 0 < a i) :
    Convex ℝ (box z a) ∧ IsCompact (box z a) ∧ (interior (box z a)).Nonempty := by
  refine ⟨by rw [box_eq]; exact convex_poly,?_,z + (1/2:ℝ) • a,?_⟩
  · refine isCompact_of_isClosed_isBounded (by rw [box_eq]; exact isClosed_poly) ?_
    refine (((isCompact_univ_pi fun i : Fin 3 => isCompact_Icc (a := z i) (b := z i + a i)).image
      (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ)).isBounded).subset ?_
    exact fun x hx => ⟨x.ofLp,fun i _ => hx i,rfl⟩
  · rw [box_eq]
    refine interior_of_strict fun p => ?_
    rw [cn_inner,bc]
    have := ha p.1
    split_ifs <;> simp <;> linarith

/-- The surface area of a box is `2(ab+bc+ca)`. -/
theorem surface_box (z : Space) {a : Space} (ha : ∀ i, 0 < a i) :
    ar (frontier (box z a)) = 2*(a 0*a 1+a 1*a 2+a 2*a 0) := by
  have hn (p) : ‖cn p‖ = 1 := by
    unfold cn; split_ifs <;> simp
  have hinj : Function.Injective fun p => (cn p,bc z a p) := by
    intro p q h
    have h1 (x) : ⟪cn p,x⟫ = ⟪cn q,x⟫ := by rw [show cn p = cn q from congrArg Prod.fst h]
    have h2 := h1 (EuclideanSpace.single p.1 1)
    rw [cn_inner,cn_inner] at h2
    obtain ⟨i,b⟩ := p
    obtain ⟨j,d⟩ := q
    by_cases hij : j = i
    · subst hij
      cases b <;> cases d <;> simp at h2 ⊢ <;> norm_num at h2
    · cases b <;> cases d <;> simp [hij] at h2
  obtain ⟨-,hc,hi⟩ := isBody_box z ha
  have hb := hc.isBounded
  rw [box_eq] at hi hb
  rw [box_eq,(surface_polyhedron hn hinj hb hi).2.2.2.2]
  simp_rw [box_face fun i => (ha i).le,ar,measure_rect,ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (ha _).le]
  simp [Fintype.sum_prod_type,Fin.sum_univ_three,Fin.prod_univ_two,Fin.succAbove]
  ring

end
end Arche.Lessons.IntegralGeometry.SharedC
