import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Link

open Set NormedSpace
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Support
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.Polytopes.Shared Opening Link
noncomputable section

private def vol (u v : E) : E →ₗ[ℝ] ℝ where
  toFun := det u v
  map_add' := by intros; simp [det_eq]; ring
  map_smul' := by intros; simp [det_eq]; ring

private lemma vol_ne {u v : E} (hu : u ≠ 0) (li : LinearIndependent ℝ ![u,v]) :
    vol u v ≠ 0 := by
  intro eq
  have zero (i : Fin 3) : det u v (EuclideanSpace.single i 1) = 0 :=
    DFunLike.congr_fun eq _
  have h0 := zero 0
  have h1 := zero 1
  have h2 := zero 2
  simp [det_eq] at h0 h1 h2
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (by ext j; exact h j)
  apply (LinearIndependent.pair_iff' hu).mp li (v i / u i)
  ext j
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
  fin_cases i <;> fin_cases j <;> linarith! only [h0, h1, h2]

private lemma independent {P : Set E} (x : Vert P) (a b : Nbr x) (ne : a ≠ b) :
    LinearIndependent ℝ ![a.val.val - x.val, b.val.val - x.val] := by
  have na : x.val ≠ a.val.val := a.property.1
  have nb : x.val ≠ b.val.val := b.property.1
  have ab : a.val.val ≠ b.val.val := fun e => ne (Subtype.ext (Subtype.ext e))
  obtain ⟨_, c, hc⟩ := a.property.2
  have l := left_mem_segment ℝ x.val a.val.val
  have r := right_mem_segment ℝ x.val a.val.val
  rw [hc] at l r
  have eq := le_antisymm (l.2 _ r.1) (r.2 _ l.1)
  apply (LinearIndependent.pair_iff' (sub_ne_zero.mpr na.symm)).mpr
  intro t ht
  have e := congrArg c ht
  rw [map_smul, map_sub, map_sub, eq, sub_self, smul_zero] at e
  have m : b.val.val ∈ segment ℝ x.val a.val.val := by
    rw [hc]
    exact ⟨b.val.property.1, fun z hz => (l.2 z hz).trans (sub_eq_zero.mp e.symm).ge⟩
  exact ((mem_extremePoints_iff_forall_segment.mp b.val.property).2 _ l.1 _ r.1 m).elim nb ab

private lemma plane {u v : E} (li : LinearIndependent ℝ ![u,v]) {c : E →ₗ[ℝ] ℝ}
    (cn : c ≠ 0) (cu : c u = 0) (cv : c v = 0) :
    Submodule.span ℝ (range ![u,v]) = LinearMap.ker c := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact LinearMap.mem_ker.mpr cu
    · exact LinearMap.mem_ker.mpr cv
  · have hc := Module.Dual.finrank_ker_add_one_of_ne_zero cn
    rw [show Module.finrank ℝ E = 3 by simp [E]] at hc
    rw [finrank_span_eq_card li, Fintype.card_fin]
    omega

private lemma propVol {u v : E} (hu : u ≠ 0) (li : LinearIndependent ℝ ![u,v])
    {c : E →ₗ[ℝ] ℝ} (cn : c ≠ 0) (cu : c u = 0) (cv : c v = 0) :
    ∃ s : ℝ, ∀ z, s * det u v z = -c z := by
  have eq : LinearMap.ker c = LinearMap.ker (vol u v) :=
    (plane li cn cu cv).symm.trans (plane li (vol_ne hu li)
      (by change det u v u = 0; rw [det_eq]; ring)
      (by change det u v v = 0; rw [det_eq]; ring))
  obtain ⟨w, hw⟩ := LinearMap.surjective cn 1
  have nw : vol u v w ≠ 0 := by
    intro e
    have h := LinearMap.mem_ker.mpr e
    rw [← eq, LinearMap.mem_ker, hw] at h
    exact one_ne_zero h
  refine ⟨-1 / vol u v w, fun z => ?_⟩
  have hz : z - c z • w ∈ LinearMap.ker c := by simp [hw]
  rw [eq, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hz
  change -1 / vol u v w * vol u v z = -c z
  rw [sub_eq_zero.mp hz]
  field_simp

/-- The two incident edges span the supporting plane. Away from the facet
the exposing functional has a strict drop, so all determinants have one sign. -/
theorem support {P K : Set E} (_h : IsPolytope P) (d : dim P = 3)
    (x : Vert P) (a b : Nbr x) (ne : a ≠ b) (fk : Facet P K)
    (hx : x.val ∈ K) (ha : a.val.val ∈ K) (hb : b.val.val ∈ K) :
    K ⊆ affineSpan ℝ ({x.val,a.val.val,b.val.val} : Set E) ∧
    ∃ s : ℝ, ∀ y ∈ P, y ∉ K → 0 < s * det (normalize (a.val.val - x.val))
      (normalize (b.val.val - x.val)) (normalize (y - x.val)) := by
  obtain ⟨⟨_, c, hc⟩, dk⟩ := fk
  have cn : c ≠ 0 := by
    intro e
    have kp : K = P := by rw [hc, e]; simp
    rw [kp, d] at dk
    contradiction
  have mx := hx
  rw [hc] at mx
  have vanish (y : E) (hy : y ∈ K) : c (y - x.val) = 0 := by
    rw [hc] at hy
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (mx.2 _ hy.1) (hy.2 _ mx.1)
  have li := independent x a b ne
  have hu : a.val.val - x.val ≠ 0 := sub_ne_zero.mpr a.property.1.symm
  have hv : b.val.val - x.val ≠ 0 := sub_ne_zero.mpr b.property.1.symm
  constructor
  · let T : Set E := {x.val,a.val.val,b.val.val}
    have hxt : x.val ∈ T := by simp [T]
    have sub : LinearMap.ker c ≤ vectorSpan ℝ T := by
      rw [← plane li cn (vanish _ ha) (vanish _ hb)]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact vsub_mem_vectorSpan ℝ (show a.val.val ∈ T by simp [T]) hxt
      · exact vsub_mem_vectorSpan ℝ (show b.val.val ∈ T by simp [T]) hxt
    intro y hy
    change y ∈ affineSpan ℝ T
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hxt),
      direction_affineSpan]
    exact sub (LinearMap.mem_ker.mpr (vanish _ hy))
  · obtain ⟨s, hs⟩ := propVol hu li cn (vanish _ ha) (vanish _ hb)
    refine ⟨s, fun y hy out => ?_⟩
    have ny : y - x.val ≠ 0 := sub_ne_zero.mpr (fun e => out (e.symm ▸ hx))
    have lt : c y < c x.val := by
      apply lt_of_le_of_ne (mx.2 _ hy)
      intro e
      apply out
      rw [hc]
      exact ⟨hy, fun z hz => (mx.2 z hz).trans e.ge⟩
    have pos : 0 < s * det (a.val.val - x.val) (b.val.val - x.val) (y - x.val) := by
      rw [hs, map_sub]
      linarith
    have normDet (u v w : E) : s * det (normalize u) (normalize v) (normalize w) =
        ‖u‖⁻¹ * ‖v‖⁻¹ * ‖w‖⁻¹ * (s * det u v w) := by
      simp only [NormedSpace.normalize, det_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [normDet]
    exact mul_pos (mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu))
      (inv_pos.mpr (norm_pos_iff.mpr hv))) (inv_pos.mpr (norm_pos_iff.mpr ny))) pos

end
end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Support
