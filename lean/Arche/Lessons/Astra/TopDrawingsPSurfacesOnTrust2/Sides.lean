import Mathlib
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Sides
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radial (y p : E) := ‖p-y‖⁻¹ • (p-y)

lemma along (p y : E) {t : ℝ} (ht : 0 < t) :
    radial y (y + t • (p-y)) = radial y p := by
  rw [radial, add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    mul_inv_rev, mul_smul, inv_smul_smul₀ ht.ne']
  rfl

set_option maxHeartbeats 600000 in
theorem kernel (p y : E) (h : p ≠ y) (v : E) :
    fderiv ℝ (radial y) p v = 0 ↔ v ∈ Submodule.span ℝ {p-y} := by
  have hp := sub_ne_zero.mpr h
  have hn : DifferentiableAt ℝ (fun x : E => ‖x-y‖) p :=
    (differentiableAt_id.sub_const y).norm ℝ hp
  have hi := (hn.inv (norm_ne_zero_iff.mpr hp)).hasFDerivAt
  have hs := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const y
  have he : HasFDerivAt (radial y) _ p := hi.smul hs
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hv
    rw [he.fderiv] at hv
    let D := fderiv ℝ (fun x : E => ‖x-y‖⁻¹) p
    change ‖p-y‖⁻¹ • v + D v • (p-y) = 0 at hv
    refine ⟨‖p-y‖ * -D v,?_⟩
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left hv,smul_inv_smul₀ (norm_ne_zero_iff.mpr hp)]
  · rintro ⟨a,rfl⟩
    have hd : HasDerivAt (fun t : ℝ => y + t • (p-y)) (p-y) 1 := by
      simpa using ((hasDerivAt_id' (1:ℝ)).smul_const (p-y)).const_add y
    have hr : HasFDerivAt (radial y) (fderiv ℝ (radial y) p) ((fun t : ℝ => y + t • (p-y)) 1) := by
      simpa using he.differentiableAt.hasFDerivAt
    have hc := HasFDerivAt.comp_hasDerivAt (l := radial y) (f := fun t : ℝ => y + t • (p-y)) (l' := fderiv ℝ (radial y) p) 1 hr hd
    have e : radial y ∘ (fun t : ℝ => y + t • (p-y)) =ᶠ[𝓝 1] fun _ => radial y p := by
      filter_upwards [lt_mem_nhds zero_lt_one] with t ht using along p y ht
    rw [map_smul, hc.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e),smul_zero]

def hits (M : Set E) (y u : E) := {p ∈ M | ∃ t : ℝ, 0 < t ∧ y + t • u = p}

theorem fibre (M : Set E) (y u : E) (hu : ‖u‖ = 1) :
    M ∩ radial y ⁻¹' {u} = hits M y u := by
  ext p
  constructor
  · rintro ⟨hp,h⟩
    change radial y p = u at h
    have ne : p-y ≠ 0 := by
      intro e
      simp [← h,radial,e] at hu
    exact ⟨hp, ‖p-y‖,norm_pos_iff.mpr ne,by
      rw [← h,radial,smul_inv_smul₀ (norm_ne_zero_iff.mpr ne),add_sub_cancel]⟩
  · rintro ⟨hp,t,ht,rfl⟩
    refine ⟨hp,?_⟩
    change radial y _ = u
    rw [radial,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos ht,
      inv_smul_smul₀ ht.ne']
theorem crossing (M : Set E) (q u : E) (hq : q ∈ M) (hu : u ≠ 0)
    (s : ℝ) (hs : 0 < s)
    (isolated : ∀ t ∈ Icc (-s) s, q + t • u ∈ M → t = 0)
    (fin : (hits M (q + s • u) u).Finite) :
    (hits M (q - s • u) u).ncard % 2 ≠ (hits M (q + s • u) u).ncard % 2 := by
  have eq : hits M (q - s • u) u = insert q (hits M (q + s • u) u) := by
    ext p
    constructor
    · rintro ⟨hp,t,ht,rfl⟩
      have e : q - s • u + t • u = q + (t-s) • u := by module
      rw [e] at hp ⊢
      by_cases h : t-s ≤ s
      · rw [isolated (t-s) ⟨by linarith,h⟩ (hp),zero_smul,add_zero]
        exact mem_insert _ _
      · exact Or.inr ⟨hp,t-s-s,by linarith,by
          module⟩
    · rintro (rfl|⟨hp,t,ht,rfl⟩)
      · exact ⟨hq,s,hs,sub_add_cancel _ _⟩
      · exact ⟨hp,s+(s+t),by positivity,by module⟩
  have ne : q ∉ hits M (q + s • u) u := by
    rintro ⟨_,t,ht,h⟩
    rw [add_assoc, ← add_smul, add_eq_left] at h
    exact (smul_ne_zero (add_pos hs ht).ne' hu) h
  rw [eq, ncard_insert_of_notMem ne fin]
  omega

/-- From q-u outside the unit sphere, the tangent ray hits q once
and the opposite ray misses. This is why regularity matters. -/
theorem tangent (q u : E) (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (ho : inner ℝ q u = 0) :
    q - u ∉ Metric.sphere (0:E) 1 ∧
    hits (Metric.sphere (0:E) 1) (q-u) u = {q} ∧
    hits (Metric.sphere (0:E) 1) (q-u) (-u) = ∅ := by
  have unique (t : ℝ) (ht : q-u + t • u ∈ Metric.sphere (0:E) 1) : t = 1 := by
    rw [Metric.mem_sphere,dist_zero_right,show q-u + t • u = q + (t-1) • u by module] at ht
    have h := norm_add_sq_real q ((t-1) • u)
    rw [ht,hq,real_inner_smul_right,ho,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs] at h
    nlinarith
  refine ⟨fun h => zero_ne_one (unique 0 (by simpa using h)),?_,?_⟩
  · ext x
    constructor
    · rintro ⟨h,t,_,rfl⟩
      simp [unique t h]
    · rintro rfl
      exact ⟨by simpa using hq,1,one_pos,by simp⟩
  · apply eq_empty_of_forall_notMem
    rintro x ⟨h,t,ht,rfl⟩
    have := unique (-t) (by simpa using h)
    linarith

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Sides
