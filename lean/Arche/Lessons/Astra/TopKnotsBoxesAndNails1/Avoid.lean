import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power

namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Avoid

open Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power
open scoped unitInterval Topology
open Filter

/-- Homogeneous equation for directions from p which see the ring.
It also works when p belongs to the plane: in this case the
exceptional cone degenerates to the entire plane. -/
private noncomputable def proj (A : Power.Circle) (p : E) : E →ₗ[ℝ] E :=
  A.f.smulRight (p-A.c) - A.f (p-A.c) • LinearMap.id

private noncomputable def cone (A : Power.Circle) (p v : E) : ℝ :=
  ‖proj A p v‖^2 - A.f v ^ 2 * A.r^2

private lemma scale (A : Power.Circle) (p v : E) (t : ℝ) :
    cone A p (t • v) = t^2 * cone A p v := by
  simp only [cone, map_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow, sq_abs]
  ring

private lemma meet (A : Power.Circle) (p v : E) (h : p + v ∈ A.ring) :
    cone A p v = 0 := by
  have e : A.f (p - A.c) + A.f v = 0 := by
    rw [← map_add, sub_add_eq_add_sub]
    exact h.1
  have hp : proj A p v = A.f v • (p+v-A.c) := by
    change A.f v • (p-A.c) - A.f (p-A.c) • v = _
    rw [eq_neg_of_add_eq_zero_left e]
    module
  rw [cone, hp, norm_smul, h.2, Real.norm_eq_abs, mul_pow, sq_abs, sub_self]

private lemma safe (A : Power.Circle) {p y : E} (hp : p ∉ A.ring) (hy : cone A p (y-p) ≠ 0)
    {z : E} (hz : z ∈ segment ℝ p y) : z ∉ A.ring := by
  rw [segment_eq_image] at hz
  obtain ⟨t,_,rfl⟩ := hz
  change (1-t) • p + t • y ∉ A.ring
  rw [show (1-t) • p + t • y = p + t • (y-p) by module]
  intro h
  have e := meet A p _ h
  rw [scale] at e
  have ht := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_right hy)
  apply hp
  simpa [ht] using h

private lemma nonvanishing (A : Power.Circle) (p : E) (hp : p ∉ A.ring) :
    ∃ v, cone A p v ≠ 0 := by
  by_cases h : A.f (p-A.c) = 0
  · have hn : ‖p-A.c‖ ≠ A.r := fun e => hp ⟨h,e⟩
    obtain ⟨v,hv⟩ : ∃ v, A.f v ≠ 0 := by
      by_contra! he
      exact A.nonzero (LinearMap.ext he)
    have he : ‖p-A.c‖^2 ≠ A.r^2 := by
      intro e
      apply hn
      nlinarith [norm_nonneg (p-A.c), A.pos]
    refine ⟨v,?_⟩
    have hv' : proj A p v = A.f v • (p-A.c) := by
      change A.f v • (p-A.c) - A.f (p-A.c) • v = _
      rw [h,zero_smul,sub_zero]
    rw [cone,hv',norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ hv) (sub_ne_zero.mpr he)
  · refine ⟨p-A.c,?_⟩
    have e : proj A p (p-A.c) = 0 := sub_self (A.f (p-A.c) • (p-A.c))
    rw [cone,e,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ A.pos.ne'))

private lemma law (A : Power.Circle) (p v w : E) :
    cone A p (v+w) + cone A p (v-w) = 2*(cone A p v + cone A p w) := by
  simp only [cone,map_add,map_sub]
  linear_combination parallelogram_law_with_norm ℝ (proj A p v) (proj A p w)

private noncomputable def good (A : Power.Circle) (p : E) := {y | cone A p (y-p) ≠ 0}

private lemma op (A : Power.Circle) (p : E) : IsOpen (good A p) := by
  have hc := (proj A p).continuous_of_finiteDimensional
  have hf := A.f.continuous_of_finiteDimensional
  unfold good cone
  exact isOpen_ne_fun (by fun_prop) continuous_const

/-- If an open set lay in the cone, taking a small step from an interior
point in both directions along v would force the quadratic to vanish at v. -/
private lemma dens (A : Power.Circle) (p : E) (hp : p ∉ A.ring) : Dense (good A p) := by
  obtain ⟨v,hv⟩ := nonvanishing A p hp
  rw [dense_iff_inter_open]
  rintro U hu ⟨x,hx⟩
  by_contra h
  have zero (y) (hy : y ∈ U) : cone A p (y-p) = 0 :=
    Classical.byContradiction fun he => h ⟨y,hy,he⟩
  have ev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U ∧ x - t • v ∈ U := by
    apply (IsOpen.inter (hu.preimage (show Continuous (fun t : ℝ => x + t • v) by fun_prop))
      (hu.preimage (show Continuous (fun t : ℝ => x - t • v) by fun_prop))).eventually_mem
    simp [hx]
  obtain ⟨t,⟨ha,hb⟩,ht⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have e := law A p (x-p) (t • v)
  rw [sub_add_eq_add_sub,sub_right_comm,zero _ ha,zero _ hb,zero _ hx,scale] at e
  exact mul_ne_zero (pow_ne_zero 2 ht.ne') hv (by linarith)

/-- Step 6: a two-segment path through a vertex outside all the cones. -/
theorem avoid {ι : Type} [Finite ι] (A : ι → Power.Circle) (p q : E)
    (hp : ∀ i, p ∉ (A i).ring) (hq : ∀ i, q ∉ (A i).ring) :
    ∃ f : I → E, Continuous f ∧ f 0 = p ∧ f 1 = q ∧ ∀ t i, f t ∉ (A i).ring := by
  have h := dense_iInter_of_isOpen (fun i => (op (A i) p).inter (op (A i) q))
    (fun i => (dens (A i) p (hp i)).inter_of_isOpen_left
      (dens (A i) q (hq i)) (op (A i) p))
  obtain ⟨y,hy⟩ := h.nonempty
  let f := (Path.segment p y).trans (Path.segment y q)
  refine ⟨f,f.continuous,f.source,f.target,?_⟩
  intro t i
  have ht : f t ∈ Set.range f := Set.mem_range_self t
  rw [show Set.range f = segment ℝ p y ∪ segment ℝ q y by
    unfold f
    rw [Path.trans_range,Path.range_segment,Path.range_segment,segment_symm ℝ y q]] at ht
  obtain ⟨h₁,h₂⟩ := Set.mem_iInter.mp hy i
  exact ht.elim (safe _ (hp i) h₁) (safe _ (hq i) h₂)

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Avoid
