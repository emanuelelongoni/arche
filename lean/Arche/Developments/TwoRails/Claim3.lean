import Arche.Lessons.First.G1Infinity.TwoEnds
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.infinity.height.two-rails`, stated in the section "One end
or two?" and in its pause.

From the certificate of `geo.infinity.false-two-ends.witness`: `IsLine K F` says that `F = P + Kv`
with `v ≠ 0`. For the plane `ℝ²` the set `extend F` is the line `F` with its new points, the
half-directions in which one can run along `F`; a half-direction is a vector `v ≠ 0` up to a positive
factor, Mathlib's `Module.Ray`. The same with one new point for each direction `Kv`, a point of
`ℙ(V)`, is defined here for every field.
-/

open Module LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Meet (flat mem_flat self_mem_flat flat_eq_of_mem vsub_mem)
open Arche.Lessons.First.G1Infinity.TwoEnds (IsLine Plane extend parallel_twice_others_once
  ray_ne_neg)

section OnePoint
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The directions `Kw` of the line `F`: with a point `P` the line contains `P + u` for all `u` in
`Kw`. -/
def directions (F : Set V) : Set (ℙ K V) := {p | ∀ P ∈ F, ∀ u ∈ p.submodule, u +ᵥ P ∈ F}

/-- The line `F` with one new point for its direction. -/
def extendOne (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (F : Set V) :
    Set (V ⊕ ℙ K V) := Sum.inl '' F ∪ Sum.inr '' directions F

/-- The line `P + Kv` has exactly the direction `Kv`. -/
theorem directions_line (P : V) {v : V} (hv : v ≠ 0) :
    directions (flat P (K ∙ v)) = {Projectivization.mk K v hv} := by
  ext p
  induction p using Projectivization.ind with
  | h w hw =>
    rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff', ← Submodule.mem_span_singleton]
    constructor
    · intro h
      have := h P (self_mem_flat P _) w (by
        rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self w)
      simpa using mem_flat.1 this
    · intro h Q hQ u hu
      rw [Projectivization.submodule_mk] at hu
      rw [flat_eq_of_mem hQ]
      exact ⟨u, (Submodule.span_singleton_le_iff_mem _ _).2 h hu, rfl⟩

theorem extendOne_inter (F G : Set V) :
    extendOne K F ∩ extendOne K G =
      Sum.inl '' (F ∩ G) ∪ Sum.inr '' (directions F ∩ directions G) := by
  ext p
  rcases p with p | r <;> simp [extendOne]

/-- In a plane, any two different lines with one new point each have exactly one common point. -/
theorem one_common_point (hV : finrank K V = 2) {F G : Set V} (hF : IsLine K F) (hG : IsLine K G)
    (hne : F ≠ G) : ∃! p, p ∈ extendOne K F ∩ extendOne K G := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  rw [extendOne_inter, directions_line P hv, directions_line Q hw]
  by_cases h : Projectivization.mk K v hv = Projectivization.mk K w hw
  · -- the same direction: no old common point
    have hs : K ∙ v = K ∙ w := by
      rw [← Projectivization.submodule_mk v hv, h, Projectivization.submodule_mk]
    have h0 : flat P (K ∙ v) ∩ flat Q (K ∙ w) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun R hR => hne ?_
      rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, hs]
    rw [h0, h]
    exact ⟨Sum.inr (Projectivization.mk K w hw), by simp, by simp⟩
  · -- different directions: one old common point and no new one
    have zero : (K ∙ v) ⊓ (K ∙ w) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => by_contra fun h0 => h ?_
      have key : ∀ {x : V} (hx : x ≠ 0), u ∈ K ∙ x →
          Projectivization.mk K u h0 = Projectivization.mk K x hx := fun hx hu =>
        (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 (Submodule.mem_span_singleton.1 hu)
      exact (key hv hu.1).symm.trans (key hw hu.2)
    have hs : K ∙ v ≠ K ∙ w := by
      intro e
      rw [← e, inf_idem] at zero
      exact hv (Submodule.span_singleton_eq_bot.1 zero)
    obtain ⟨R, hR⟩ : (flat P (K ∙ v) ∩ flat Q (K ∙ w)).Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h0 => hs
        ((Arche.Lessons.First.G1Affine.Meet.what_is_true P Q _ _).2.1 hV
          (finrank_span_singleton hv) (finrank_span_singleton hw) h0)
    have one : flat P (K ∙ v) ∩ flat Q (K ∙ w) = {R} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hR, fun S hS => vsub_eq_zero_iff_eq.1 ?_⟩
      exact (Submodule.eq_bot_iff _).1 zero _ ⟨vsub_mem hR.1 hS.1, vsub_mem hR.2 hS.2⟩
    have none : ({Projectivization.mk K v hv} : Set (ℙ K V)) ∩ {Projectivization.mk K w hw} = ∅ :=
      Set.singleton_inter_eq_empty.2 h
    rw [one, none]
    exact ⟨Sum.inl R, by simp, by simp⟩

end OnePoint

/-- Two lines of `ℝ²` cross: they are different and have a common point. -/
def Cross (F G : Set Plane) : Prop := F ≠ G ∧ (F ∩ G).Nonempty

/-- Two different lines of `ℝ²` are parallel: they have no common point. -/
def Apart (F G : Set Plane) : Prop := F ∩ G = ∅

/-- Lines with two new points each: one common point if they cross, two if they are parallel. -/
theorem two_ends {F G : Set Plane} (hF : IsLine ℝ F) (hG : IsLine ℝ G) :
    (Cross F G → (extend F ∩ extend G).ncard = 1) ∧
    (Apart F G → (extend F ∩ extend G).ncard = 2) := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  obtain ⟨par, cross⟩ := parallel_twice_others_once P Q hv hw
  constructor
  · rintro ⟨hne, R, hR⟩
    obtain ⟨S, hS⟩ := cross fun h => hne (by rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, h])
    rw [hS, Set.ncard_singleton]
  · intro h
    have hdim : finrank ℝ Plane = 2 := by rw [finrank_prod, finrank_self]
    have hs := (Arche.Lessons.First.G1Affine.Meet.what_is_true P Q _ _).2.1 hdim
      (finrank_span_singleton hv) (finrank_span_singleton hw) h
    have hne : flat P (ℝ ∙ v) ≠ flat Q (ℝ ∙ w) := by
      intro e
      rw [Apart, ← e, Set.inter_self] at h
      exact (h ▸ self_mem_flat P (ℝ ∙ v) : P ∈ (∅ : Set Plane))
    rw [par hs hne, Set.ncard_pair fun e => ray_ne_neg hv (Sum.inr_injective e)]

/-- The space `ℝ³` with the usual length. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The half-line from `0` through `v`, without its end `0`: the positive multiples of `v`. -/
def halfLine (v : Space) : Set Space := {w | ∃ t : ℝ, 0 < t ∧ w = t • v}

/-- The half-line through `v ≠ 0` contains exactly one point of the unit sphere. -/
theorem halfLine_sphere {v : Space} (hv : v ≠ 0) :
    halfLine v ∩ Metric.sphere 0 1 = {‖v‖⁻¹ • v} := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  ext w
  rw [Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [norm_smul, Real.norm_of_nonneg ht.le] at h
    rw [eq_inv_of_mul_eq_one_left h]
  · rintro rfl
    refine ⟨⟨_, inv_pos.2 hn, rfl⟩, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

/-- Sending a point of the unit sphere to its half-line is a bijection onto the half-lines. -/
theorem sphere_bijOn :
    Set.BijOn halfLine (Metric.sphere 0 1) {H | ∃ v : Space, v ≠ 0 ∧ H = halfLine v} := by
  have ne : ∀ u ∈ Metric.sphere (0 : Space) 1, u ≠ 0 := by
    rintro _ hu rfl
    simp at hu
  have self : ∀ u : Space, u ∈ halfLine u := fun u => ⟨1, one_pos, (one_smul ℝ u).symm⟩
  refine ⟨fun u hu => ⟨u, ne u hu, rfl⟩, fun u hu w hw e => ?_, ?_⟩
  · have h1 : u ∈ halfLine w ∩ Metric.sphere 0 1 := ⟨e ▸ self u, hu⟩
    have h2 : w ∈ halfLine w ∩ Metric.sphere 0 1 := ⟨self w, hw⟩
    rw [halfLine_sphere (ne w hw)] at h1 h2
    exact h1.trans h2.symm
  · rintro _ ⟨v, hv, rfl⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ halfLine v ∩ Metric.sphere 0 1 := by
      rw [halfLine_sphere hv]; rfl
    refine ⟨_, hu.2, ?_⟩
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * ‖v‖⁻¹, mul_pos ht (inv_pos.2 hn), smul_smul _ _ _⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * ‖v‖, mul_pos ht hn, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]⟩

/-- The claim `m3`. -/
theorem certificate :
    -- two new points for each line of `ℝ²`: two different lines that cross have exactly one common
    -- point, two different parallel lines exactly two
    (∀ F G : Set Plane, IsLine ℝ F → IsLine ℝ G →
      (Cross F G → (extend F ∩ extend G).ncard = 1) ∧
      (Apart F G → (extend F ∩ extend G).ncard = 2)) ∧
    -- one new point for each direction `Kv`, over any field: any two different lines of `K²` have
    -- exactly one common point
    (∀ (K : Type*) [Field K] (F G : Set (K × K)), IsLine K F → IsLine K G → F ≠ G →
      ∃! p, p ∈ extendOne K F ∩ extendOne K G) ∧
    -- each half-line from `0` in `ℝ³` contains exactly one point of the unit sphere, and in this way
    -- the half-lines correspond to the points of the sphere
    ((∀ v : Space, v ≠ 0 → ∃! u, u ∈ halfLine v ∩ Metric.sphere 0 1) ∧
      Set.BijOn halfLine (Metric.sphere 0 1) {H | ∃ v : Space, v ≠ 0 ∧ H = halfLine v}) := by
  refine ⟨fun F G hF hG => two_ends hF hG, fun K _ F G hF hG hne => ?_, fun v hv => ?_,
    sphere_bijOn⟩
  · exact one_common_point (by rw [finrank_prod, finrank_self]) hF hG hne
  · rw [halfLine_sphere hv]
    exact ⟨_, rfl, fun _ h => h⟩

end Arche.Developments.TwoRails.Claim3
