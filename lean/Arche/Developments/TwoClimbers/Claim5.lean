import Arche.Developments.TwoClimbers.Claim2
import Arche.Developments.TwoClimbers.Claim3

set_option autoImplicit false

namespace Arche.Developments.TwoClimbers.Claim5

/-!
Certificate for the claim `m5` of `dev.top.limits.pushout.factor.two-climbers`, the three problems.
-/

open Set Function Topology
open Arche.Lessons.First.W4Topology.GluedCircle (I S1 glued quotient_of_compact)
open Arche.Developments.TwoClimbers.Claim2 (matching)
open Arche.Developments.TwoClimbers.Claim3
open Arche.Developments.TwoClimbers.Claim4 (seam Glued left right recognise ker_of_injective factor)

/-! ### An old friend -/

/-- The matching pairs of `f` and the inclusion of `A` are the points of `f⁻¹(A)`. -/
def friend {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z} (hf : Continuous f)
    (A : Set Z) : matching f ((↑) : A → Z) ≃ₜ f ⁻¹' A where
  toFun p := ⟨p.1.1, by
    have h : f p.1.1 = p.1.2 := p.2
    rw [mem_preimage, h]
    exact p.1.2.2⟩
  invFun x := ⟨(x.1, ⟨f x.1, x.2⟩), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext p.2))
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.prodMk
    ((hf.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _

/-! ### However you turn the rims -/

/-- `r z = r' z'` only if `r = r'`, and `z = z'` unless `r = 0`. -/
theorem scale_eq {q q' : I × S1} (h : scale q = scale q') :
    q.1 = q'.1 ∧ ((q.1 : ℝ) = 0 ∨ q.2 = q'.2) := by
  have h1 : (q.1 : ℝ) ^ 2 = (q'.1 : ℝ) ^ 2 := by rw [← scale_sq, ← scale_sq, h]
  have h2 : (q.1 : ℝ) = q'.1 := (sq_eq_sq₀ q.1.2.1 q'.1.2.1).1 h1
  refine ⟨Subtype.ext h2, or_iff_not_imp_left.2 fun h0 => ?_⟩
  have h3 : (q.1 : ℝ) * q.2.1.1 = q'.1 * q'.2.1.1 := congrArg (fun p : D => p.1.1) h
  have h4 : (q.1 : ℝ) * q.2.1.2 = q'.1 * q'.2.1.2 := congrArg (fun p : D => p.1.2) h
  rw [← h2] at h3 h4
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ h0 h3) (mul_left_cancel₀ h0 h4))

/-- The map `r z ↦ r h(z)` is well defined and continuous. -/
theorem extend {h : S1 → S1} (hh : Continuous h) :
    ∃! H : D → D, Continuous H ∧ ∀ r z, H (scale (r, z)) = scale (r, h z) := by
  have hq := quotient_of_compact continuous_scale surjective_scale
  have hc : Continuous fun q : I × S1 => scale (q.1, h q.2) :=
    continuous_scale.comp (continuous_fst.prodMk (hh.comp continuous_snd))
  have hw (q q' : I × S1) (e : scale q = scale q') : scale (q.1, h q.2) = scale (q'.1, h q'.2) := by
    obtain ⟨h1, h2 | h2⟩ := scale_eq e
    · rw [← h1]
      apply Subtype.ext
      simp only [scale, h2, zero_mul]
    · rw [h1, h2]
  choose s hs using surjective_scale
  have hH (q : I × S1) : scale ((s (scale q)).1, h (s (scale q)).2) = scale (q.1, h q.2) :=
    hw _ _ (hs _)
  refine ⟨fun p => scale ((s p).1, h (s p).2), ⟨?_, fun r z => hH (r, z)⟩, fun H hH' => ?_⟩
  · rw [hq.continuous_iff]
    exact hc.congr fun q => (hH q).symm
  · funext p
    rw [← hs p, hH, hH'.2]

theorem scale_one (z : S1) : scale (1, z) = rim z :=
  Subtype.ext (Prod.ext (one_mul _) (one_mul _))

/-- With a homeomorphism `h` it is a homeomorphism of the disc, whose inverse comes from `h⁻¹`. -/
theorem extend_homeo (h : S1 ≃ₜ S1) :
    ∃ H : D ≃ₜ D, ∀ r z, H (scale (r, z)) = scale (r, h z) := by
  obtain ⟨H, ⟨hc, hH⟩, -⟩ := extend h.continuous
  obtain ⟨K, ⟨kc, hK⟩, -⟩ := extend h.symm.continuous
  refine ⟨⟨⟨H, K, fun p => ?_, fun p => ?_⟩, hc, kc⟩, hH⟩
  · obtain ⟨⟨r, z⟩, rfl⟩ := surjective_scale p
    rw [hH, hK, h.symm_apply_apply]
  · obtain ⟨⟨r, z⟩, rfl⟩ := surjective_scale p
    rw [hK, hH, h.apply_symm_apply]

/-- The two discs with turned rims are the sphere. -/
theorem twisted (h : S1 ≃ₜ S1) (H : D ≃ₜ D) (hH : ∀ z, H (rim z) = rim (h z)) :
    ∃ k : Glued rim (rim ∘ h) ≃ₜ Sphere, (∀ p, k (left _ _ p) = upper (H p)) ∧
      ∀ p, k (right _ _ p) = lower p := by
  refine recognise (a := upper ∘ H) (b := lower) (continuous_upper.comp H.continuous)
    continuous_lower (fun z => ?_) (fun w => (halves_cover w).imp_left ?_)
    (ker_of_injective (injective_upper.comp H.injective) injective_lower fun p q e => ?_)
  · exact (upper_eq_lower _ _).2 ⟨hH z, by rw [hH]; exact onRim_rim _⟩
  · rintro ⟨p, rfl⟩
    exact ⟨H.symm p, congrArg upper (H.apply_symm_apply p)⟩
  · obtain ⟨e1, e2⟩ := (upper_eq_lower (H p) q).1 e
    obtain ⟨z, hz⟩ := (onRim_iff _).1 e2
    have hp : rim (h.symm z) = p := H.injective (by rw [hH, h.apply_symm_apply, hz])
    exact ⟨h.symm z, hp, by rw [comp_apply, h.apply_symm_apply, hz, e1]⟩

/-! ### Is a space glued from its parts? -/

section
variable {X : Type*} [TopologicalSpace X] (A B : Set X)

/-- The parts `A` and `B` glued along `A ∩ B`. -/
abbrev FromParts : Type _ :=
  Glued (fun z : (A ∩ B : Set X) => (⟨z, z.2.1⟩ : A)) fun z : (A ∩ B : Set X) => (⟨z, z.2.2⟩ : B)

variable {A B}

/-- The map from the glued space to `X` that sends each point to itself. -/
def IsNatural (v : FromParts A B → X) : Prop :=
  (∀ x : A, v (left _ _ x) = x) ∧ ∀ y : B, v (right _ _ y) = y

omit [TopologicalSpace X] in
theorem parts_iff (p q : A ⊕ B) : seam (fun z : (A ∩ B : Set X) => (⟨z, z.2.1⟩ : A))
    (fun z : (A ∩ B : Set X) => (⟨z, z.2.2⟩ : B)) p q ↔
      Sum.elim ((↑) : A → X) ((↑) : B → X) p = Sum.elim (↑) (↑) q :=
  ⟨Claim4.seam_value (a := ((↑) : A → X)) (b := ((↑) : B → X)) fun _ => rfl,
    ker_of_injective Subtype.val_injective Subtype.val_injective
      (fun x y h => ⟨⟨x, x.2, h ▸ y.2⟩, rfl, Subtype.ext h⟩) p q⟩

theorem natural : ∃! v : FromParts A B → X, IsNatural v := by
  obtain ⟨v, h1, h2, -, h4⟩ := factor (fun z : (A ∩ B : Set X) => (⟨z, z.2.1⟩ : A))
    (fun z : (A ∩ B : Set X) => (⟨z, z.2.2⟩ : B)) continuous_subtypeVal continuous_subtypeVal
    fun _ => rfl
  exact ⟨v, ⟨h1, h2⟩, fun v' h => h4 v' h.1 h.2⟩

theorem natural_continuous {v : FromParts A B → X} (hv : IsNatural v) : Continuous v := by
  obtain ⟨v', h1, h2, h3, h4⟩ := factor (fun z : (A ∩ B : Set X) => (⟨z, z.2.1⟩ : A))
    (fun z : (A ∩ B : Set X) => (⟨z, z.2.2⟩ : B)) continuous_subtypeVal continuous_subtypeVal
    fun _ => rfl
  exact h4 v hv.1 hv.2 ▸ h3

omit [TopologicalSpace X] in
theorem natural_bijective (hX : A ∪ B = univ) {v : FromParts A B → X} (hv : IsNatural v) :
    Bijective v := by
  have hv' (p : A ⊕ B) : v (Quotient.mk _ p) = Sum.elim ((↑) : A → X) ((↑) : B → X) p := by
    rcases p with x | y
    exacts [hv.1 x, hv.2 y]
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quotient.sound ((parts_iff p q).2 ((hv' p).symm.trans (h.trans (hv' q))))
  · intro x
    rcases hX ▸ mem_univ x with h | h
    exacts [⟨_, hv.1 ⟨x, h⟩⟩, ⟨_, hv.2 ⟨x, h⟩⟩]

theorem natural_homeo (hX : A ∪ B = univ) (hA : IsClosed A) (hB : IsClosed B)
    {v : FromParts A B → X} (hv : IsNatural v) : ∃ k : FromParts A B ≃ₜ X, ⇑k = v := by
  have hs : Surjective (Sum.elim ((↑) : A → X) ((↑) : B → X)) := fun x => by
    rcases hX ▸ mem_univ x with h | h
    exacts [⟨Sum.inl ⟨x, h⟩, rfl⟩, ⟨Sum.inr ⟨x, h⟩, rfl⟩]
  have hc : IsClosedMap (Sum.elim ((↑) : A → X) ((↑) : B → X)) :=
    hA.isClosedMap_subtypeVal.sumElim hB.isClosedMap_subtypeVal
  obtain ⟨k, hk⟩ := glued (hc.isQuotientMap (continuous_subtypeVal.sumElim continuous_subtypeVal) hs)
    _ parts_iff
  exact ⟨k, natural.unique ⟨fun x => hk (Sum.inl x), fun y => hk (Sum.inr y)⟩ hv⟩

end

/-- In the line cut into `x ≤ 0` and `x > 0` the classes of the first part form an open set. -/
theorem not_homeo {v : FromParts (Iic (0 : ℝ)) (Ioi 0) → ℝ} (hv : IsNatural v) :
    ¬ ∃ k : FromParts (Iic (0 : ℝ)) (Ioi 0) ≃ₜ ℝ, ⇑k = v := by
  rintro ⟨k, rfl⟩
  have ho : IsOpen (k ⁻¹' Iic 0) := by
    refine isOpen_sum_iff.2 ⟨?_, ?_⟩
    · convert isOpen_univ
      exact eq_univ_of_forall fun x => (hv.1 x).le.trans x.2
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun y h => absurd ((hv.2 y).ge.trans h) (not_le.2 y.2)
  have h := (k.isOpen_preimage).1 ho
  have hi := h.interior_eq
  rw [interior_Iic] at hi
  exact absurd (hi ▸ self_mem_Iic : (0 : ℝ) ∈ Iio 0) self_notMem_Iio

/-- `m5`. -/
theorem certificate :
    -- (1) an old friend, and the fibre over one point
    (∀ (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] (f : X → Z), Continuous f →
      (∀ A : Set Z, ∃ k : matching f ((↑) : A → Z) ≃ₜ f ⁻¹' A, ∀ p, (k p : X) = p.1.1) ∧
      ∀ z : Z, ∃ k : matching f ((↑) : ({z} : Set Z) → Z) ≃ₜ {x // f x = z},
        ∀ p, (k p : X) = p.1.1) ∧
    -- (2) however you turn the rims; `scale (r, z)` is the point `r z`
    ((∀ r z, (scale (r, z) : ℝ × ℝ) = ((r : ℝ) * z.1.1, (r : ℝ) * z.1.2)) ∧
      (∀ p : D, (p : ℝ × ℝ) ≠ (0, 0) → ∃! q : I × S1, 0 < (q.1 : ℝ) ∧ scale q = p) ∧
      ∀ h : S1 ≃ₜ S1,
        (∃! H : D → D, ∀ r z, H (scale (r, z)) = scale (r, h z)) ∧
        ∀ H : D → D, (∀ r z, H (scale (r, z)) = scale (r, h z)) →
          (∃ K : D ≃ₜ D, ⇑K = H) ∧ (∀ z, H (rim z) = rim (h z)) ∧
          ∃ k : Glued rim (rim ∘ h) ≃ₜ Sphere, (∀ p, k (left _ _ p) = upper (H p)) ∧
            ∀ p, k (right _ _ p) = lower p) ∧
    -- (3) a space and its parts
    (∀ (X : Type*) [TopologicalSpace X] (A B : Set X), A ∪ B = univ →
      (∃! v : FromParts A B → X, IsNatural v) ∧
      ∀ v : FromParts A B → X, IsNatural v → Continuous v ∧ Bijective v ∧
        (IsClosed A → IsClosed B → ∃ k : FromParts A B ≃ₜ X, ⇑k = v)) ∧
    (Iic (0 : ℝ) ∪ Ioi 0 = univ ∧ ∀ v : FromParts (Iic (0 : ℝ)) (Ioi 0) → ℝ, IsNatural v →
      ¬ ∃ k : FromParts (Iic (0 : ℝ)) (Ioi 0) ≃ₜ ℝ, ⇑k = v) := by
  refine ⟨fun X Z _ _ f hf => ⟨fun A => ⟨friend hf A, fun _ => rfl⟩,
      fun z => ⟨friend hf {z}, fun _ => rfl⟩⟩, ⟨fun _ _ => rfl, fun p hp => ?_, fun h => ?_⟩,
    fun X _ A B hX => ⟨natural, fun v hv => ⟨natural_continuous hv, natural_bijective hX hv,
      fun hA hB => natural_homeo hX hA hB hv⟩⟩, Iic_union_Ioi, fun v hv => not_homeo hv⟩
  · obtain ⟨q, rfl⟩ := surjective_scale p
    have h0 : (q.1 : ℝ) ≠ 0 := fun h => hp (by simp only [scale, h, zero_mul])
    refine ⟨q, ⟨lt_of_le_of_ne q.1.2.1 h0.symm, rfl⟩, fun q' h => ?_⟩
    obtain ⟨h1, h2⟩ := scale_eq h.2
    exact Prod.ext h1 (h2.resolve_left h.1.ne')
  · obtain ⟨K, hK⟩ := extend_homeo h
    have hu (H : D → D) (hH : ∀ r z, H (scale (r, z)) = scale (r, h z)) : H = K := by
      funext p
      obtain ⟨⟨r, z⟩, rfl⟩ := surjective_scale p
      rw [hH, hK]
    refine ⟨⟨K, hK, hu⟩, fun H hH => ?_⟩
    obtain rfl := hu H hH
    have hr (z : S1) : K (rim z) = rim (h z) := by rw [← scale_one, hK, scale_one]
    exact ⟨⟨K, rfl⟩, hr, twisted h K hr⟩

end Arche.Developments.TwoClimbers.Claim5
