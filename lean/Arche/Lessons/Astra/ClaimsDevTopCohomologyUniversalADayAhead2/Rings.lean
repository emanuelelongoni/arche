import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Rings

variable {C₀ C₁ C₂ : Type*} [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
  (d : C₁ →ₗ[ℤ] C₀) (b : C₂ →ₗ[ℤ] LinearMap.ker d) (z : LinearMap.ker d)

/-- The boundary b lands in the cycles. An R-valued cocycle is an additive
map on all 1-chains whose composite with b vanishes. -/
def detects (R : Type*) [AddCommGroup R] : Prop :=
  ∃ f : C₁ →+ R, (∀ c, f (b c).val = 0) ∧ f z.val ≠ 0

lemma killed (hz : (3 : ℕ) • z ∈ LinearMap.range b)
    {R : Type*} [AddCommGroup R] (f : C₁ →+ R) (h : ∀ c, f (b c).val = 0) :
    (3 : ℕ) • f z.val = 0 := by
  obtain ⟨c, hc⟩ := hz
  rw [← map_nsmul]
  change f ((3 : ℕ) • z).val = 0
  rw [← hc, h]

variable [Module.Free ℤ C₀] [Module.Finite ℤ C₀]

/-- Split the map onto its free image, then subtract the lifted boundary. -/
lemma retract :
    ∃ r : C₁ →ₗ[ℤ] LinearMap.ker d, ∀ x : LinearMap.ker d, r x.val = x := by
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let t := LinearMap.id - s.comp d.rangeRestrict
  have ht (x : C₁) : t x ∈ LinearMap.ker d := by
    have e : d (s (d.rangeRestrict x)) = d x :=
      congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))
    change d (x - s (d.rangeRestrict x)) = 0
    rw [map_sub, e, sub_self]
  refine ⟨t.codRestrict _ ht, fun x => Subtype.ext ?_⟩
  have ex : d.rangeRestrict x.val = 0 := Subtype.ext x.property
  change x.val - s (d.rangeRestrict x.val) = x.val
  rw [ex, map_zero, sub_zero]

lemma one (e : (LinearMap.ker d ⧸ LinearMap.range b) ≃ₗ[ℤ] ZMod 3)
    (hne : z ∉ LinearMap.range b) :
    ∃ f : C₁ →+ ZMod 3, (∀ c, f (b c).val = 0) ∧ f z.val = 1 := by
  obtain ⟨r, hr⟩ := retract d
  let f := (e.toLinearMap.comp (b.range.mkQ.comp r)).toAddMonoidHom
  have fe (x : LinearMap.ker d) : f x.val = e (b.range.mkQ x) := by
    change e (b.range.mkQ (r x.val)) = _
    rw [hr]
  have hf (c : C₂) : f (b c).val = 0 := by
    rw [fe, map_eq_zero_iff e e.injective]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, rfl⟩
  have ne : f z.val ≠ 0 := by
    rw [fe, Ne, map_eq_zero_iff e e.injective]
    exact fun h => hne ((Submodule.Quotient.mk_eq_zero _).mp h)
  have cases : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ -a = 1 := by decide
  rcases cases _ ne with h | h
  · exact ⟨f, hf, h⟩
  · exact ⟨-f, fun c => by simp [hf], h⟩

theorem certificate (e : (LinearMap.ker d ⧸ LinearMap.range b) ≃ₗ[ℤ] ZMod 3)
    (hne : z ∉ LinearMap.range b) (hz : (3 : ℕ) • z ∈ LinearMap.range b) :
    ¬ detects d b z ℤ ∧ ¬ detects d b z ℚ ∧ ¬ detects d b z (ZMod 2) ∧
    detects d b z (ZMod 3) ∧ detects d b z (ZMod 6) ∧
    (∃ f : C₁ →+ ZMod 3, (∀ c, f (b c).val = 0) ∧ f z.val = 1) ∧
    (∃ f : C₁ →+ ZMod 6, (∀ c, f (b c).val = 0) ∧ f z.val = 2) := by
  obtain ⟨f,hf,h1⟩ := one d b z e hne
  let j : ZMod 3 →+ ZMod 6 := ZMod.lift 3 ⟨zmultiplesHom (ZMod 6) 2, by decide⟩
  have h2 : (j.comp f) z.val = 2 := by
    rw [AddMonoidHom.comp_apply, h1]
    change (ZMod.lift 3 ⟨zmultiplesHom (ZMod 6) 2, by decide⟩) 1 = 2
    decide
  have hj (c : C₂) : (j.comp f) (b c).val = 0 := by
    rw [AddMonoidHom.comp_apply, hf, map_zero]
  refine ⟨?_, ?_, ?_, ⟨f,hf,h1.trans_ne one_ne_zero⟩,
    ⟨j.comp f,hj,h2.trans_ne (by decide)⟩, ⟨f,hf,h1⟩, ⟨j.comp f,hj,h2⟩⟩
  · rintro ⟨g,hg,ne⟩
    have h := killed d b z hz g hg
    norm_num [nsmul_eq_mul, ne] at h
  · rintro ⟨g,hg,ne⟩
    have h := killed d b z hz g hg
    norm_num [nsmul_eq_mul, ne] at h
  · rintro ⟨g,hg,ne⟩
    have no : ∀ a : ZMod 2, (3 : ℕ) • a = 0 → a = 0 := by decide
    exact ne (no _ (killed d b z hz g hg))

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Rings
