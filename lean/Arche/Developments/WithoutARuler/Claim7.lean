import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.affine.thales.without-a-ruler`, stated in the section "Among
lengths, none is one": the sun joins the upright direction `U` and the ground `G`.
-/

namespace Arche.Developments.WithoutARuler.Claim7

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two different directions of dimension 1 have only the shift `0` in common. -/
theorem inf_eq_bot {A B : Submodule K V} (hA : Module.finrank K A = 1)
    (hB : Module.finrank K B = 1) (h : A ≠ B) : A ⊓ B = ⊥ := by
  have : FiniteDimensional K A := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K B := Module.finite_of_finrank_pos (by omega)
  by_contra h0
  have h1 : 1 ≤ Module.finrank K (A ⊓ B : Submodule K V) := Submodule.one_le_finrank_iff.2 h0
  have h2 : A ⊓ B = A := Submodule.eq_of_le_of_finrank_le inf_le_left (hA.trans_le h1)
  have h3 : A ⊓ B = B := Submodule.eq_of_le_of_finrank_le inf_le_right (hB.trans_le h1)
  exact h (h2.symm.trans h3)

theorem isCompl (hV : Module.finrank K V = 2) {A B : Submodule K V} (hA : Module.finrank K A = 1)
    (hB : Module.finrank K B = 1) (h : A ≠ B) : IsCompl A B := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h0 := inf_eq_bot hA hB h
  refine ⟨disjoint_iff.2 h0, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h0, finrank_bot] at h1
  omega

/-- For each shift `u` there is exactly one shift `s` of `G` with `s - u` in `R`. -/
theorem shadow_unique {G R : Submodule K V} (h : IsCompl G R) (u : V) :
    ∃! s : V, s ∈ G ∧ s - u ∈ R := by
  obtain ⟨s, hs, r, hr, hsr⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top (x := u))
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · rw [← hsr, sub_add_cancel_left]
    exact R.neg_mem hr
  · rintro s' ⟨h1, h2⟩
    have h3 : s' - s ∈ G ⊓ R := ⟨G.sub_mem h1 hs, by
      have e : s' - s = (s' - u) + r := by rw [← hsr]; abel
      rw [e]
      exact R.add_mem h2 hr⟩
    rw [h.inf_eq_bot, Submodule.mem_bot] at h3
    exact sub_eq_zero.1 h3

/-- The sun as a linear map from all shifts to those of the ground. -/
theorem exists_linear {G R : Submodule K V} (h : IsCompl G R) :
    ∃ f : V →ₗ[K] G, ∀ u : V, (f u : V) - u ∈ R := by
  choose f hf _ using shadow_unique h
  have key : ∀ {u s : V}, s ∈ G → s - u ∈ R → f u = s := fun {u s} h1 h2 =>
    (shadow_unique h u).unique (hf u) ⟨h1, h2⟩
  refine ⟨⟨⟨fun u => ⟨f u, (hf u).1⟩, fun u v => Subtype.ext ?_⟩, fun t u => Subtype.ext ?_⟩,
    fun u => (hf u).2⟩
  · refine key (G.add_mem (hf u).1 (hf v).1) ?_
    change f u + f v - (u + v) ∈ R
    rw [add_sub_add_comm]
    exact R.add_mem (hf u).2 (hf v).2
  · refine key (G.smul_mem t (hf u).1) ?_
    change t • f u - t • u ∈ R
    rw [← smul_sub]
    exact R.smul_mem t (hf u).2

/-- The sun as a linear bijection from the upright shifts to those of the ground. -/
theorem exists_equiv (hV : Module.finrank K V = 2) {U G R : Submodule K V}
    (hU : Module.finrank K U = 1) (hG : Module.finrank K G = 1) (hR : Module.finrank K R = 1)
    (hUR : U ≠ R) (hGR : G ≠ R) : ∃ f : U ≃ₗ[K] G, ∀ u : U, (f u : V) - u ∈ R := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨f, hf⟩ := exists_linear (isCompl hV hG hR hGR)
  have hi : Function.Injective (f ∘ₗ U.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : (u : V) ∈ U ⊓ R := ⟨u.2, by
      have h2 := hf u
      rw [show f u = 0 from hu, ZeroMemClass.coe_zero, zero_sub] at h2
      exact R.neg_mem_iff.1 h2⟩
    rw [inf_eq_bot hU hR hUR, Submodule.mem_bot] at h1
    exact Subtype.ext h1
  exact ⟨LinearMap.linearEquivOfInjective _ hi (hU.trans hG.symm), fun u => hf u⟩

end

/-- The claim `m7`. -/
theorem certificate (V : Type*) [AddCommGroup V] [Module ℝ V] (hV : Module.finrank ℝ V = 2)
    (U G : Submodule ℝ V) (hU : Module.finrank ℝ U = 1) (hG : Module.finrank ℝ G = 1)
    (hUG : U ≠ G) :
    (∀ R : Submodule ℝ V, Module.finrank ℝ R = 1 → U ≠ R → G ≠ R →
      -- every upright shift has exactly one shadow
      (∀ u ∈ U, ∃! s : V, s ∈ G ∧ s - u ∈ R) ∧
      -- and the map to the shadow is a linear bijection
      ∃ f : U ≃ₗ[ℝ] G, ∀ (u : U) (s : G), (s : V) - u ∈ R ↔ s = f u) ∧
    -- two different directions of the rays give different maps, at every `u ≠ 0`
    (∀ R R' : Submodule ℝ V, Module.finrank ℝ R = 1 → Module.finrank ℝ R' = 1 → R ≠ R' →
      U ≠ R → G ≠ R → U ≠ R' → G ≠ R' → ∀ f f' : U ≃ₗ[ℝ] G, (∀ u : U, (f u : V) - u ∈ R) →
      (∀ u : U, (f' u : V) - u ∈ R') → f ≠ f' ∧ ∀ u : U, u ≠ 0 → f u ≠ f' u) := by
  refine ⟨fun R hR hUR hGR => ⟨fun u _ => shadow_unique (isCompl hV hG hR hGR) u, ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := exists_equiv hV hU hG hR hUR hGR
    refine ⟨f, fun u s => ⟨fun h => Subtype.ext ?_, ?_⟩⟩
    · exact (shadow_unique (isCompl hV hG hR hGR) (u : V)).unique ⟨s.2, h⟩ ⟨(f u).2, hf u⟩
    · rintro rfl
      exact hf u
  · intro R R' hR hR' hRR' _ _ _ _ f f' hf hf'
    have key : ∀ u : U, u ≠ 0 → f u ≠ f' u := by
      intro u hu h
      -- the shift `f(u) - u` is in both ray directions, so `u` is a shift of the ground
      have h1 : (f u : V) - u ∈ R ⊓ R' := ⟨hf u, h ▸ hf' u⟩
      rw [inf_eq_bot hR hR' hRR', Submodule.mem_bot, sub_eq_zero] at h1
      have h2 : (u : V) ∈ U ⊓ G := ⟨u.2, h1 ▸ (f u).2⟩
      rw [inf_eq_bot hU hG hUG, Submodule.mem_bot] at h2
      exact hu (Subtype.ext h2)
    refine ⟨?_, key⟩
    rintro rfl
    have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    exact key u hu rfl

end Arche.Developments.WithoutARuler.Claim7
