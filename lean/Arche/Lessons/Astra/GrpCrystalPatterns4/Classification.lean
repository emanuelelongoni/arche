import Arche.Lessons.Astra.GrpCrystalPatterns4.Areas

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Classification

open Arche.Lessons.Crystals Bieberbach PlaneGroups
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Catalogue Chart
open Arche.Lessons.Astra.GrpCrystalPatterns4 Rigid Stretch Areas

private theorem scale_inverse {F : ℂ ≃ₗ[ℝ] ℂ} (h : Scale F) : Scale F.symm := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r⁻¹, inv_pos.mpr hr, fun z => ?_⟩
  have he := h (F.symm z)
  rw [F.apply_symm_apply] at he
  rw [he, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private theorem scale_comp {F T : ℂ ≃ₗ[ℝ] ℂ} (hF : Scale F) (hT : Scale T) :
    Scale (F.trans T) := by
  obtain ⟨r, hr, h⟩ := hF
  obtain ⟨s, hs, h'⟩ := hT
  exact ⟨s*r, mul_pos hs hr, fun z => by
    change ‖T (F z)‖ = _
    rw [h', h, mul_assoc]⟩

private theorem coord_inverse (F : ℂ ≃ₗ[ℝ] ℂ) (c : ℂ) :
    (coord F c).symm = coord F.symm (-F.symm c) := by
  ext z
  change F.symm (z - c) = F.symm z + -F.symm c
  rw [map_sub, sub_eq_add_neg]

private theorem coord_comp (F T : ℂ ≃ₗ[ℝ] ℂ) (c d : ℂ) :
    (coord F c).trans (coord T d) = coord (F.trans T) (T c + d) := by
  ext z
  change T (F z + c) + d = T (F z) + (T c + d)
  rw [map_add, add_assoc]

theorem similar_symm {Γ Δ : Group2} (h : Similar Γ Δ) : Similar Δ Γ := by
  obtain ⟨F,c,hs,h1,h2⟩ := h
  refine ⟨F.symm, -F.symm c, scale_inverse hs, ?_, ?_⟩
  · rw [← coord_inverse]; exact h2
  · rw [← coord_inverse, Equiv.symm_symm]; exact h1

theorem similar_trans {Γ Δ Θ : Group2} (h : Similar Γ Δ) (k : Similar Δ Θ) : Similar Γ Θ := by
  have comp {Γ Δ Θ : Group2} {F T : ℂ ≃ ℂ}
      (h : Γ ≤ matching F Δ) (k : Δ ≤ matching T Θ) : Γ ≤ matching (F.trans T) Θ := by
    intro g hg
    obtain ⟨u, hu, he⟩ := h hg
    obtain ⟨v, hv, hf⟩ := k hu
    refine ⟨v, hv, ?_⟩
    intro z
    change v (T (F z)) = T (F (g z))
    rw [hf, he]
  obtain ⟨F,c,hs,h1,h2⟩ := h
  obtain ⟨T,d,ht,k1,k2⟩ := k
  refine ⟨F.trans T, T c + d, scale_comp hs ht, ?_, ?_⟩
  · rw [← coord_comp]
    exact comp h1 k1
  · rw [← coord_comp]
    change Θ ≤ matching ((coord T d).symm.trans (coord F c).symm) Γ
    exact comp k2 h2

theorem rigid_invariant {Γ Δ : Group2} (h : IsCrystallographic Γ) (k : IsCrystallographic Δ)
    (i : Iso Γ Δ) : IsRigid Γ ↔ IsRigid Δ := by
  constructor
  · intro p Θ th j
    exact similar_trans (similar_symm (p Δ k i)) (p Θ th (iso_trans i j))
  · intro p Θ th j
    exact similar_trans (similar_symm (p Γ h (iso_symm i))) (p Θ th (iso_trans (iso_symm i) j))

private theorem transports_lattice {Γ Δ : Group2} {F : ℂ ≃ₗ[ℝ] ℂ} {c : ℂ}
    (h : Γ ≤ Chart.matching (coord F c) Δ)
    (k : Δ ≤ Chart.matching (coord F c).symm Γ) (z : ℂ) :
    F z ∈ lattice Δ ↔ z ∈ lattice Γ := by
  change tr (F z) ∈ Δ ↔ tr z ∈ Γ
  constructor
  · intro hm
    obtain ⟨g, hg, he⟩ := k hm
    have hh := Chart.reversed (coord F c).symm he
    have hg' : g = tr z := by
      ext1 x
      apply F.injective
      have hh' := hh x
      change tr (F z) (F x + c) = F (g x) + c at hh'
      rw [tr_apply, ← add_assoc, ← map_add] at hh'
      exact (add_right_cancel hh').symm
    exact hg' ▸ hg
  · intro hm
    obtain ⟨g, hg, he⟩ := h hm
    have hg' : g = tr (F z) := by
      ext1 x
      obtain ⟨y, rfl⟩ := (coord F c).surjective x
      have hy := he y
      change g (F y + c) = F (tr z y) + c at hy
      change g (F y + c) = tr (F z) (F y + c)
      rw [hy, tr_apply, tr_apply, map_add, add_assoc]
    exact hg' ▸ hg

theorem low_not_rigid (k : Kind) (hk : high k = false) : ¬ IsRigid k.group := by
  obtain ⟨b, hb, hl, hcomm⟩ := low_models k hk
  obtain ⟨hcrys, hiso, hlat⟩ := stretch_model (crystal k) hcomm
  intro hr
  obtain ⟨F,c,hs,h,k'⟩ := hr _ hcrys hiso
  have ht (z : ℂ) : z ∈ lattice (Stretched k.group) ↔
      z ∈ GridLattice (stretch (P b)) (stretch (Q b)) := by
    obtain ⟨w, rfl⟩ := stretch.surjective z
    rw [hlat, hl, image_lattice]
    rfl
  apply lattice_not_similar b hb F hs
  intro z
  rw [← ht, transports_lattice h k' z, hl]

theorem rigid_solution :
    (∀ k : Kind, IsRigid k.group ↔ high k = true) ∧
    (∀ {Γ : Group2}, IsCrystallographic Γ → ∀ k : Kind, Iso Γ k.group →
      (IsRigid Γ ↔ high k = true)) ∧
    |D (P .square) (Q .square)| = 1 ∧ |D (P .centred) (Q .centred)| = 1/2 ∧
    |D (stretch (P .square)) (stretch (Q .square))| = 4 ∧
    |D (stretch (P .centred)) (stretch (Q .centred))| = 2 ∧
    LeastLength (L .square) 1 ∧ LeastLength (L .centred) (Real.sqrt (1/2)) ∧
    (∀ b : Grid, b = .square ∨ b = .centred →
      LeastLength (GridLattice (stretch (P b)) (stretch (Q b))) 1) ∧
    (∀ z : ℂ,
      (z ∈ GridLattice (stretch (P .square)) (stretch (Q .square)) ∧ ‖z‖ = 1) ↔
        z = 1 ∨ z = -1) ∧
    |D (P .square) (Q .square)| / (1 : ℝ)^2 = 1 ∧
    |D (stretch (P .square)) (stretch (Q .square))| / (1 : ℝ)^2 = 4 ∧
    |D (P .centred) (Q .centred)| / (Real.sqrt (1/2))^2 = 1 ∧
    |D (stretch (P .centred)) (stretch (Q .centred))| / (1 : ℝ)^2 = 2 := by
  have classify (k : Kind) : IsRigid k.group ↔ high k = true := by
    constructor
    · intro hr
      by_contra hb
      exact low_not_rigid k (Bool.eq_false_iff.mpr hb) hr
    · exact high_rigid k
  exact ⟨classify, fun h k i => (rigid_invariant h (crystal k) i).trans (classify k),
    original_areas.1, original_areas.2, stretched_areas.1, stretched_areas.2,
    square_min, centred_min, stretched_min, stretched_square_shortest, area_ratios⟩

end Arche.Lessons.Astra.GrpCrystalPatterns4.Classification
