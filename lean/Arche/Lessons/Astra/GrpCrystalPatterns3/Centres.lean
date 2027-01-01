import Arche.Lessons.Astra.GrpCrystalPatterns1.Corners
import Arche.Lessons.Astra.GrpCrystalPatterns1.Transfer
import Arche.Lessons.Astra.GrpCrystalPatterns3.Models

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns3.Centres

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Lattices Rows Marks Peaks Residues
open Arche.Lessons.Astra.GrpCrystalPatterns3.Models
open scoped ComplexConjugate

theorem centre_iff_peak {σ : Orth} (e : Admissible .hex 3 σ 0) (z : ℂ) :
    Centre (Full .hex 3 σ 0) z ↔ Peak .hex 3 z := by
  constructor
  · intro hm
    unfold Centre at hm
    rw [Negative.half_full e] at hm
    obtain ⟨g, hg, hg1, hfix⟩ := hm
    have hgData := (Positive.base_iff e.fits).mp hg
    have hl : lin g ≠ 1 := by
      intro he
      apply hg1
      have hv : g 0 = z - lin g z := ((Count.fix_iff g z).mp hfix).symm
      rw [he] at hv
      apply motion_ext (by simpa using he)
      simpa using hv
    obtain ⟨j, hj, hj'⟩ := short_pow (by decide : 0 < 3) hgData.1
    have hdiff : z - lin g z ∈ L .hex := by
      rw [(Count.fix_iff g z).mp hfix]
      exact hgData.2
    interval_cases j
    · exact (hl (by simpa using hj'.symm)).elim
    · simpa [Peak, ← hj'] using hdiff
    · have hpow : R 3 ^ 3 = 1 := by
        have horder : orderOf (R 3) = 3 := ζ_order (by decide)
        simpa only [horder] using pow_orderOf_eq_one (R 3)
      have hmul : R 3 * R 3 ^ 2 = 1 := by rw [← pow_succ', hpow]
      have hf : R 3 ((R 3 ^ 2) z) = z := by
        change (R 3 * R 3 ^ 2) z = z
        rw [hmul]
        rfl
      have hv := R_mem Fits.three _ hdiff
      rw [← hj', map_sub, hf] at hv
      simpa [Peak, neg_sub] using neg_mem hv
  · exact is_centre e (by decide)

theorem centre_cosets {σ : Orth} (e : Admissible .hex 3 σ 0) (z : ℂ) :
    Centre (Full .hex 3 σ 0) z ↔
      z ∈ L .hex ∨ z - h₃ ∈ L .hex ∨ z + h₃ ∈ L .hex := by
  rw [centre_iff_peak e]
  constructor
  · intro h
    simpa [Cong, sub_neg_eq_add] using three h
  · have step (y : ℂ) (hy : Peak .hex 3 y) (hyz : z - y ∈ L .hex) : Peak .hex 3 z := by
      unfold Peak at hy ⊢
      have hd := R_mem Fits.three _ hyz
      rw [map_sub] at hd
      convert add_mem hy (sub_mem hyz hd) using 1
      abel
    rintro (hz | hp | hm)
    · exact step 0 (peak_zero .hex 3) (by simpa using hz)
    · exact step h₃ third_peak hp
    · exact step (-h₃) (by
        unfold Peak
        rw [map_neg, show -h₃ - -R 3 h₃ = -(h₃ - R 3 h₃) by abel]
        exact neg_mem third_peak) (by simpa using hm)

theorem marked_centres :
    Centre Along h₃ ∧ Centre Across h₃ ∧ ¬ On Along h₃ ∧
    mirrorLift τ 1 ∈ Across ∧ mirrorLift τ 1 h₃ = h₃ ∧
    (∀ z : ℂ, Centre Across z → On Across z) := by
  have ha : Admissible .hex 3 κ 0 := data .p31m
  have hb : Admissible .hex 3 τ 0 := data .p3m1
  refine ⟨is_centre ha (by decide) third_peak, is_centre hb (by decide) third_peak,
    ?_, ?_, ?_, ?_⟩
  · intro hm
    have hc := (on_peak ha third_peak).mp hm
    rw [zero_add] at hc
    exact third_not (by simpa [Cong] using Corners.hex_fixed third_peak hc)
  · apply (lifts τ hb _).mpr
    exact ⟨by simpa using rev_point .hex 3 τ 0, by simpa using he1⟩
  · rw [mirror_apply, τ_apply, third_conj]
    ring
  · intro z hz
    have hp := (centre_iff_peak hb z).mp hz
    apply (on_peak hb hp).mpr
    simpa using Corners.third_fixed hp

theorem groups_not_iso : ¬ Iso Along Across := by
  intro hi
  obtain ⟨T⟩ := Affine.transport (row_crystal .p31m) (row_crystal .p3m1) hi
  obtain ⟨hcentre, _, hfree, _, _, hcorners⟩ := marked_centres
  exact hfree ((Transfer.on_iff T).mp (hcorners _ (Transfer.centre_map T hcentre)))

theorem no_basis_change (F : ℂ ≃ₗ[ℝ] ℂ)
    (hl : ∀ z, F z ∈ L .hex ↔ z ∈ L .hex) :
    ¬ (Intertwines F (pointGroup Along) (pointGroup Across) ∧
      Intertwines F.symm (pointGroup Across) (pointGroup Along)) := by
  rintro ⟨h, h'⟩
  exact groups_not_iso (iso_of_basis F hl h h')

end Arche.Lessons.Astra.GrpCrystalPatterns3.Centres
