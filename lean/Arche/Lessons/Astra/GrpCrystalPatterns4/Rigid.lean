import Arche.Lessons.Astra.GrpCrystalPatterns1.Catalogue
import Arche.Lessons.Astra.GrpCrystalPatterns1.Affine

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Rigid

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Lattices Rows Catalogue
open scoped ComplexConjugate

def Scale (F : ℂ ≃ₗ[ℝ] ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ z, ‖F z‖ = r * ‖z‖

def coord (F : ℂ ≃ₗ[ℝ] ℂ) (c : ℂ) : ℂ ≃ ℂ := F.toEquiv.trans (Equiv.addRight c)

def Similar (Γ Δ : Group2) : Prop :=
  ∃ (F : ℂ ≃ₗ[ℝ] ℂ) (c : ℂ), Scale F ∧
    Γ ≤ Chart.matching (coord F c) Δ ∧ Δ ≤ Chart.matching (coord F c).symm Γ

def IsRigid (Γ : Group2) : Prop :=
  ∀ Δ : Group2, IsCrystallographic Δ → Iso Γ Δ → Similar Γ Δ

def high : Kind → Bool
  | .pos .p3 | .pos .p4 | .pos .p6
  | .mixed .p3m1 | .mixed .p31m | .mixed .p4m | .mixed .p4g | .mixed .p6m => true
  | _ => false

private theorem scale_of_intertwines (F : ℂ ≃ₗ[ℝ] ℂ) (a b : ℂ)
    (hu : Complex.normSq a = 1) (hi : a.im ≠ 0)
    (h : ∀ z, F (a * z) = b * F z) : Scale F := by
  let c := F 1
  have hc : c ≠ 0 := F.map_ne_zero_iff.mpr one_ne_zero
  have hadd : a + conj a = ((2 * a.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hmul : a * conj a = 1 := by rw [Complex.mul_conj, hu, Complex.ofReal_one]
  have ha2 : a * a = (2 * a.re) • a - 1 := by
    rw [Complex.real_smul]
    linear_combination a * hadd - hmul
  have hFa : F a = b * c := by simpa [c] using h 1
  have hpoly : b * (b * c) = (2 * a.re) • (b * c) - c := by
    rw [← hFa, ← h, ha2, map_sub, map_smul]
  have hab : b = a ∨ b = conj a := by
    have hz : (b - a) * (b - conj a) * c = 0 := by
      rw [Complex.real_smul] at hpoly
      linear_combination hpoly - (b * c) * hadd + c * hmul
    exact mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc) |>.imp
      sub_eq_zero.mp sub_eq_zero.mp
  refine ⟨‖c‖, norm_pos_iff.mpr hc, ?_⟩
  intro z
  let y := z.im / a.im
  let x := z.re - y * a.re
  have hy : y * a.im = z.im := div_mul_cancel₀ _ hi
  have hz : z = x • (1 : ℂ) + y • a := by
    apply Complex.ext
    · simp [x]
    · simp [hy]
  have hF : F z = x • c + y • (b * c) := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, hFa]
  rcases hab with rfl | rfl
  · have hh : F z = z * c := by
      rw [hF, hz]
      simp only [Complex.real_smul]
      ring
    rw [hh, norm_mul, mul_comm]
  · have hh : F z = conj z * c := by
      rw [hF, hz]
      simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, map_one]
      ring
    rw [hh, norm_mul, Complex.norm_conj, mul_comm]

theorem rigid_of_rotation {Γ : Group2} (hg : IsCrystallographic Γ) (a : Circle)
    (ha : (a : ℂ).im ≠ 0) (hA : rotation a ∈ pointGroup Γ) : IsRigid Γ := by
  intro Δ hd hiso
  obtain ⟨φ⟩ := hiso
  obtain ⟨E⟩ := Linear.extension hg hd φ
  obtain ⟨g, hgm, he⟩ := hA
  let γ : Γ := ⟨g, hgm⟩
  have hs : dt (lin (φ γ : Motion)) = 1 := by
    rw [E.sign, show lin (γ : Motion) = rotation a from he]
    exact det_rotation _
  obtain ⟨b, hb⟩ : ∃ b : Circle, lin (φ γ : Motion) = rotation b := by
    rcases rot_or_refl (lin (φ γ : Motion)) with h | h
    · exact h.2
    · linarith [h.1]
  have inter (z : ℂ) : E.F ((a : ℂ) * z) = (b : ℂ) * E.F z := by
    have h := E.acts γ z
    rwa [show lin (γ : Motion) = rotation a from he, hb] at h
  have hscale := scale_of_intertwines E.F _ _ (Circle.normSq_coe a) ha inter
  obtain ⟨c, hc⟩ := Affine.average hg E
  let T := coord E.F c
  have eq (g : Γ) : Chart.Inter T (g : Motion) (φ g : Motion) := by
    intro z
    change (φ g : Motion) (E.F z + c) = E.F ((g : Motion) z) + c
    rw [apply_eq (g : Motion) z, apply_eq (φ g : Motion) (E.F z + c),
      map_add, map_add, E.acts]
    conv_rhs => rw [hc g, Affine.Df]
    abel
  refine ⟨E.F, c, hscale, ?_, ?_⟩
  · intro g hm
    exact ⟨φ ⟨g, hm⟩, (φ ⟨g, hm⟩).property, eq ⟨g, hm⟩⟩
  · intro g hm
    obtain ⟨a, ha⟩ := φ.surjective ⟨g, hm⟩
    refine ⟨a, a.property, ?_⟩
    rw [← show (φ a : Motion) = g from congrArg Subtype.val ha]
    exact Chart.reversed T (eq a)

private theorem third_im : (ζ 3 : ℂ).im ≠ 0 := imag_ω.ne'
private theorem fourth_im : (ζ 4 : ℂ).im ≠ 0 := by rw [fourth, Complex.I_im]; norm_num
private theorem sixth_sq : R 6 ^ 2 = R 3 := by
  ext z
  rw [pow_two, mul_app, R_apply, R_apply, R_apply, sixth]
  change (1 + ω) * ((1 + ω) * z) = ω * z
  have he : (1 + ω) * (1 + ω) = ω := by
    linear_combination square_ω
  rw [← mul_assoc, he]

theorem high_rigid (k : Kind) (hk : high k = true) : IsRigid k.group := by
  cases k with
  | pos q =>
    have hR : R q.n ∈ pointGroup (Base q.grid q.n) :=
      ⟨ρ q.n, Positive.rot_base _ _, lin_ρ _⟩
    cases q
    · contradiction
    · contradiction
    · exact rigid_of_rotation (crystal _) (ζ 3) third_im hR
    · exact rigid_of_rotation (crystal _) (ζ 4) fourth_im hR
    · apply rigid_of_rotation (crystal _) (ζ 3) third_im
      change R 3 ∈ _
      rw [← sixth_sq]
      exact pow_mem hR 2
  | pm => contradiction
  | pg => contradiction
  | cm => contradiction
  | mixed q =>
    have hR := rot_point q.grid q.n q.reflect q.offset
    cases q
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact rigid_of_rotation (crystal _) (ζ 3) third_im hR
    · exact rigid_of_rotation (crystal _) (ζ 3) third_im hR
    · exact rigid_of_rotation (crystal _) (ζ 4) fourth_im hR
    · exact rigid_of_rotation (crystal _) (ζ 4) fourth_im hR
    · apply rigid_of_rotation (crystal _) (ζ 3) third_im
      change R 3 ∈ _
      rw [← sixth_sq]
      exact pow_mem hR 2

end Arche.Lessons.Astra.GrpCrystalPatterns4.Rigid
