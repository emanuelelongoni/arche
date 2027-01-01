import Arche.Lessons.Astra.GrpCrystalPatterns3.Centres

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns3.Witness

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Lattices Rows Marks Residues
open Arche.Lessons.Astra.GrpCrystalPatterns3 Models Centres
open scoped ComplexConjugate

private theorem omega_im_sq : ω.im ^ 2 = 3 / 4 := by
  have hn : Complex.normSq ω = 1 := Circle.normSq_coe (ζ 3)
  rw [Complex.normSq_apply, real_ω] at hn
  nlinarith

theorem h_coordinate : h₃ = (1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I / 6 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he : ω.im = Real.sqrt 3 / 2 := by
    apply (sq_eq_sq₀ imag_ω.le (by positivity)).mp
    rw [omega_im_sq, div_pow, hs]
    norm_num
  apply Complex.ext
  · rw [third_real]
    norm_num
  · have hh : h₃.im = ω.im / 3 := by
      unfold h₃
      norm_num [Complex.div_im]
    rw [hh, he]
    norm_num [Complex.div_im]
    ring

theorem shortest_one : (1 : ℂ) ∈ L .hex ∧ ∀ z ∈ L .hex, z ≠ 0 → ‖(1 : ℂ)‖ ≤ ‖z‖ := by
  refine ⟨he1, ?_⟩
  intro z hz hne
  obtain ⟨⟨a, b⟩, rfl⟩ := mem_L.mp hz
  have hsq :
      Complex.normSq (lc (P .hex) (Q .hex) (a,b)) = (↑(a*a-a*b+b*b) : ℝ) := by
    simp [lc_apply, P, Q, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      real_ω, Complex.intCast_re, Complex.intCast_im]
    have hs := congrArg (fun x : ℝ => (b : ℝ)^2 * x) omega_im_sq
    linear_combination hs
  have hpos := Complex.normSq_pos.mpr hne
  rw [hsq] at hpos
  have hInt0 : 0 < a*a-a*b+b*b := by exact_mod_cast hpos
  have hInt : 1 ≤ a*a-a*b+b*b := by omega
  rw [norm_one]
  apply (one_le_pow_iff_of_nonneg (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [Complex.sq_norm, hsq]
  exact_mod_cast hInt

private theorem I_not_lattice : Complex.I ∉ L .hex := by
  intro hi
  obtain ⟨⟨a,b⟩, h⟩ := mem_L.mp hi
  have him := congrArg Complex.im h
  simp [lc_apply, P, Q, Complex.mul_im] at him
  have hsmall : ω.im < 1 := by nlinarith [omega_im_sq, imag_ω]
  have hlarge : 1 / 2 < ω.im := by nlinarith [omega_im_sq, imag_ω]
  by_cases hb : b ≤ 1
  · have hbr : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hbr) imag_ω.le]
  · have hb2 : (2 : ℤ) ≤ b := by omega
    have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith [mul_nonneg (sub_nonneg.mpr hbr) imag_ω.le]

def quarter : Orth := R 4

theorem quarter_apply (z : ℂ) : quarter z = Complex.I * z := by
  rw [quarter, R_apply, fourth]

private theorem move_rot : MulAut.conj quarter (R 3) = R 3 := by
  change quarter * R 3 * quarter⁻¹ = R 3
  have h : quarter * R 3 = R 3 * quarter := by
    ext1 z
    simp only [quarter, mul_app, R_apply]
    ring
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

private theorem move_mirror : MulAut.conj quarter κ = τ := by
  change quarter * κ * quarter⁻¹ = τ
  have h : quarter * κ = τ * quarter := by
    ext1 z
    simp [quarter, mul_app, R_apply, fourth]
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

theorem quarter_point_groups :
    (pointGroup Along).map (MulAut.conj quarter).toMonoidHom = pointGroup Across ∧
    quarter 1 ∉ L .hex := by
  constructor
  · change (pointGroup (Full .hex 3 κ 0)).map (MulAut.conj quarter).toMonoidHom =
      pointGroup (Full .hex 3 τ 0)
    rw [point_generators κ (data .p31m), point_generators τ (data .p3m1),
      MonoidHom.map_closure]
    rw [Set.image_insert_eq, Set.image_singleton]
    change Subgroup.closure ({MulAut.conj quarter (R 3), MulAut.conj quarter κ} : Set Orth) = _
    rw [move_rot, move_mirror]
  · simpa [quarter_apply] using I_not_lattice

theorem axes :
    (∀ z : ℂ, κ z = z ↔ z.im = 0) ∧ (∀ z : ℂ, τ z = z ↔ z.re = 0) := by
  constructor
  · intro z
    rw [κ_apply]
    constructor
    · intro he
      have h := congrArg Complex.im he
      simp at h
      linarith
    · intro hi
      apply Complex.ext <;> simp [hi]
  · intro z
    rw [τ_apply]
    constructor
    · intro he
      have h := congrArg Complex.re he
      simp at h
      linarith
    · intro hr
      apply Complex.ext <;> simp [hr]

theorem witness :
    IsCrystallographic Along ∧ IsCrystallographic Across ∧
    lattice Along = L .hex ∧ lattice Across = L .hex ∧
    (∀ z : ℂ, z ∈ L .hex ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * ω) ∧
    pointGroup Along = Subgroup.closure ({R 3, κ} : Set Orth) ∧
    pointGroup Across = Subgroup.closure ({R 3, τ} : Set Orth) ∧
    Nat.card (pointGroup Along) = 6 ∧ Nat.card (pointGroup Across) = 6 ∧
    Nonempty (pointGroup Along ≃* Equiv.Perm (Fin 3)) ∧
    Nonempty (pointGroup Across ≃* Equiv.Perm (Fin 3)) ∧
    (∀ A ∈ pointGroup Along, ∃ g ∈ Along, lin g = A ∧ g 0 = 0) ∧
    (∀ A ∈ pointGroup Across, ∃ g ∈ Across, lin g = A ∧ g 0 = 0) ∧
    (∀ g : Motion, g ∈ Along ↔ lin g ∈ pointGroup Along ∧ g 0 ∈ L .hex) ∧
    (∀ g : Motion, g ∈ Across ↔ lin g ∈ pointGroup Across ∧ g 0 ∈ L .hex) ∧
    (∀ z : ℂ, κ z = z ↔ z.im = 0) ∧ (∀ z : ℂ, τ z = z ↔ z.re = 0) ∧
    ((1 : ℂ) ∈ L .hex ∧ ∀ z ∈ L .hex, z ≠ 0 → ‖(1 : ℂ)‖ ≤ ‖z‖) ∧
    h₃ = (1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I / 6 ∧
    (∀ z : ℂ, Centre Along z ↔ z ∈ L .hex ∨ z - h₃ ∈ L .hex ∨ z + h₃ ∈ L .hex) ∧
    (∀ z : ℂ, Centre Across z ↔ z ∈ L .hex ∨ z - h₃ ∈ L .hex ∨ z + h₃ ∈ L .hex) ∧
    Centre Along h₃ ∧ Centre Across h₃ ∧ ¬ On Along h₃ ∧
    mirrorLift τ 1 ∈ Across ∧ mirrorLift τ 1 h₃ = h₃ ∧
    (∀ z : ℂ, Centre Across z → On Across z) ∧ ¬ Iso Along Across ∧
    (∀ F : ℂ ≃ₗ[ℝ] ℂ, (∀ z, F z ∈ L .hex ↔ z ∈ L .hex) →
      ¬ (Intertwines F (pointGroup Along) (pointGroup Across) ∧
        Intertwines F.symm (pointGroup Across) (pointGroup Along))) ∧
    (∀ z : ℂ, quarter z = Complex.I * z) ∧
    (pointGroup Along).map (MulAut.conj quarter).toMonoidHom = pointGroup Across ∧
    quarter 1 ∉ L .hex := by
  have ha : Admissible .hex 3 κ 0 := data .p31m
  have hb : Admissible .hex 3 τ 0 := data .p3m1
  have hL (z : ℂ) : z ∈ L .hex ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * ω := by
    constructor
    · intro hz
      obtain ⟨⟨a,b⟩, h⟩ := mem_L.mp hz
      exact ⟨a, b, by simpa [lc_apply, P, Q] using h.symm⟩
    · rintro ⟨a,b,rfl⟩
      simpa [P, Q] using comb .hex a b
  obtain ⟨hA, hB, hnot, hm, hf, hall⟩ := marked_centres
  exact ⟨row_crystal .p31m, row_crystal .p3m1, row_lattice .p31m, row_lattice .p3m1,
    hL, point_generators κ ha, point_generators τ hb, (row_point .p31m).2.2,
    (row_point .p3m1).2.2, point_iso κ ha, point_iso τ hb, fixes_origin κ ha,
    fixes_origin τ hb, lifts κ ha, lifts τ hb, axes.1, axes.2, shortest_one, h_coordinate,
    centre_cosets ha, centre_cosets hb, hA, hB, hnot, hm, hf, hall, groups_not_iso,
    no_basis_change, quarter_apply, quarter_point_groups⟩

end Arche.Lessons.Astra.GrpCrystalPatterns3.Witness
