import Arche.Lessons.Astra.GeoEight3.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoEight3.Volume
noncomputable section

open Set Metric MeasureTheory Filter Topology Real
open Arche.Lessons.Packing.Density Shared
open Arche.Lessons.ModularForms

/-- Pull the coordinate lattice back along the volume-preserving map that
forgets the Euclidean norm. -/
abbrev Λ := ZLattice.comap ℝ E8.LE (EuclideanSpace.equiv (Fin 8) ℝ).toLinearMap

lemma covol : ZLattice.covolume Λ = 1 := by
  have hp : MeasurePreserving (EuclideanSpace.equiv (Fin 8) ℝ) :=
    PiLp.volume_preserving_ofLp _
  exact (ZLattice.covolume_comap E8.LE volume volume hp).trans E8.covol_E

def F (x : Space 8) := ‖√2 • x‖ ^ 8

lemma sublevel (R : ℝ) (hr : 0 ≤ R) :
    {x ∈ (univ : Set (Space 8)) | F x ≤ R^8} = closedBall 0 (R / √2) := by
  ext x
  simp only [mem_ofPred_eq, mem_univ, true_and, mem_closedBall, dist_zero_right, F,
    norm_smul,
    Real.norm_of_nonneg (sqrt_nonneg _), le_div_iff₀ (by positivity : 0 < √2), mul_comm]
  exact pow_le_pow_iff_left₀ (by positivity) hr (by decide)

lemma unitVolume : volume.real (closedBall (0 : Space 8) (1 / √2)) = π ^ 4 / 384 := by
  have g : Gamma ((8 : ℝ) / 2 + 1) = 24 := by
    convert Gamma_nat_eq_factorial 4 using 1 <;> norm_num [Nat.factorial]
  have h (x : ℝ) (hx : 0 ≤ x) : √x ^ 8 = x ^ 4 := by
    rw [show 8 = 2 * 4 by decide, pow_mul, sq_sqrt hx]
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
    Nat.cast_ofNat, g, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    div_pow, h 2 (by norm_num), h π pi_pos.le]
  ring

lemma count (R : ℝ) (hr : 0 ≤ R) :
    (cut L R).ncard = ({x ∈ (univ : Set (Space 8)) | F x ≤ R^8} ∩ (Λ : Set _)).ncard := by
  let scale : Space 8 → Space 8 := fun x => √2 • x
  have inj : Function.Injective scale := smul_right_injective _ (by positivity : √2 ≠ 0)
  conv_rhs => rw [← ncard_image_of_injective _ inj]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨⟨mem_univ _, ?_⟩, hx⟩, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hy) 8
  · rintro ⟨x, ⟨⟨_, hx⟩, h⟩, rfl⟩
    refine ⟨⟨x, h, rfl⟩, mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr (by decide : 8 ≠ 0)).mp hx

lemma ratio_limit : Tendsto (ratio L) atTop (𝓝 (π ^ 4 / 384)) := by
  have he : {x ∈ (univ : Set (Space 8)) | F x ≤ 1} = closedBall 0 (1 / √2) := by
    simpa using sublevel 1 zero_le_one
  have hom (x : Space 8) {r : ℝ} (hr : 0 ≤ r) :
      F (r • x) = r ^ Module.finrank ℝ (Space 8) * F x := by
    rw [F, smul_comm, norm_smul, Real.norm_of_nonneg hr, mul_pow]
    simp [F, Space]
  have t := ZLattice.covolume.tendsto_card_le_div' Λ (X := univ) (F := F)
    (fun _ _ _ _ => mem_univ _) hom
    (by rw [he]; exact isBounded_closedBall)
    (by rw [he]; exact measurableSet_closedBall)
    (by rw [he]; exact measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere _ _ _))
  rw [he, unitVolume, covol, div_one] at t
  refine (t.comp (tendsto_pow_atTop (by decide : 8 ≠ 0))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_apply, ratio, count R hR, Nat.card_coe_set_eq]

theorem density : upperDensity L = Real.pi ^ 4 / 384 :=
  ratio_limit.limsup_eq

end
end Arche.Lessons.Astra.GeoEight3.Volume
