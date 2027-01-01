import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
import Arche.Lessons.Crystals.PlaneGroups

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Nets
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups
open scoped ComplexConjugate Classical
open Complex (I I_mul_I I_ne_zero)


/-- The translation-only wallpaper groups and their complete lattices. -/
def shifts (a b : ℝ) : Subgroup Motion := (T (lc (a:ℂ) ((b:ℂ)*I))).range

lemma coords (a b : ℝ) (i j : ℤ) :
    lc (a:ℂ) ((b:ℂ)*I) (i,j) = ⟨i*a,j*b⟩ := by
  apply Complex.ext <;> simp [lc_apply]

lemma lattice_eq (a b : ℝ) : (lattice (shifts a b) : Set ℂ) = net a b := by
  ext z
  change (∃ w : Z2, T (lc (a:ℂ) ((b:ℂ)*I)) w = tr z) ↔ _
  constructor
  · rintro ⟨w,e⟩
    exact ⟨w.toAdd.1,w.toAdd.2,(tr_inj e).symm.trans (coords _ _ _ _)⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨Multiplicative.ofAdd (i,j),congrArg tr (coords _ _ _ _)⟩

variable {a b : ℝ}

lemma det (ha : 0 < a) (hb : 0 < b) : D (a:ℂ) ((b:ℂ)*I) ≠ 0 := by
  simp [D,ha.ne',hb.ne']

lemma crystal (ha : 0 < a) (hb : 0 < b) : IsCrystallographic (shifts a b) := by
  refine ⟨fun r => ?_, ‖(a:ℂ)‖ + ‖(b:ℂ)*I‖, fun z => ?_⟩
  · refine ((lc_finite (det ha hb) r).image (fun v =>
      tr (lc (a:ℂ) ((b:ℂ)*I) v))).subset ?_
    rintro g ⟨⟨w,rfl⟩,h⟩
    exact ⟨w.toAdd,by simpa [T_apply] using h,rfl⟩
  · obtain ⟨v,hv⟩ := lc_cover (det ha hb) z
    refine ⟨tr (lc (a:ℂ) ((b:ℂ)*I) v),⟨Multiplicative.ofAdd v,rfl⟩,?_⟩
    simpa using hv

def identify (ha : 0 < a) (hb : 0 < b) : Z2 ≃* (shifts a b) := by
  refine MonoidHom.ofInjective (f := T (lc (a:ℂ) ((b:ℂ)*I))) ?_
  intro x y he
  exact Multiplicative.toAdd.injective (lc_injective (det ha hb) (tr_inj he))

theorem lengths_change :
    ∃ Γ Δ : Subgroup Motion, IsCrystallographic Γ ∧ IsCrystallographic Δ ∧
      Nonempty (Γ ≃* Δ) ∧ shortestLength (lattice Γ) 1 ∧ ¬shortestLength (lattice Δ) 1 := by
  have two : (0:ℝ) < 2 := by norm_num
  refine ⟨shifts 1 1,shifts 2 2,crystal zero_lt_one zero_lt_one,crystal two two,
    ⟨(identify zero_lt_one zero_lt_one).symm.trans (identify two two)⟩,?_,?_⟩
  · rw [lattice_eq]; exact ⟨1,unitOne,norm_one⟩
  · rw [lattice_eq]; exact changed

theorem angles_change :
    ∃ Γ Δ : Subgroup Motion, IsCrystallographic Γ ∧ IsCrystallographic Δ ∧
      Nonempty (Γ ≃* Δ) ∧ (lattice Γ : Set ℂ) = net 1 1 ∧ (lattice Δ : Set ℂ) = net 4 1 ∧
      perpendicularShortest (lattice Γ) ∧ ¬perpendicularShortest (lattice Δ) ∧
      ∀ z, shortest (lattice Δ) z → z = I ∨ z = -I := by
  have four : (0:ℝ) < 4 := by norm_num
  refine ⟨shifts 1 1,shifts 4 1,crystal zero_lt_one zero_lt_one,crystal four zero_lt_one,
    ⟨(identify zero_lt_one zero_lt_one).symm.trans (identify four zero_lt_one)⟩,
    lattice_eq _ _,lattice_eq _ _,?_⟩
  rw [lattice_eq, lattice_eq]
  exact ⟨perpendicular,parallel (by norm_num),fun _ h => onlyVertical (by norm_num) h⟩
end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Nets
