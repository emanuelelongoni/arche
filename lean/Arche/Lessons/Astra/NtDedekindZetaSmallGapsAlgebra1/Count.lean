import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Disc
import Arche.Lessons.DedekindZeta.Count
import Arche.Lessons.DedekindZeta.Quadratic

/-! Step 1. Count the ideals in one class, including the square-root error term. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Count

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared MeasureTheory InfinitePlace Units mixedEmbedding mixedEmbedding.fundamentalCone
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

def count (c : Cl K) (x : ℝ) : ℕ :=
  Nat.card {I : Ideals K // ClassGroup.mk0 I = c ∧ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}

def rate (K : Type*) [Field K] [NumberField K] : ℝ :=
  2 * Real.pi / (torsionOrder K * Real.sqrt |(discr K : ℝ)|)

lemma rate_pos : 0 < rate K := by
  have hw := torsionOrder_ne_zero K
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  unfold rate
  positivity

variable (h₂ : finrank ℚ K = 2) (hD : discr K < 0)

include h₂ hD

lemma one_place : Fintype.card (InfinitePlace K) = 1 := by
  obtain ⟨a,b⟩ := Quadratic.places_neg h₂ hD
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, a, b]

lemma plane (x : mixedSpace K) : mixedEmbedding.norm x = ‖x‖ ^ 2 := by
  let w := Classical.arbitrary (InfinitePlace K)
  have he := univ_eq_singleton_of_card_one w (one_place h₂ hD)
  have hm := sum_mult_eq (K := K)
  rw [he, Finset.sum_singleton, h₂] at hm
  rw [mixedEmbedding.norm_apply, norm_eq_sup'_normAtPlace]
  simp [he, hm]

lemma cone (x : mixedSpace K) : x ∈ fundamentalCone K ↔ x ≠ 0 := by
  have he := Fintype.card_le_one_iff.mp (one_place h₂ hD).le
  have hz : mixedEmbedding.logMap x = 0 := by
    funext w
    exact (w.2 (he _ _)).elim
  rw [fundamentalCone, Set.mem_sdiff, mem_preimage, hz, ZSpan.mem_fundamentalDomain]
  simp [plane h₂ hD x]

/-- Every unit is torsion, so the multiplicity in the count is exactly the number of units. -/
lemma units (u : (𝓞 K)ˣ) : u ∈ torsion K := by
  have h := (cone h₂ hD 1).mpr one_ne_zero
  rw [← unit_smul_mem_iff_mem_torsion h, cone h₂ hD, ne_eq, unit_smul_eq_zero]
  exact one_ne_zero

lemma disc_area : volume.real (closedBall (0 : mixedSpace K) 1) = Real.pi := by
  have : Nontrivial (mixedSpace K) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [mixedEmbedding.finrank, h₂]; norm_num)
  have eq : normLeOne K = closedBall (0 : mixedSpace K) 1 \ {0} := by
    ext x
    rw [mem_normLeOne, cone h₂ hD, plane h₂ hD, Set.mem_sdiff, mem_singleton_iff,
      mem_closedBall_zero_iff, and_comm]
    exact and_congr_left fun _ => by constructor <;> intro t <;> nlinarith [norm_nonneg x]
  obtain ⟨a,b⟩ := Quadratic.places_neg h₂ hD
  have hv := Count.volume_box K
  rw [a, b, Quadratic.regulator_neg h₂ hD, eq, measureReal_sdiff_null (by simp [measureReal_def]) (by simp)] at hv
  simpa using hv

abbrev lat (J : Ideals K) := mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)

lemma points_eq {c : Cl K} {J : Ideals K} (hJ : ClassGroup.mk0 J = c⁻¹) (x : ℝ) (hx : 1 ≤ x) :
    (Disc.points (lat J) (Real.sqrt (x * absNorm (J : Ideal (𝓞 K))))).ncard =
      count c x * torsionOrder K + 1 := by
  let s := x * absNorm (J : Ideal (𝓞 K))
  have hs : 0 ≤ s := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let A := Disc.points (lat J) (Real.sqrt s)
  have hz : (0 : mixedSpace K) ∈ A :=
    ⟨mem_closedBall_self (Real.sqrt_nonneg _), (lat J).zero_mem⟩
  have he (y : mixedSpace K) : y ∈ A \ {0} ↔ y ∈ idealSet K J ∧ mixedEmbedding.norm y ≤ s := by
    change (y ∈ closedBall (0 : mixedSpace K) (Real.sqrt s) ∧ y ∈ lat J) ∧ y ≠ 0 ↔
      (y ∈ fundamentalCone K ∧ y ∈ lat J) ∧ mixedEmbedding.norm y ≤ s
    rw [cone h₂ hD, plane h₂ hD, mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hs]
    tauto
  rw [← Set.ncard_sdiff_singleton_add_one hz (Disc.finite_points _ _), count, Count.card_class hJ,
    card_isPrincipal_dvd_norm_le, ← Nat.card_coe_set_eq]
  congr 1
  apply Nat.card_congr
  exact ⟨fun y => ⟨⟨y.1, ((he y).mp y.2).1⟩, ((he y).mp y.2).2⟩,
    fun y => ⟨y.1, (he _).mpr ⟨y.1.2, y.2⟩⟩, fun _ => rfl, fun _ => rfl⟩

/-- After multiplication by a fixed ideal of inverse class, count generators in a disc,
remove the origin and divide by the number of units. -/
theorem one_class (c : Cl K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |(count c x : ℝ) - rate K * x| ≤ C * Real.sqrt x := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  let m := (absNorm (J : Ideal (𝓞 K)) : ℝ)
  let w := (torsionOrder K : ℝ)
  let V := ZLattice.covolume (lat J) volume
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Euler.norm_pos J
  have hm' : 0 < m := by linarith
  have hw : w ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hv : 0 < V := ZLattice.covolume_pos _ _
  have hv' : V = m * 2⁻¹ * Real.sqrt |(discr K : ℝ)| := by
    unfold V lat m
    rw [covolume_idealLattice, (Quadratic.places_neg h₂ hD).2]
    simp only [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, pow_one]
  have hw' : 0 < w := lt_of_le_of_ne (Nat.cast_nonneg _) hw.symm
  have hr : rate K * (w * V) = Real.pi * m := by
    have h : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
    rw [hv']
    change 2 * Real.pi / (w * _) * _ = _
    field_simp
  obtain ⟨B,hB,h⟩ := Disc.boundary (lat J) volume ((mixedEmbedding.finrank K).trans h₂)
  refine ⟨(B * Real.sqrt m + V) / (w * V), by positivity, fun x hx => ?_⟩
  have hx' : 0 < x := by linarith
  have hx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have he := h (Real.sqrt (x*m)) (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hx hm))
  rw [points_eq h₂ hD hJ x hx, disc_area h₂ hD, Real.sq_sqrt (by positivity),
    Real.sqrt_mul hx'.le, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at he
  change |((count c x : ℝ)*w + 1)*V - Real.pi * (x*m)| ≤ B * (Real.sqrt x * Real.sqrt m) at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← abs_of_pos (mul_pos hw' hv)]
  rw [← abs_mul, sub_mul, mul_right_comm (rate K), hr]
  rw [abs_le] at he ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hx1 hv.le]

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Count
