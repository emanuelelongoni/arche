import Arche.Lessons.TateThesis.ImaginaryQuadratic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# The volume of `J^1 / K^×` for two kinds of fields

nt.tate.eg-volumes: `κ = 1` for `ℚ`, `κ = 2πh/w` for imaginary quadratic fields, and the residues
of the zeta functions.
-/

open Set Filter Topology MeasureTheory NumberField NumberField.mixedEmbedding IsDedekindDomain
open scoped Classical NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.ClassNumber
open Arche.Lessons.TateThesis.Shared Arche.Lessons.TateThesis.Transform
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.IdeleMeasure
open Arche.Lessons.TateThesis.FiniteIdeles Arche.Lessons.TateThesis.CosetSum
open Arche.Lessons.TateThesis.NormOne Arche.Lessons.TateThesis.Measure
open Arche.Lessons.TateThesis.Fundamental Arche.Lessons.TateThesis.Dedekind
open Arche.Lessons.TateThesis.OnePlace Arche.Lessons.TateThesis.RationalField
open Arche.Lessons.TateThesis.RationalVolume Arche.Lessons.TateThesis.ImaginaryQuadratic
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Volumes

variable {K : Type*} [Field K] [NumberField K]

/-! ### The field `ℚ(i)` -/

section Gauss
variable [IsCyclotomicExtension {4} ℚ K]

lemma gauss_places : r₁ K = 0 ∧ r₂ K = 1 :=
  ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) K (by norm_num), by
    rw [r₂, IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]; decide⟩

lemma gauss_discr : discr K = -4 := by
  rw [IsCyclotomicExtension.Rat.discr 4 K]
  have h1 : Nat.totient 4 = 2 := by decide
  have h2 : Nat.primeFactors 4 = {2} := by
    rw [show 4 = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two]
  rw [h1, h2]; norm_num

lemma gauss_class : classNumber K = 1 := by
  refine classNumber_eq_one_iff.2 (NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_)
  rw [gauss_discr, IsCyclotomicExtension.Rat.finrank 4 K,
    show InfinitePlace.nrComplexPlaces K = 1 from gauss_places.2, show Nat.totient 4 = 2 by decide]
  norm_num
  nlinarith [Real.pi_gt_three]

lemma gauss_roots : Units.torsionOrder K = 4 := by
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 4) (K := K)]; decide

end Gauss

/-- nt.tate.eg-volumes. The rational numbers: `K_∞^1 = {1, -1}` with the measure `1` for each
point, every finite idele is `q u` with `q` unique up to the sign, `F = {1} × Ẑ^×` contains one
element of each coset, `κ = 1` and the residue is `1`. Imaginary quadratic fields: `K_∞^1` and each
`g U` have the measure `2π`, the units are the `w` roots of unity, a part of `g U` with one element
for each class modulo the units has the measure `2π/w`, such parts for the `h` ideal classes give
one element of each coset, `κ = 2πh/w` and the residue is `2πh/(w√|d|)`. For `ℚ(i)` it is `π/4`. -/
theorem volumes :
    ((∀ c : E1 ℚ, (c.1 = 1 ∨ c.1 = -1) ∧ dc ℚ {c} = 1) ∧ (-1 : Ei ℚ) ∈ E1 ℚ ∧
      (∀ b : Jf ℚ, ∃ q : ℚˣ, ∃ u ∈ U ℚ, b = finU (principal q) * u ∧
        ∀ q' : ℚˣ, ∀ u' ∈ U ℚ, b = finU (principal q') * u' → q' = q ∨ q' = -q) ∧
      IsFund pJ {a : J1 ℚ | infU a.1 = 1 ∧ finU a.1 ∈ U ℚ} ∧ kappa ℚ = 1 ∧
      Tendsto (fun s => (s - 1) * zK ℚ s) (𝓝[≠] 1) (𝓝 1)) ∧
    (∀ (K : Type) [Field K] [NumberField K], r₁ K = 0 → r₂ K = 1 →
      dc K univ = ENNReal.ofReal (2 * Real.pi) ∧
      (∀ g : J1 K, db K (gU g) = ENNReal.ofReal (2 * Real.pi)) ∧
      Nat.card (𝓞 K)ˣ = Units.torsionOrder K ∧
      (∀ (g : J1 K) (A : Set (J1 K)), IsPiece g A →
        db K A = ENNReal.ofReal (2 * Real.pi / Units.torsionOrder K)) ∧
      (∃ (g : Cl K → J1 K) (A : Cl K → Set (J1 K)), Nat.card (Cl K) = classNumber K ∧
        (∀ C, ((ideal (g C).1 : Frac K) : Cl K) = C ∧ IsPiece (g C) (A C)) ∧
        IsFund pJ (⋃ C, A C)) ∧
      kappa K = 2 * Real.pi * classNumber K / Units.torsionOrder K ∧
      Tendsto (fun s => (s - 1) * zK K s) (𝓝[≠] 1)
        (𝓝 ((2 * Real.pi * classNumber K / (Units.torsionOrder K * √|(discr K : ℝ)|) : ℝ) : ℂ))) ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K],
      r₁ K = 0 ∧ r₂ K = 1 ∧ classNumber K = 1 ∧ Units.torsionOrder K = 4 ∧ discr K = -4 ∧
      Tendsto (fun s => (s - 1) * zK K s) (𝓝[≠] 1) (𝓝 ((Real.pi / 4 : ℝ) : ℂ))) ∧
    Tendsto (fun k => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1)) atTop
      (𝓝 (Real.pi / 4)) := by
  have quad (K : Type) [Field K] [NumberField K] (h1 : r₁ K = 0) (h2 : r₂ K = 1) :
      Tendsto (fun s => (s - 1) * zK K s) (𝓝[≠] 1)
        (𝓝 ((2 * Real.pi * classNumber K / (Units.torsionOrder K * √|(discr K : ℝ)|) : ℝ) : ℂ)) := by
    have h := (pole (K := K)).2
    rwa [kappa_quadratic h1 h2, div_div] at h
  refine ⟨⟨fun c => ⟨E1_rat c.1 c.2, dc_point⟩, nE_neg_one, fun b => ?_, isFund_FQ, kappa_rat, ?_⟩,
    fun K _ _ h1 h2 => ?_, fun K _ _ _ => ?_, Real.tendsto_sum_pi_div_four⟩
  · obtain ⟨q, u, hu, h⟩ := exists_qu b
    refine ⟨q, u, hu, h, fun q' u' hu' h' => ?_⟩
    have h1 : finU (principal (q' * q⁻¹) : 𝔸[ℚ]ˣ) ∈ U ℚ := by
      have h3 : finU (principal (q' * q⁻¹) : 𝔸[ℚ]ˣ) = u * u'⁻¹ := by
        have h4 : finU (principal (q' * q⁻¹) : 𝔸[ℚ]ˣ) * finU (principal q) = finU (principal q') := by
          rw [← finU_mul, ← map_mul, inv_mul_cancel_right]
        rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj (finU (principal q : 𝔸[ℚ]ˣ)), ← h, h', ← h4]
        exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm
      rw [h3]; exact mul_mem hu (inv_mem hu')
    rcases unit_rat h1 with h | h
    · exact Or.inl (mul_inv_eq_one.1 h)
    · exact Or.inr (by rw [mul_inv_eq_iff_eq_mul.1 h, neg_one_mul])
  · have h := (pole (K := ℚ)).2
    rwa [kappa_rat, D_rat, Real.sqrt_one, div_one, Complex.ofReal_one] at h
  · have hR : r₁ K + r₂ K = 1 := by rw [h1, h2]
    have hw : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.2 (Units.torsionOrder_pos K)
    choose g hg using exists_g (K := K)
    choose A hA using fun C => exists_piece (g C)
    refine ⟨dc_circle h1 h2, fun g => by rw [db_gU, dc_circle h1 h2], (units_finite hR).2,
      fun g A h => ?_, ⟨g, A, card_Cl, fun C => ⟨hg C, hA C⟩, isFund_pieces hg hA⟩,
      kappa_quadratic h1 h2, quad K h1 h2⟩
    have h3 := piece_measure hR h
    rw [dc_circle h1 h2, mul_comm] at h3
    rw [ENNReal.ofReal_div_of_pos hw, ENNReal.ofReal_natCast]
    exact (ENNReal.eq_div_iff (Nat.cast_ne_zero.2 (Units.torsionOrder_ne_zero K))
      (ENNReal.natCast_ne_top _)).2 (by rw [mul_comm]; exact h3)
  · obtain ⟨h1, h2⟩ := gauss_places (K := K)
    refine ⟨h1, h2, gauss_class, gauss_roots, gauss_discr, ?_⟩
    have h := quad K h1 h2
    have e : √|((-4 : ℤ) : ℝ)| = 2 := by
      rw [show |((-4 : ℤ) : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [gauss_class, gauss_roots, gauss_discr, e] at h
    convert h using 3
    push_cast; ring

end Arche.Lessons.TateThesis.Volumes
