import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared
import Arche.Lessons.ModularForms.E8
open MeasureTheory Matrix Complex UnitAddTorus Set
open scoped FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Poisson
open Shared
open Arche.Lessons.ModularForms
open Arche.Lessons.ModularForms.Poisson
set_option autoImplicit false
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} {f : E n → ℂ}

private abbrev L (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : E n :=
  WithLp.toLp 2 (A *ᵥ s)

private lemma pres (hd : |A.det| = 1) : MeasurePreserving (L A) :=
  (PiLp.volume_preserving_toLp (Fin n)).comp (presA hd)

private lemma embed (hd : |A.det| = 1) : MeasurableEmbedding (L A) :=
  (MeasurableEquiv.toLp 2 _).measurableEmbedding.comp (embA (by
    intro e
    simp [e] at hd : A.det ≠ 0))

private lemma cont (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (L A) := by
  unfold L
  fun_prop

private lemma compact_bound (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ cube (0 : Fin n → ℤ), ‖L A s‖ ≤ B := by
  have c : IsCompact (Set.pi univ fun _ : Fin n => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := (c.image (cont A).norm).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun s hs => le_max_of_le_right (hB ⟨s, fun i _ => ?_, rfl⟩)⟩
  have := hs i
  simp at this
  exact ⟨this.1.le, this.2⟩

private lemma size (m : Fin n → ℤ) : volume (cube m) = 1 := by
  have e : cube m = Set.pi univ fun i => Ioc (m i : ℝ) ((m i : ℝ) + 1) := by ext; simp [cube]
  rw [e, Real.volume_pi_Ioc]
  simp

/-- Average the integrable comparison function over each unit tile. The
radius of the shift and the tile diameter control the loss uniformly. -/
private theorem majorize (hd : |A.det| = 1) (hf : Decay C f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ g : (Fin n → ℤ) → ℝ, Summable g ∧
    ∀ m s, ‖L A s‖ ≤ R → ‖f (L A (s + r m))‖ ≤ g m := by
  obtain ⟨B,hB,hcube⟩ := compact_bound A
  let d := (n : ℝ) + 1
  let a := 1 + B + R
  let F (x : Fin n → ℝ) := |C| * a^d * (1 + ‖L A x‖)^(-d)
  have ha : 0 < a := by unfold a; positivity
  have hi : Integrable F := by
    have hu := (integrable_one_add_norm (E := E n) (μ := volume) (r := d)
      (by simp [E,d])).const_mul (|C| * a^d)
    exact ((pres hd).integrable_comp_emb (embed hd)).mpr hu
  have dis : Pairwise (Function.onFun Disjoint (cube (n := n))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun s hi hj => hij ?_
    rw [← (cube_iff i s).mp hi, ← (cube_iff j s).mp hj]
  refine ⟨fun m => ∫ x in cube m, F x,
    (hasSum_integral_iUnion cube_meas dis hi.integrableOn).summable, ?_⟩
  intro m s hs
  have fin : volume (cube m) ≠ ⊤ := by simp [size]
  have low (x : Fin n → ℝ) (hx : x ∈ cube m) : ‖f (L A (s + r m))‖ ≤ F x := by
    have eq : L A x = L A (s + r m) + (L A (x - r m) - L A s) := by
      unfold L
      rw [mulVec_add, mulVec_sub]
      ext i
      simp
      <;> ring
    have h₀ : x - r m ∈ cube 0 := by
      intro i
      have hh := hx i
      simp [r] at *
      <;> constructor <;> linarith
    have h₁ := hcube _ h₀
    have h₂ : 1 + ‖L A x‖ ≤ a * (1 + ‖L A (s + r m)‖) := by
      have h := norm_add_le (L A (s + r m)) (L A (x - r m) - L A s)
      rw [← eq] at h
      unfold a
      nlinarith [norm_sub_le (L A (x - r m)) (L A s), norm_nonneg (L A (s + r m))]
    have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by unfold d; positivity : 0 ≤ d)
    rw [Real.mul_rpow ha.le (by positivity)] at h₃
    refine (hf _).trans ?_
    change C * (1 + ‖L A (s + r m)‖)^(-d) ≤ |C| * a^d * (1 + ‖L A x‖)^(-d)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ |C| * (1 + ‖L A x‖)^d := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  have h := setIntegral_mono_on (integrableOn_const fin) hi.integrableOn (cube_meas m) low
  simpa only [setIntegral_const, Measure.real, size, ENNReal.toReal_one, one_smul] using h

private theorem grid_sum (hd : |A.det| = 1) (hf : Decay C f) :
    Summable fun m : Fin n → ℤ => f (L A (r m)) := by
  obtain ⟨g,hg,h⟩ := majorize hd hf (R := 0) le_rfl
  exact Summable.of_norm_bounded hg fun m => by simpa [L] using h m 0 (by simp [L])

