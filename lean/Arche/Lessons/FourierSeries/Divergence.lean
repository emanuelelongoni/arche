import Mathlib
open Metric Filter Set Topology
namespace Arche.Lessons.FourierSeries.Divergence

open Real AddCircle intervalIntegral MeasureTheory
noncomputable section
abbrev A := AddCircle (1 : ℝ)
abbrev F := C(A, ℝ)
def D (n : ℕ) (x : A) : ℝ :=
  1 + ∑ k ∈ Finset.range n, 2 * (AddCircle.fourier ((k : ℤ)+1) x).re

@[fun_prop] lemma dc (n : ℕ) : Continuous (D n) := by unfold D; fun_prop

lemma coeD (n : ℕ) (t : ℝ) :
    D n t = 1 + ∑ k ∈ Finset.range n, 2 * cos (2 * (k+1 : ℝ) * (π*t)) := by
  unfold D
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [AddCircle.fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
  push_cast
  ring_nf

-- Symmetric partial sum at zero, pairing the two opposite frequencies.
def S (f : F) (n : ℕ) : ℂ :=
  let a := AddCircle.fourierCoeff (fun x : A => (f x : ℂ))
  a 0 + ∑ k ∈ Finset.range n, (a (-(k+1 : ℤ)) + a (k+1))

def L (n : ℕ) (f : F) := ∫ t : ℝ in (-1/2)..(1/2), D n t * f t

lemma representation (f : F) (n : ℕ) : S f n = (L n f : ℂ) := by
  let g (k : ℤ) (t : ℝ) := AddCircle.fourier (-k) (t : A) * (f t : ℂ)
  have he (k : ℤ) : AddCircle.fourierCoeff (fun x : A => (f x : ℂ)) k =
      ∫ t in (-1/2)..(1/2), g k t := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-1/2)]
    norm_num [g, smul_eq_mul]
  have hi (k : ℤ) : IntervalIntegrable (g k) volume (-1/2) (1/2) :=
    Continuous.intervalIntegrable (by unfold g; fun_prop) _ _
  unfold S L
  simp only [he]
  simp_rw [← integral_add (hi _) (hi _)]
  rw [← intervalIntegral.integral_finsetSum (fun (k : ℕ) _ => (hi (-(k+1 : ℤ))).add (hi (k+1))),
    ← integral_add (hi _) (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _),
    ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [g, D, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, add_mul, Finset.sum_mul, neg_neg,
    neg_zero, AddCircle.fourier_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← add_mul, AddCircle.fourier_neg, Complex.add_conj]
  push_cast
  rfl

-- The consecutive sine differences telescope (real form of the geometric sum).
lemma sine (n : ℕ) (t : ℝ) :
    D n t * sin (π*t) = sin ((2*n+1 : ℝ)*(π*t)) := by
  rw [coeD]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h := sin_sub_sin ((2*((n : ℝ)+1)+1)*(π*t)) ((2*(n : ℝ)+1)*(π*t))
    ring_nf at h ih ⊢
    linarith

def mass (n : ℕ) := ∫ t : ℝ in (-1/2)..(1/2), |D n t|

lemma wave (k : ℕ) :
    2/π ≤ ∫ s : ℝ in (k : ℝ)..↑(k+1), |sin (π*s)| := by
  refine le_trans ?_ (intervalIntegral.abs_integral_le_integral_abs (by norm_cast; omega))
  rw [integral_comp_mul_left sin pi_ne_zero, smul_eq_mul, integral_sin,
    mul_comm π, mul_comm π, cos_nat_mul_pi, cos_nat_mul_pi, pow_succ,
    show (-1 : ℝ)^k - (-1)^k * -1 = 2 * (-1)^k by ring,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (inv_pos.mpr pi_pos)]
  exact le_of_eq (by ring)

lemma lower (n : ℕ) :
    4/π^2 * (∑ k ∈ Finset.range n, 1 / ((k : ℝ)+1)) ≤ mass n := by
  let b := 2*(n : ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  let H (s : ℝ) := |D n ((b⁻¹*s : ℝ) : A)|
  have hc : Continuous H := by unfold H; fun_prop
  have piece (k : ℕ) : 4/π^2 * (1 / ((k : ℝ)+1)) ≤
      2/b * ∫ s in (k : ℝ)..↑(k+1), H s := by
    have hk : 0 < (k : ℝ)+1 := by positivity
    have cmp : 2/π ≤ ∫ s in (k : ℝ)..↑(k+1), H s * (π*((k : ℝ)+1)/b) := by
      refine (wave k).trans (intervalIntegral.integral_mono_on (by norm_cast; omega)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((hc.mul continuous_const).intervalIntegrable _ _) ?_)
      intro s hs
      have hs0 : 0 ≤ s := (Nat.cast_nonneg k).trans hs.1
      have h := sine n (b⁻¹*s)
      rw [show (2*(n : ℝ)+1)*(π*(b⁻¹*s)) = π*s by change b * _ = _; field_simp] at h
      rw [← h, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sin_le_abs).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ π*(b⁻¹*s))]
      have hs1 : s ≤ (k : ℝ)+1 := by exact_mod_cast hs.2
      calc
        _ ≤ π*(b⁻¹*((k : ℝ)+1)) := by gcongr
        _ = _ := by ring
    rw [intervalIntegral.integral_mul_const] at cmp
    field_simp at cmp ⊢
    nlinarith
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun k _ => piece k)).trans
  rw [← Finset.mul_sum, sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
    (fun _ _ => hc.intervalIntegrable _ _), Nat.cast_zero]
  have ext := intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) (Nat.cast_nonneg n)
    (show (n : ℝ) ≤ b/2 by unfold b; linarith)
    (Filter.Eventually.of_forall (fun s => show 0 ≤ H s from abs_nonneg _))
    (hc.intervalIntegrable 0 (b/2) (μ := volume))
  apply (mul_le_mul_of_nonneg_left ext (by positivity : 0 ≤ 2/b)).trans
  let G (t : ℝ) := |D n (t : A)|
  have cg : Continuous G := by unfold G; fun_prop
  have even : (fun t => G (-t)) = G := by
    ext t
    simp [G, coeD, mul_neg]
  have half := integral_comp_neg (a := 0) (b := 1/2) G
  rw [even, neg_zero, show -(1/2 : ℝ) = -1/2 by ring] at half
  change 2/b * (∫ s in (0:ℝ)..b/2, G (b⁻¹*s)) ≤ ∫ t in (-1/2)..(1/2), G t
  rw [integral_comp_mul_left G (inv_ne_zero hb.ne'), mul_zero, inv_inv,
    show b⁻¹*(b/2) = 1/2 by field_simp, smul_eq_mul,
    ← integral_add_adjacent_intervals (cg.intervalIntegrable (-1/2) 0) (cg.intervalIntegrable _ _), ← half]
  exact le_of_eq (by field_simp; ring)

lemma test (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : F, ‖g‖ ≤ 1 ∧ mass n - ε ≤ L n g := by
  let g : F := ⟨fun x => D n x / (|D n x| + ε),
    (dc n).div ((dc n).abs.add continuous_const) (fun _ => by positivity)⟩
  refine ⟨g, (g.norm_le zero_le_one).mpr ?_, ?_⟩
  · intro x
    change ‖D n x / (|D n x| + ε)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < |D n x| + ε),
      div_le_iff₀ (by positivity)]
    linarith
  · have cmp : (∫ t : ℝ in (-1/2)..(1/2), |D n t| - ε) ≤ L n g := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t _
      change |D n t| - ε ≤ D n t * (D n t / (|D n t| + ε))
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (D n t)]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at cmp
    unfold mass
    convert cmp using 1
    ring

lemma li (n : ℕ) (f : F) :
    IntervalIntegrable (fun t : ℝ => D n t * f t) volume (-1/2) (1/2) :=
  Continuous.intervalIntegrable (by fun_prop) _ _

def op (n : ℕ) : F →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := L n
       map_add' := by
         intro f g
         simp only [L, ContinuousMap.add_apply, mul_add, intervalIntegral.integral_add (li n f) (li n g)]
       map_smul' := by
         intro r f
         simp only [L, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
           ← intervalIntegral.integral_const_mul]
         apply intervalIntegral.integral_congr
         intro t _
         ring } : F →ₗ[ℝ] ℝ) (mass n) (by
      intro f
      change ‖L n f‖ ≤ mass n * ‖f‖
      unfold L mass
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_mul_const]
      apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (t : A)) (abs_nonneg _))

/-- ana.fourier.divergence.proof. A real continuous witness on the period-one circle. -/
theorem divergence : ∃ f : F, (∀ C : ℝ, ∃ n, C < ‖S f n‖) ∧
    ∀ z, ¬ Tendsto (S f) atTop (𝓝 z) := by
  have bad : ∃ f : F, ∀ C : ℝ, ∃ n, C < ‖S f n‖ := by
    by_contra! h
    have pointwise (f : F) : ∃ C : ℝ, ∀ n, ‖op n f‖ ≤ C := by
      obtain ⟨C, hc⟩ := h f
      refine ⟨C, fun n => ?_⟩
      change ‖L n f‖ ≤ C
      simpa only [representation, Complex.norm_real] using hc n
    obtain ⟨C, hc⟩ := banach_steinhaus pointwise
    obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop ((C+1)/(4/π^2)))).exists
    rw [div_lt_iff₀' (by positivity)] at hn
    obtain ⟨g, hg, ht⟩ := test n one_pos
    have bound : L n g ≤ C := calc
      _ ≤ ‖op n g‖ := le_abs_self _
      _ ≤ ‖op n‖ * ‖g‖ := (op n).le_opNorm _
      _ ≤ ‖op n‖ := mul_le_of_le_one_right (norm_nonneg (op n)) hg
      _ ≤ C := hc n
    linarith [lower n]
  obtain ⟨f, hf⟩ := bad
  refine ⟨f, hf, fun z hz => ?_⟩
  obtain ⟨C, hc⟩ := hz.norm.bddAbove_range
  obtain ⟨n, hn⟩ := hf C
  exact hn.not_ge (hc (mem_range_self n))

end
end Arche.Lessons.FourierSeries.Divergence
