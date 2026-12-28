import Arche.Lessons.Astra.NtOscillation1.Mean
namespace Arche.Lessons.Astra.NtOscillation1.Window
noncomputable section
open MeasureTheory Set Mean
open scoped ComplexOrder ComplexConjugate
def win (T x : ℝ) := Ioc (x-T) x
def len (T x : ℝ) := max (T-|x|) 0
lemma overlap (T x y : ℝ) :
    volume.real (win T x ∩ win T y) = len T (x-y) := by
  rw [win, win, Ioc_inter_Ioc, Real.volume_real_Ioc, len]
  congr 1
  cases le_total x y with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h,
      max_eq_right (by linarith)]; ring
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h,
      max_eq_left (by linarith)]; ring

theorem window {ι : Type} (s : Finset ι) (m : ι → ℝ) (T v u : ℝ) :
    0 ≤ ∑ p ∈ s ×ˢ s, (↑(len T (m p.1-m p.2)) * wave (m p.1-m p.2) v) *
      wave (m p.1-m p.2) (-u) := by
  let F (p : ι × ι) := (win T (m p.1) ∩ win T (m p.2)).indicator
    (fun _ => wave (m p.1) (v-u) * conj (wave (m p.2) (v-u)))
  have hi : ∀ p ∈ s ×ˢ s, Integrable (F p) := by
    intro p _
    unfold F win
    rw [Ioc_inter_Ioc]
    exact (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by simp))
  have hp : 0 ≤ ∫ y, ∑ p ∈ s ×ˢ s, F p y := by
    apply integral_nonneg
    intro y
    let R (i : ι) := (win T (m i)).indicator (fun _ => wave (m i) (v-u)) y
    have h : ∑ p ∈ s ×ˢ s, F p y = (∑ i ∈ s, R i) * conj (∑ i ∈ s, R i) := by
      rw [Finset.sum_product, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases a : y ∈ win T (m i) <;> by_cases b : y ∈ win T (m j) <;>
        simp [R,F,indicator,a,b]
    change 0 ≤ ∑ p ∈ s ×ˢ s, F p y
    rw [h, Complex.mul_conj]
    exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _,rfl⟩
  rw [integral_finsetSum _ hi] at hp
  refine hp.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
  unfold F
  rw [integral_indicator (show MeasurableSet (win T (m p.1) ∩ win T (m p.2)) from measurableSet_Ioc.inter measurableSet_Ioc),
    setIntegral_const, overlap, Complex.real_smul, wave, wave, wave, wave, ← Complex.exp_conj]
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub,
    Complex.ofReal_neg, ← Complex.exp_add, mul_assoc]
  congr 2
  ring
end
end Arche.Lessons.Astra.NtOscillation1.Window
