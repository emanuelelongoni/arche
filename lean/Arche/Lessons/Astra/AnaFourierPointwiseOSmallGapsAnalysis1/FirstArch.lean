import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Strips
import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Rising
import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Behind
import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Digits

/-! ana.fourier-pointwise.first-arch.proof. Step 6. Use the integral bound below, the two peak estimates above, then oddness and periodicity. The limiting values exclude every smaller bound. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.FirstArch

open Set Metric Filter Topology
open scoped unitInterval
open Real Function _root_.MeasureTheory Shared Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.Shared (sum_shift)
open scoped Classical
set_option maxHeartbeats 650000


lemma half {n : ℕ} (h : 1 ≤ n) {x : ℝ} (m : x ∈ Icc (0:ℝ) (1/2)) :
    |sines n x| < S := by
  apply abs_lt.mpr
  constructor
  · have lower : -(π/2) ≤ sines n x := by
      rw [sines_eq]
      linarith [mul_nonneg pi_pos.le (between n m.1 m.2).1,
        mul_le_mul_of_nonneg_left m.2 pi_pos.le]
    linarith [Digits.digits.1,pi_lt_d2]
  · rcases le_total x (peak n) with a|a
    · exact (Rising.before h ⟨m.1,a⟩).2.trans_lt (Strips.squeeze n).2
    exact Behind.after h a m.2

lemma odd (n : ℕ) (x : ℝ) : sines n (-x) = -sines n x := by
  simp [sines,← Finset.sum_neg_distrib,neg_div]

lemma period (n : ℕ) : Periodic (sines n) 1 := by
  intro x
  apply Finset.sum_congr rfl
  intro k _
  have e := sin_add_nat_mul_two_pi (2*π*(k+1)*x) (k+1)
  push_cast at e
  rw [show 2*π*(k+1)*(x+1) = 2*π*(k+1)*x + (k+1)*(2*π) by ring,e]

lemma bound {n : ℕ} (h : 1 ≤ n) (x : ℝ) : |sines n x| < S := by
  obtain ⟨y,hy,e⟩ := (period n).exists_mem_Ico zero_lt_one x (-(1/2))
  rw [e]
  rcases le_total 0 y with g|g
  · exact half h ⟨g,by linarith [hy.2]⟩
  rw [← abs_neg,← odd]
  exact half h ⟨by linarith,by linarith [hy.1]⟩

def sum (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.Icc 1 n, sin (2*π*k*x) / k

lemma reindex (n : ℕ) : sum n = sines n := by
  funext x
  rw [sum,sum_shift,sines]
  simp

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |sum n x| < S) ∧
    Tendsto (fun n => sum n (1/(2*((n:ℝ)+1)))) atTop (𝓝 S) ∧
    IsLeast {B : ℝ | ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |sum n x| ≤ B} S ∧
    IsLeast {B : ℝ | ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, sum n x ≤ B} S ∧
    1.851 < S ∧ S < 1.853 := by
  simp only [reindex]
  have best (B) (b : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, sines n x ≤ B) : S ≤ B :=
    le_of_tendsto Strips.limit ((eventually_ge_atTop (1:ℕ)).mono fun n hn => b n hn (peak n))
  have a (n : ℕ) (hn : 1 ≤ n) (x) := (bound hn x).le
  exact ⟨fun _ h => bound h,Strips.limit,⟨a,fun B b =>
    best B fun n h x => (le_abs_self _).trans (b n h x)⟩,
    ⟨fun n h x => (le_abs_self _).trans (a n h x),fun B b => best B b⟩,
    by linarith [Digits.digits.1],by linarith [Digits.digits.2]⟩

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.FirstArch
