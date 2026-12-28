import Arche.Lessons.FourierSeries.Wirtinger

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Ratio

open Arche.Lessons.FourierSeries.Smooth Arche.Lessons.FourierSeries.Wirtinger
open MeasureTheory ComplexConjugate
open scoped Real

noncomputable section

def square (f : F) : ℝ := ∫ x in (0:ℝ)..1, ‖f (x : T)‖^2

lemma square_eq (f : F) : square f = energy f := by
  rw [energy, μ, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simpa [square] using AddCircle.intervalIntegral_preimage 1 0 (fun x => ‖f x‖^2)

def valid (P : F → Prop) : Set ℤ :=
  {k | ∀ f g : F, D f g → f ≠ 0 → P f → (k:ℝ) * π^2 * square f ≤ square g}

lemma coeff (m n : ℤ) : a (e m) n = if n = m then 1 else 0 := by
  simp [a, e, AddCircle.fourierCoeff_fourier, Pi.single_apply]

lemma sharp (P : F → Prop) (m : ℤ) (hm : P (e m))
    (h : ∀ f : F, P f → ∀ n : ℤ, a f n ≠ 0 → m^2 ≤ n^2) :
    IsGreatest (valid P) (4 * m^2) := by
  constructor
  · intro f g hd _ hp
    rw [square_eq, square_eq]
    refine hasSum_le ?_ ((parseval f).mul_left _) (weighted hd)
    intro n
    by_cases hn : a f n = 0
    · simp [hn]
    have hn' : (m:ℝ)^2 ≤ (n:ℝ)^2 := by exact_mod_cast h f hp n hn
    push_cast
    rw [show 4 * (m:ℝ)^2 * π^2 = 4 * π^2 * (m:ℝ)^2 by ring]
    gcongr
  · intro k hk
    let g : F := (w * (m:ℂ)) • e m
    have hd : D (e m) g := by
      intro x
      simpa only [g, smul_apply, smul_eq_mul, e, w, Complex.ofReal_one,
        div_one] using AddCircle.hasDerivAt_fourier 1 m x
    have ne : e m ≠ 0 := by
      intro he
      have hh := AddCircle.fourier_norm (T := 1) m
      change ‖e m‖ = 1 at hh
      simp [he] at hh
    have hle := hk (e m) g hd ne hm
    rw [square_eq, square_eq, ← (parseval (e m)).tsum_eq, ← (weighted hd).tsum_eq,
      tsum_eq_single m (by intro n hn; simp [coeff, hn]),
      tsum_eq_single m (by intro n hn; simp [coeff, hn])] at hle
    simp only [coeff, ite_true, norm_one, one_pow, mul_one] at hle
    rw [show 4 * π^2 * (m:ℝ)^2 = (4 * (m:ℝ)^2) * π^2 by ring] at hle
    exact_mod_cast (le_of_mul_le_mul_right hle (by positivity))

def halfPeriod (f : F) : Prop := ∀ x : T, f (x + ↑((1:ℝ)/2)) = f x

lemma flip (x : T) : e 1 (x + ↑((1:ℝ)/2)) = -e 1 x := by
  simpa only [Int.cast_one, div_one] using
    AddCircle.fourier_add_half_inv_index (n := 1) one_ne_zero Real.zero_lt_one x

lemma noFirst {f : F} (h : halfPeriod f) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    a f n = 0 := by
  apply integral_eq_zero_of_add_right_eq_neg (g := (↑((1:ℝ)/2) : T))
  intro x
  have he : e (-n) (x + ↑((1:ℝ)/2)) = -e (-n) x := by
    rcases hn with rfl|rfl
    · simp only [e, AddCircle.fourier_neg, show AddCircle.fourier (T := 1) 1
        (x + ↑((1:ℝ)/2)) = -e 1 x from flip x, map_neg]
    · rw [neg_neg]; exact flip x
  change e (-n) (x + ↑((1:ℝ)/2)) • f (x + ↑((1:ℝ)/2)) = -(e (-n) x • f x)
  rw [h x, he, neg_smul]

lemma second : halfPeriod (e 2) := by
  intro x
  have sq (y : T) : e 2 y = e 1 y * e 1 y := AddCircle.fourier_add (m := 1) (n := 1)
  rw [sq, flip, sq, neg_mul_neg]

/-- The three optimal integers, witnessed by the modes 1, 3 and 2, respectively. -/
theorem least_ratio :
    IsGreatest (valid (fun f => a f 0 = 0)) 4 ∧
    IsGreatest (valid (fun f => ∀ n : ℤ, |n| ≤ 2 → a f n = 0)) 36 ∧
    IsGreatest (valid (fun f => a f 0 = 0 ∧ halfPeriod f)) 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4:ℤ) = 4 * 1^2 by norm_num]
    apply sharp _ 1 (by simp [coeff])
    intro f hf n hn
    have ne : n ≠ 0 := by rintro rfl; exact hn hf
    rcases show n ≤ -1 ∨ 1 ≤ n by omega with h|h <;> nlinarith
  · rw [show (36:ℤ) = 4 * 3^2 by norm_num]
    apply sharp _ 3
    · intro n hn
      rw [abs_le] at hn
      simp [coeff, show n ≠ 3 by omega]
    intro f hf n hn
    have hgt : ¬ |n| ≤ 2 := fun h => hn (hf n h)
    rw [abs_le] at hgt
    rcases show n ≤ -3 ∨ 3 ≤ n by omega with h|h <;> nlinarith
  · rw [show (16:ℤ) = 4 * 2^2 by norm_num]
    apply sharp _ 2 ⟨by simp [coeff], second⟩
    intro f hf n hn
    have ne : n ≠ 0 := by rintro rfl; exact hn hf.1
    have notFirst : ¬ (n = 1 ∨ n = -1) := fun h => hn (noFirst hf.2 n h)
    rcases show n ≤ -2 ∨ 2 ≤ n by omega with h|h <;> nlinarith

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Ratio
