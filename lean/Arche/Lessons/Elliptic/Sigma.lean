import Mathlib

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Sigma

open Complex

/-- ana.elliptic.sigma.proof, the summable cubic majorant (zero term set to zero). -/
theorem majorant (L : PeriodPair) (r : ℝ) :
    Summable (fun l : L.lattice => r^3 / ‖(l : ℂ)‖^3) := by
  simpa [div_eq_mul_inv, norm_pow] using
    ((L.hasSum_sumInvPow 0 (r := 3) (by decide)).summable.norm.mul_left (r^3))

def factor (w z : ℂ) := (1-z/w)*exp (z/w+z^2/(2*w^2))

lemma df (w z : ℂ) : HasDerivAt (factor w)
    ((0-1/w)*exp (z/w+z^2/(2*w^2)) +
    (1-z/w)*(exp (z/w+z^2/(2*w^2))*(1/w+2*z/(2*w^2)))) z := by
  have h := hasDerivAt_id' z
  simpa [factor] using! (((hasDerivAt_const z (1 : ℂ)).sub (h.div_const w)).mul
    (((h.div_const w).add ((h.pow 2).div_const (2*w^2))).cexp))

/-- ana.elliptic.sigma.proof, each nonzero lattice factor has just one
zero and this zero is simple. -/
theorem simple (w : ℂ) (hw : w ≠ 0) :
    (∀ z, factor w z = 0 ↔ z = w) ∧ deriv (factor w) w ≠ 0 := by
  constructor
  · intro z
    simp [factor, sub_eq_zero, eq_comm (a := (1:ℂ)), div_eq_iff hw]
  · rw [(df w w).deriv]
    simp [hw]

lemma logFactor (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ w) :
    deriv (factor w) z / factor w z = 1/(z-w)+1/w+z/w^2 := by
  rw [(df w z).deriv, factor]
  have hn : 1-z/w ≠ 0 := sub_ne_zero.mpr (fun h => hz (by
    simpa using (div_eq_iff hw).mp h.symm))
  have hs := sub_ne_zero.mpr hz
  have he := exp_ne_zero (z/w+z^2/(2*w^2))
  field_simp
  ring

/-- ana.elliptic.sigma.proof, the differentiated logarithmic derivative
of one factor is the negative of its Weierstrass summand. -/
theorem summand (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ w) :
    HasDerivAt (fun t => deriv (factor w) t / factor w t)
      (-(1/(z-w)^2 - 1/w^2)) z := by
  have h := hasDerivAt_id' z
  have hd := ((((h.sub_const w).inv (sub_ne_zero.mpr hz)).add_const (1/w)).add
    (h.div_const (w^2)))
  have ht : HasDerivAt (fun t => 1/(t-w)+1/w+t/w^2) (-(1/(z-w)^2 - 1/w^2)) z := by
    convert hd using 1
    · ext t; simp
    · ring
  apply ht.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with t ht'
  exact logFactor w t hw ht'

variable {ι : Type} [Fintype ι]

/-- ana.elliptic.sigma.proof, balancing the representatives, including
the empty family. -/
theorem balance (L : PeriodPair) (a b : ι → ℂ)
    (h : (∑ i, a i) - ∑ i, b i ∈ L.lattice) :
    ∃ c : ι → ℂ, (∀ i, a i - c i ∈ L.lattice) ∧ ∑ i, c i = ∑ i, b i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨a, by simp, by simp⟩
  | inr he =>
    obtain ⟨j⟩ := he
    let l := (∑ i, a i) - ∑ i, b i
    refine ⟨fun i => a i - if i = j then l else 0, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · simpa [hi,l] using h
      · simp [hi]
    · rw [Finset.sum_sub_distrib]
      simp [l]

/-- ana.elliptic.sigma.proof, cancellation for arbitrary exponential
multipliers and arbitrary factor values, including repeated arguments. -/
theorem cancel (a b x y : ι → ℂ) (η ζ z : ℂ) (h : ∑ i, a i = ∑ i, b i) :
    ∏ i, (exp (η*(z-a i)+ζ)*x i)/(exp (η*(z-b i)+ζ)*y i) = ∏ i, x i/y i := by
  have he : (∑ i, (η*(z-a i)+ζ)) = ∑ i, (η*(z-b i)+ζ) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, he,
    mul_div_mul_left _ _ (exp_ne_zero _)]

end Arche.Lessons.Elliptic.Sigma
