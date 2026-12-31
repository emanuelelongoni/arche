import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Forms

open Polynomial Filter Topology

/-- The coefficient of x^(d-i) y^i is coefficient i of p. -/
def form (d : ℕ) (p : ℂ[X]) (x y : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (d+1), p.coeff i * x^(d-i) * y^i

lemma homogeneous (d : ℕ) (p : ℂ[X]) (c x y : ℂ) :
    form d p (c*x) (c*y) = c^d * form d p x y := by
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  calc
    _ = (c^(d-i)*c^i) * (p.coeff i * x^(d-i) * y^i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel h]

variable {p : ℂ[X]} {d k : ℕ}

lemma affine (h : p.natDegree ≤ d) (t : ℂ) : form d p 1 t = p.eval t := by
  simp [form, eval_eq_sum_range' (Nat.lt_succ_of_le h)]

lemma reciprocal (h : p.natDegree ≤ d) (s : ℂ) :
    form d p s 1 = (p.reflect d).eval s := by
  have hd : (p.reflect d).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl h)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp [coeff_reflect, revAt_le (Nat.sub_le d i), Nat.sub_sub_self hi']

lemma infinity (hp : p ≠ 0) (h : p.natDegree ≤ d) :
    (p.reflect d).rootMultiplicity 0 = d - p.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self h]
    exact leadingCoeff_ne_zero.mpr hp
  · apply le_natTrailingDegree (mt reflect_eq_zero_iff.mp hp)
    intro i hi
    rw [coeff_reflect, revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A polynomial in a line coordinate w and a base coordinate t. -/
def chart (v : ℕ) (p : ℂ[X]) (z : ℂ × ℂ) : ℂ := z.1^v * p.eval z.2

/-- Divisibility in continuous germs at every point of the line w = 0. -/
def exactOrder (v : ℕ) (f : ℂ × ℂ → ℂ) : Prop :=
  (∃ g : ℂ × ℂ → ℂ, Continuous g ∧ ∀ z, f z = z.1^v * g z) ∧
  ∀ t : ℂ, ¬ ∃ g : ℂ × ℂ → ℂ, ∀ᶠ z in 𝓝 ((0 : ℂ), t),
    ContinuousAt g z ∧ f z = z.1^(v+1) * g z

lemma order (hp : p ≠ 0) (v : ℕ) : exactOrder v (chart v p) := by
  refine ⟨⟨fun z => p.eval z.2, p.continuous.comp continuous_snd, fun z => rfl⟩, ?_⟩
  rintro t ⟨g, hg⟩
  obtain ⟨u, hu, b, hb, H⟩ := mem_nhds_prod_iff.mp hg
  apply hp
  apply p.eq_zero_of_infinite_isRoot
  apply (infinite_of_mem_nhds t hb).mono
  intro a ha
  have hc : ContinuousAt (fun w : ℂ => g (w,a)) 0 :=
    (H (show ((0 : ℂ),a) ∈ u ×ˢ b from ⟨mem_of_mem_nhds hu, ha⟩)).1.comp (f := fun w : ℂ => (w,a))
      (continuous_id.prodMk continuous_const).continuousAt
  have he : (fun w : ℂ => w * g (w,a)) =ᶠ[𝓝[≠] 0] fun _ => p.eval a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hu, self_mem_nhdsWithin] with w hw hn
    have e : w^v * p.eval a = w^(v+1) * g (w,a) :=
      (H (show (w,a) ∈ u ×ˢ b from ⟨hw,ha⟩)).2
    rw [pow_succ, mul_assoc] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (show w ≠ 0 from hn)) e.symm
  have ht := (continuousAt_id.mul hc).continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  have heq : p.eval a = 0 * g (0,a) := tendsto_nhds_unique tendsto_const_nhds
    (ht.tendsto.congr' he)
  exact heq.trans (zero_mul _)

lemma overlap (h : p.natDegree ≤ d) (hk : k ∣ d) (w t : ℂ) (ht : t ≠ 0) :
    chart (d/k) p (w,t) = chart (d/k) (p.reflect d) (w*t^k,t⁻¹) := by
  have H := homogeneous d p t t⁻¹ 1
  rw [mul_inv_cancel₀ ht, mul_one, affine h, reciprocal h] at H
  simp only [chart, H, mul_pow, ← pow_mul, Nat.mul_div_cancel' hk, mul_assoc]

/-- Count the finite points in the first slope chart and add the missing point
using the second chart. Its coordinate there is zero. -/
def contacts (d : ℕ) (p : ℂ[X]) : ℕ :=
  p.roots.card + (p.reflect d).rootMultiplicity 0

def Formula (k d : ℕ) (p : ℂ[X]) : Prop :=
  (∀ c x y, form d p (c*x) (c*y) = c^d * form d p x y) ∧
  (∀ x t, form d p x (x*t) = chart (d/k) p (x^k,t)) ∧
  (∀ y s, form d p (y*s) y = chart (d/k) (p.reflect d) (y^k,s)) ∧
  (∀ w t, t ≠ 0 → chart (d/k) p (w,t) = chart (d/k) (p.reflect d) (w*t^k,t⁻¹)) ∧
  exactOrder (d/k) (chart (d/k) p) ∧
  exactOrder (d/k) (chart (d/k) (p.reflect d)) ∧
  (∀ t, form d p 1 t = p.eval t) ∧
  (∀ s, form d p s 1 = (p.reflect d).eval s) ∧
  (∀ t : ℂ, p.roots.count t = p.rootMultiplicity t) ∧
  (p.reflect d).rootMultiplicity 0 = d - p.natDegree ∧
  contacts d p = d ∧ contacts d p = k * (d/k)

lemma formula (hp : p ≠ 0) (h : p.natDegree ≤ d) (hk : k ∣ d) : Formula k d p := by
  have hc : contacts d p = d := by
    rw [contacts, IsAlgClosed.card_roots_eq_natDegree, infinity hp h, Nat.add_sub_of_le h]
  refine ⟨homogeneous d p, ?_, ?_, overlap h hk, order hp _,
    order (mt reflect_eq_zero_iff.mp hp) _, affine h, reciprocal h,
    fun _ => count_roots p, infinity hp h, hc, hc.trans (Nat.mul_div_cancel' hk).symm⟩
  · intro x t
    have H := homogeneous d p x 1 t
    rw [mul_one, affine h] at H
    simpa only [chart, ← pow_mul, Nat.mul_div_cancel' hk] using H
  · intro y s
    have H := homogeneous d p y s 1
    rw [mul_one, reciprocal h] at H
    simpa only [chart, ← pow_mul, Nat.mul_div_cancel' hk] using H

def Result : Prop :=
  (∀ k d : ℕ, 2 ≤ k → k ∣ d → ∀ p : ℂ[X], p ≠ 0 → p.natDegree ≤ d → Formula k d p) ∧
  ((∀ x y, form 3 1 x y = x^3) ∧ Formula 3 3 1 ∧
    exactOrder 1 (chart 1 1) ∧ (reflect 3 (1 : ℂ[X])).rootMultiplicity 0 = 3 ∧
    contacts 3 1 = 3 ∧ contacts 3 1 ≠ 2 * 1)

theorem certificate : Result := by
  have h : (1 : ℂ[X]).natDegree ≤ 3 := by simp
  have hi := infinity one_ne_zero h
  rw [natDegree_one, Nat.sub_zero] at hi
  have hc : contacts 3 1 = 3 := by rw [contacts, hi]; simp
  refine ⟨fun _ _ _ hk _ hp hd => formula hp hd hk, ?_, formula one_ne_zero h (dvd_refl _),
    order one_ne_zero _, hi, hc, by rw [hc]; decide⟩
  intro x y
  simp [form, coeff_one, Finset.sum_ite_eq']

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Forms
