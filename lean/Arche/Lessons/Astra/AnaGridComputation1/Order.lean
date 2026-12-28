import Mathlib
namespace Arche.Lessons.Astra.AnaGridComputation1.Order
open MeasureTheory Set Real Filter Topology
noncomputable section

def step (s : Finset ℤ) (a : ℤ → ℝ) (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  ∑ m ∈ s, a m * v (x - m * h)

theorem certificate (s : Finset ℤ) (a : ℤ → ℝ) (h r : ℝ) (hh : 0 < h) :
    (Monotone (step s a h) ↔ ∀ m ∈ s, 0 ≤ a m) ∧
    ((∀ m ∈ s, 0 ≤ a m) →
      (∀ x, step s a h (fun _ => 1) x = 1) →
      (∀ x, step s a h id x = x - r*h) →
      (∀ x, step s a h (fun y => y^2) x = (x - r*h)^2) →
      ∃ i ∈ s, (i : ℝ) = r ∧ a i = 1 ∧ ∀ m ∈ s, m ≠ i → a m = 0) := by
  classical
  constructor
  · constructor
    · intro mono i hi
      let w : ℝ → ℝ := fun y => if y = 0 - i*h then 1 else 0
      have hw : (fun _ : ℝ => (0 : ℝ)) ≤ w := by intro y; unfold w; split <;> norm_num
      have b := mono hw 0
      unfold step at b
      rw [Finset.sum_eq_single_of_mem i hi (f := fun m : ℤ => a m * w (0 - m*h))] at b
      · simpa [w] using b
      · intro m _ ne
        simp [w, ne, hh.ne']
    · intro hn v w hv x
      exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hv _) (hn m hm)
  intro hn h0 h1 h2
  have z := h0 0
  have l := h1 0
  have q := h2 0
  simp only [step, id_eq, mul_one] at z l q
  have variance : ∑ m ∈ s, a m * ((0 - m*h) - (0 - r*h))^2 = 0 := by
    calc
      _ = (∑ m ∈ s, a m * (0 - m*h)^2) -
          2*(0-r*h)*(∑ m ∈ s, a m * (0 - m*h)) + (0-r*h)^2*(∑ m ∈ s, a m) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intros; ring
      _ = 0 := by rw [l, q, z]; ring
  have zero (m : ℤ) (hm : m ∈ s) (ne : (m : ℝ) ≠ r) : a m = 0 := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hn j hj) (sq_nonneg _))).mp variance m hm
    exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr
      (fun he => ne (mul_right_cancel₀ hh.ne' (by linarith)))))
  by_cases ex : ∃ i ∈ s, (i : ℝ) = r
  · obtain ⟨i,hi,hr⟩ := ex
    have rest : ∀ m ∈ s, m ≠ i → a m = 0 := by
      intro m hm ne
      apply zero m hm
      rw [← hr]
      exact_mod_cast ne
    rw [Finset.sum_eq_single_of_mem i hi rest] at z
    exact ⟨i,hi,hr,z,rest⟩
  · push Not at ex
    rw [Finset.sum_eq_zero (fun m hm => zero m hm (ex m hm))] at z
    norm_num at z

end
end Arche.Lessons.Astra.AnaGridComputation1.Order
