import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingSpecPiecesTwoIslands1.Soft

open Filter
open scoped Topology

noncomputable def g (x : ℝ) := 3*x^2-2*x^3

example : g (-0.3) = 0.324 := by norm_num [g]

lemma unit (y : ℝ) (lo : 0 ≤ y) (hi : y < 1/2) :
    Tendsto (fun n : ℕ => g^[n] y) atTop (𝓝 0) := by
  let q := 3*y-2*y^2
  have qp : 0 ≤ q := by unfold q; nlinarith
  have qu : q < 1 := by unfold q; nlinarith
  have bounds (n : ℕ) : 0 ≤ g^[n] y ∧ g^[n] y ≤ y ∧ g^[n] y ≤ q^n*y := by
    induction n with
    | zero => simp [lo]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let z := g^[n] y
      have p : 0 ≤ z := ih.1
      have l : z ≤ y := ih.2.1
      have r : 3*z-2*z^2 ≤ q := by
        unfold q
        nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 3-2*(y+z) by linarith)]
      have t : g z ≤ q*z := by
        unfold g
        nlinarith [mul_le_mul_of_nonneg_right r p]
      refine ⟨?_,t.trans ((mul_le_of_le_one_left p qu.le).trans l),?_⟩
      · change 0 ≤ g z
        unfold g
        nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 3-2*z by linarith)]
      · rw [pow_succ',mul_assoc]
        exact t.trans (mul_le_mul_of_nonneg_left ih.2.2 qp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qp qu).mul_const y)
    (fun n => (bounds n).1) (fun n => (bounds n).2.2)

lemma left (x : ℝ) (lo : -0.3 ≤ x) (hi : x < 1/2) :
    Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 0) := by
  have p : 0 ≤ g x := by
    unfold g
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3-2*x by linarith)]
  have u : g x < 1/2 := by
    have h : 0 < 1+2*x-2*x^2 := by
      nlinarith [mul_nonneg (show 0 ≤ x+0.3 by linarith) (sub_nonneg.mpr hi.le)]
    unfold g
    nlinarith [mul_pos (sub_pos.mpr hi) h]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Function.iterate_succ_apply] using unit (g x) p u

theorem certificate :
    (∀ x : ℝ, -0.3 ≤ x → x < 1/2 → Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 0)) ∧
    (∀ x : ℝ, 1/2 < x → x ≤ 1.3 → Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 1)) ∧
    g (1/2) = 1/2 := by
  refine ⟨left,?_,by norm_num [g]⟩
  intro x lo hi
  have symm (n : ℕ) : g^[n] x = 1 - g^[n] (1-x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      unfold g
      ring
  simp_rw [symm]
  simpa using (left (1-x) (by linarith) (by linarith)).const_sub 1

end Arche.Lessons.Astra.ClaimsDevRingSpecPiecesTwoIslands1.Soft
