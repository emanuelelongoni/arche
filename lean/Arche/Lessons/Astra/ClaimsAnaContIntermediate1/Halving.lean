import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Halving

open Filter Set Topology

noncomputable section

/-- Subtract the target value before bisecting. A tie keeps the right half. -/
def cut (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if f m ≤ 0 then (m, p.2) else (p.1, m)

def run (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) := (cut f)^[n] (a, b)

lemma step (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    run f a b (n+1) = cut f (run f a b n) := Function.iterate_succ_apply' _ _ _

lemma width (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    (run f a b n).2 - (run f a b n).1 = (b-a) / 2^n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [step, pow_succ, div_mul_eq_div_div, ← ih]
    unfold cut
    dsimp
    split <;> dsimp <;> ring

def squareRun := run (fun x => x^2 - 2) 1 2

theorem how_many_halvings :
    (∀ n, (squareRun n).2 - (squareRun n).1 = 1 / 2^n) ∧
    IsLeast {n : ℕ | (squareRun n).2 - (squareRun n).1 < 1 / 1000} 10 := by
  have hw (n : ℕ) : (squareRun n).2 - (squareRun n).1 = 1 / 2^n := by
    unfold squareRun
    rw [width]
    norm_num
  refine ⟨hw, ?_, ?_⟩
  · norm_num [hw]
  · intro n hn
    change (squareRun n).2 - (squareRun n).1 < 1 / 1000 at hn
    rw [hw] at hn
    by_contra! h
    have le : (2:ℝ)^n ≤ 2^9 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hn
    linarith

def cubic (x : ℝ) := (x - 1) * (x - 2) * (x - 5/2)

def trial := run cubic 0 3

lemma first : trial 1 = (0, 3/2) := by
  norm_num [trial, run, cut, cubic]

lemma bracket (n : ℕ) : (trial n).1 ≤ 1 ∧ 1 ≤ (trial n).2 := by
  cases n with
  | zero => norm_num [trial, run]
  | succ n =>
    suffices (trial (n+1)).1 ≤ 1 ∧ 1 ≤ (trial (n+1)).2 ∧ (trial (n+1)).2 ≤ 3/2 from
      ⟨this.1, this.2.1⟩
    induction n with
    | zero => norm_num [first]
    | succ n ih =>
      have eq : trial (n+1+1) = cut cubic (trial (n+1)) := step _ _ _ _
      let m := ((trial (n+1)).1 + (trial (n+1)).2) / 2
      have hm : m ≤ 3/2 := by dsimp [m]; linarith
      have hs : cubic m ≤ 0 ↔ m ≤ 1 := by
        unfold cubic
        rw [mul_assoc, mul_nonpos_iff]
        have h : 0 < (m - 2) * (m - 5/2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        simp [h.le, not_le.mpr h]
      rw [eq]
      unfold cut
      dsimp only
      split_ifs with h
      · exact ⟨hs.mp h, ih.2⟩
      · exact ⟨ih.1, le_of_not_ge (mt hs.mpr h), hm⟩

theorem which_root :
    trial 1 = (0, 3/2) ∧
    Tendsto (fun n => (trial n).1) atTop (𝓝 1) ∧
    Tendsto (fun n => (trial n).2) atTop (𝓝 1) ∧
    cubic 1 = 0 ∧ cubic (5/2) = 0 ∧
    IsGreatest {x ∈ Icc (0:ℝ) 3 | cubic x ≤ 0} (5/2) := by
  have hw : Tendsto (fun n => (trial n).2 - (trial n).1) atTop (𝓝 0) := by
    simp_rw [trial, width, div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).const_mul (3:ℝ)
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine ⟨first, ?_, ?_, by norm_num [cubic], by norm_num [cubic], by norm_num [cubic], ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => 1 - ((trial n).2 - (trial n).1)) atTop (𝓝 1) by
        simpa using hc.sub hw) hc
      (fun n => by linarith [(bracket n).2]) (fun n => (bracket n).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc
      (show Tendsto (fun n => 1 + ((trial n).2 - (trial n).1)) atTop (𝓝 1) by
        simpa using hc.add hw)
      (fun n => (bracket n).2) (fun n => by linarith [(bracket n).1])
  · intro x hx
    by_contra! h
    exact (not_lt.mpr hx.2) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

end
end Arche.Lessons.Astra.ClaimsAnaContIntermediate1.Halving
