import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Marked
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Tags

/-! The exact finite probability of a vertical short diagonal. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Projection

open Finset Shared Labels Concentration Spectral Slice HahnDefs
open scoped Classical Topology
noncomputable section

variable {n t : ℕ}

def vec (n t : ℕ) : Vectors n t :=
  if h : 0 < n ∧ t ≤ n+n then (decomposition_low h.1 h.2).choose else 0

def evals (n t : ℕ) (k : Fin (n+extra n t)) := eig n k.val / (n:ℝ)^2
def level (n : ℕ) := eig n (n-1) / (n:ℝ)^2

theorem data (hn : 0 < n) (ht : t ≤ n+n) :
    ortho (vec n t) ∧ eigen (J n (extra n t)) (fun k => eig n k.val) (vec n t) ∧
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      Uniform.columns n (Uniform.cutWeight n t) = C * low (vec n t) := by
  rw [vec,dite_eq_left (And.intro hn ht)]
  exact (decomposition_low hn ht).choose_spec

theorem threshold (hn : 0 < n) (k : Fin (n+extra n t)) :
    evals n t k ≤ level n ↔ k.val < n := by
  have hp : 0 < (n : ℝ)^2 := by positivity
  rw [evals,level,div_le_div_iff_of_pos_right hp]
  rcases lt_trichotomy k.val (n-1) with h|h|h
  · exact iff_of_true (eig_lt n _ (extra_le n t) h (by omega)).le (by omega)
  · rw [h]; simp [show n-1 < n by omega]
  · exact iff_of_false (eig_lt n _ (extra_le n t) h k.isLt).not_ge (by omega)

theorem low_sum (hn : 0 < n) (z : ↥(Uniform.sites n)) :
    share (evals n t) (vec n t) (z.val - lo n t) (level n) = ∑ i, low (vec n t) i z ^ 2 := by
  unfold share
  rw [Fin.sum_univ_add]
  simp only [threshold hn, Fin.val_castAdd, Fin.val_natAdd,Fin.isLt,
    Nat.not_lt_of_ge (Nat.le_add_right _ _),ite_true,ite_false,sum_const_zero,add_zero]
  rfl

theorem probability (hn : 0 < n) {p : Tag} (hp : valid n p) :
    chance n p = 1 - share (evals n p.1) (vec n p.1) (p.2 - lo n p.1) (level n) := by
  obtain ⟨ht,hz⟩ := Slice.on_line hp
  obtain ⟨ho,_,C,hC⟩ := data hn ht.le
  obtain ⟨fin,ne⟩ := Uniform.sample n hn
  have hr : 0 ≤ p.2 ∧ p.2 < (↑n : ℤ)+n := by
    have := (support ht.le p.2).mp hz
    omega
  let z : ↥(Uniform.sites n) := ⟨p.2,mem_Ico.mpr hr⟩
  have h (T : Hex n) :
      upright n p T = 1 - (hits p.1 {p.2} T : ℝ) := by
    rw [Tags.complement hn hp,Marked.single]
    split <;> simp
  rw [chance,funext h,avg_const_sub]
  exact congrArg (1 - ·) ((Marked.one_site hn ht.le ho hC z).trans (low_sum hn z).symm)

theorem bounded (hn : 0 < n) (k : Fin (n+extra n t)) : |evals n t k| ≤ 8 := by
  have hk : (k.val:ℝ) + 1 ≤ 2*(n:ℝ) := by
    have := extra_le n t
    exact_mod_cast (show k.val + 1 ≤ 2*n by omega)
  have h₀ : 0 ≤ (k.val:ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  unfold evals eig
  rw [abs_of_nonneg (div_nonneg (mul_nonneg h₀ (by linarith)) (by positivity)),
    div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h₀ (show 0 ≤ (k.val:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hk hn'.le]

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Projection
