import Mathlib
import Arche.Lessons.CountingAlgebra.Nullstellensatz

namespace Arche.Lessons.CountingAlgebra.CubePlanes
open Finset MvPolynomial
variable {n : ℕ}

def corner (x : Fin n → ℝ) := ∀ i, x i = 0 ∨ x i = 1

private lemma hit {x : Fin n → ℝ} (hx : corner x) (h : x ≠ 0) : ∃ i, x i = 1 := by
  by_contra! he
  exact h (funext fun i => (hx i).resolve_right (he i))

private lemma bound {m : ℕ} (a : Fin m → Fin n → ℝ)
    (cover : ∀ x, corner x → x ≠ 0 → ∃ k, ∑ i, a k i * x i = 1) :
    n ≤ m := by
  classical
  by_contra! hm
  let P : MvPolynomial (Fin n) ℝ := ∏ k, (1 - ∑ i, C (a k i) * X i)
  let Q : MvPolynomial (Fin n) ℝ := ∏ i, (1 - X i)
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  let s : Fin n → Finset ℝ := fun _ => {0,1}
  have hs : ∀ i, #(s i) = t i + 1 := by simp [s,t]
  have ht : ∑ i, t i = n := by simp [t]
  have hc (x) : x ∈ Fintype.piFinset s ↔ corner x := by simp [s, corner]
  have qz (x) (hx : corner x) (hn : x ≠ 0) : eval x Q = 0 := by
    obtain ⟨i, hi⟩ := hit hx hn
    simp only [Q, map_prod, map_sub, map_one, eval_X]
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  have zero (x) (hx : corner x) : eval x (P-Q) = 0 := by
    by_cases hn : x = 0
    · simp [hn,P,Q]
    obtain ⟨k,hk⟩ := cover x hx hn
    rw [map_sub, qz x hx hn, sub_zero]
    simp only [P,map_prod,map_sub,map_one,map_sum,map_mul,eval_C,eval_X]
    exact prod_eq_zero (mem_univ k) (by simp [hk])
  have dp : P.totalDegree ≤ m := by
    apply (totalDegree_finsetProd ..).trans
    apply le_trans (b := ∑ _ : Fin m, 1) _ (by simp)
    refine sum_le_sum fun k _ => (totalDegree_sub ..).trans (max_le (by simp) ?_)
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by simp)
  have dq : Q.totalDegree ≤ n := by
    apply (totalDegree_finsetProd ..).trans
    apply le_trans (b := ∑ _ : Fin n, 1) _ (by simp)
    exact sum_le_sum fun i _ => (totalDegree_sub ..).trans (by simp)
  have cp : P.coeff t = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    rw [show t.support = univ by ext; simp [t], ht]
    exact dp.trans_lt hm
  have cq : Q.coeff t = (-1)^n := by
    rw [(Nullstellensatz.grid Q t s hs (by rwa [ht])).1,
      sum_eq_single 0]
    · simp [Q,s, ← inv_pow]
    · intro x hx hn
      rw [qz x ((hc x).mp hx) hn, zero_div]
    · simp [s]
  have df := (totalDegree_sub P Q).trans (max_le (dp.trans hm.le) dq)
  obtain ⟨x,hx,h⟩ := (Nullstellensatz.grid (P-Q) t s hs (by rwa [ht])).2
    (by rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, cp, cq]; simp)
  exact h (zero x ((hc x).mp hx))

/-- comb.algebraic.cube-planes.proof. Normalize equations, subtract the origin indicator,
and exhibit the sharp cover by coordinate sums. -/
theorem planes (hn : 1 ≤ n) {m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (avoid : ∀ k, b k ≠ 0)
    (cover : ∀ x, corner x → x ≠ 0 → ∃ k, ∑ i, a k i * x i = b k) :
    n ≤ m ∧ (∀ x : Fin n → ℝ, corner x → x ≠ 0 → ∃ k : Fin n, ∑ i, x i = (k.val:ℝ)+1) ∧
    (∀ k : Fin n, (∑ _ : Fin n, (0:ℝ)) ≠ (k.val:ℝ)+1) ∧
    (∃ _i : Fin n, (1:ℝ) ≠ 0) := by
  refine ⟨bound (fun k i => a k i / b k) ?_, ?_, by simp; intros; positivity, ⟨⟨0,hn⟩,one_ne_zero⟩⟩
  · intro x hx hn'
    obtain ⟨k,hk⟩ := cover x hx hn'
    exact ⟨k, by simp_rw [div_mul_eq_mul_div, ← sum_div, hk, div_self (avoid k)]⟩
  · intro x hx hn'
    let U := univ.filter fun i => x i = 1
    obtain ⟨i,hi⟩ := hit hx hn'
    have hpos : 0 < #U := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hle : #U ≤ n := by simpa using card_le_univ U
    refine ⟨⟨#U-1, by omega⟩, ?_⟩
    calc
      _ = ∑ i, if x i = 1 then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro j _
        rcases hx j with h|h <;> simp [h]
      _ = (#U:ℝ) := by rw [← sum_filter]; simp [U]
      _ = _ := by norm_cast; exact (Nat.sub_add_cancel hpos).symm

end Arche.Lessons.CountingAlgebra.CubePlanes
