import Mathlib

namespace Arche.Lessons.Inequalities.Rearrangement
open Finset

private lemma exchange {n : ℕ} (a b : Fin (n+1) → ℝ) (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin (n+1))) :
    ∃ τ : Equiv.Perm (Fin (n+1)), τ (Fin.last n) = Fin.last n ∧
      ∑ i, a i*b (σ i) ≤ ∑ i, a i*b (τ i) := by
  let m := Fin.last n
  by_cases fixed : σ m = m
  · exact ⟨σ,fixed,le_rfl⟩
  let k := σ.symm m
  have sk : σ k = m := σ.apply_symm_apply _
  have ne : k ≠ m := fun e => fixed (e ▸ sk)
  let τ := (Equiv.swap m k).trans σ
  have tm : τ m = m := by simp [τ, sk]
  have tk : τ k = σ m := by simp [τ]
  refine ⟨τ,tm,sub_nonneg.mp ?_⟩
  have diff (i) : a i*b (τ i) - a i*b (σ i) =
      (if i = m then a m*b m-a m*b (σ m) else 0) +
      (if i = k then a k*b (σ m)-a k*b m else 0) := by
    by_cases im : i = m
    · subst i; simp [tm, ne.symm]
    by_cases ik : i = k
    · subst i; simp [tk, sk, ne]
    simp [τ, Equiv.swap_apply_of_ne_of_ne im ik, im, ik]
  rw [← sum_sub_distrib]
  simp_rw [diff]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have e := mul_nonneg (sub_nonneg.mpr (ha (Fin.le_last k)))
    (sub_nonneg.mpr (hb (Fin.le_last (σ m))))
  unfold m at *
  linarith

/-- ana.ineq.rearrangement.proof-by-exchanges -/
theorem rearrange {n : ℕ} (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin n)) : ∑ i, a i*b (σ i) ≤ ∑ i, a i*b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨τ,hτ,le⟩ := exchange a b ha hb σ
    apply le.trans
    have ne (i : Fin n) : τ i.castSucc ≠ Fin.last n :=
      fun h => (Fin.castSucc_lt_last i).ne (τ.injective (h.trans hτ.symm))
    let g := fun i : Fin n => (τ i.castSucc).castPred (ne i)
    have G (i) : (g i).castSucc = τ i.castSucc := Fin.castSucc_castPred _ _
    have inj : Function.Injective g := by
      intro i j h
      have e := congrArg Fin.castSucc h
      rw [G,G] at e
      exact Fin.castSucc_injective _ (τ.injective e)
    let ρ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
    have r := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun _ _ h => ha (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun _ _ h => hb (Fin.castSucc_le_castSucc_iff.mpr h)) ρ
    have R (i) : (ρ i).castSucc = τ i.castSucc := G i
    simp_rw [R] at r
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => a i*b i), hτ]
    exact add_le_add r le_rfl

variable {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
include hn ha hb

/-- ana.ineq.chebyshev-sum.proof-comparing-pairs -/
theorem pairs :
    (1/(n : ℝ)*∑ i, a i)*(1/(n : ℝ)*∑ i, b i) ≤ 1/(n : ℝ)*∑ i, a i*b i := by
  have sign (i j) : 0 ≤ (a i-a j)*(b i-b j) := by
    rcases le_total j i with h|h
    · exact mul_nonneg (sub_nonneg.mpr (ha h)) (sub_nonneg.mpr (hb h))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha h)) (sub_nonpos.mpr (hb h))
  have pos := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => sign i j
  have expand (i j) : (a i-a j)*(b i-b j) =
      a i*b i+a j*b j-a i*b j-a j*b i := by ring
  simp_rw [expand, sum_sub_distrib, sum_add_distrib] at pos
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ← sum_mul] at pos
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith

/-- ana.ineq.chebyshev-sum.proof-by-cyclic-shifts -/
theorem shifts :
    (1/(n : ℝ)*∑ i, a i)*(1/(n : ℝ)*∑ i, b i) ≤ 1/(n : ℝ)*∑ i, a i*b i := by
  let : NeZero n := ⟨by omega⟩
  let T := fun k : Fin n => ∑ i, a i*b (i+k)
  have product : (∑ i, a i)*(∑ j, b j) = ∑ k, T k := by
    unfold T
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    exact congrArg (a i * ·) (Equiv.sum_comp (Equiv.addLeft i) b).symm
  have each (k) : T k ≤ ∑ i, a i*b i := rearrange a b ha hb (Equiv.addRight k)
  have bound := sum_le_sum (s := univ) fun k _ => each k
  rw [← product, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith

end Arche.Lessons.Inequalities.Rearrangement
