import Mathlib
import Arche.Lessons.Orthogonal.Christoffel
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.Kernel

open Recurrence Christoffel
lemma parity (s : Multiset ℝ) : ∃ q t : Multiset ℝ, q.Nodup ∧ s = q + t + t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | cons a s ih =>
    obtain ⟨q,t,h,rfl⟩ := ih
    by_cases ha : a ∈ q
    · refine ⟨q.erase a,a ::ₘ t,h.erase _,?_⟩
      have E := Multiset.cons_erase ha
      conv_lhs => rw [← E]
      simp only [Multiset.cons_add, Multiset.add_cons]
    exact ⟨a ::ₘ q,t,Multiset.nodup_cons.mpr ⟨ha,h⟩,by simp⟩
def P (s : Multiset ℝ) := (s.map fun a => X-C a).prod
lemma pmon (s : Multiset ℝ) : (P s).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [P]
  | cons a s ih =>
    rw [show P (a ::ₘ s) = (X-C a)*P s by simp [P]]
    exact (monic_X_sub_C _).mul ih
variable (d : Data)

lemma full (n : ℕ) : (d.p n).roots.toFinset.card = n := by
  obtain ⟨r,e,h,hr⟩ := exists_prod_multiset_X_sub_C_mul (d.p n)
  change P (d.p n).roots * r = d.p n at e
  have mr : r.Monic := by
    have H := congrArg leadingCoeff e
    rw [leadingCoeff_mul, pmon, one_mul, d.monic] at H
    exact H
  have posr (x : ℝ) : 0 < eval x r := by
    obtain ⟨A,_,a,_,ha,_⟩ := extremes mr x 0
    by_contra! l
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc a.le (f := fun z => eval z r)
      (by fun_prop) ⟨l,ha.le⟩
    have Z := (mem_roots mr.ne_zero).mpr (show IsRoot r z from hz)
    simp [hr] at Z
  obtain ⟨q,t,hq,eq⟩ := parity (d.p n).roots
  rw [eq] at e h
  simp only [Multiset.card_add, d.p.natDegree_eq] at h
  have nn (x : ℝ) : 0 ≤ eval x (d.p n) * eval x (P q) := by
    rw [← e]
    simp only [P, Multiset.map_add, Multiset.prod_add, eval_mul]
    convert mul_nonneg (sq_nonneg (eval x (P q)*eval x (P t))) (posr x).le using 1
    unfold P; ring
  have nz := mul_ne_zero (d.p.ne_zero n) (pmon q).ne_zero
  have integral : 0 < d.B (d.p n) (P q) := by
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ nn) (d.prod _ _)).2
    apply lt_of_lt_of_le (d.infinite (d.p n * P q).roots.toFinset)
    apply measure_mono
    intro x
    simp [Function.mem_support, mem_roots nz, IsRoot]
  have l : n ≤ q.card := by
    by_contra! lt
    have L : (P q).degree < (n : WithBot ℕ) := by
      apply degree_le_natDegree.trans_lt
      rw [P, natDegree_multiset_prod_X_sub_C_eq_card]
      exact WithBot.coe_lt_coe.mpr lt
    exact integral.ne' (d.orth _ _ L)
  have et : t = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [eq, et, add_zero, add_zero, Multiset.toFinset_card_of_nodup hq]
  omega

lemma sorted (n : ℕ) : ∃ x, Lists (d.p n) n x := by
  let s := (d.p n).roots.toFinset
  have H : s.card = n := full d n
  let x := fun i : ℕ => if hi : i < n then s.orderEmbOfFin H ⟨n-1-i,by omega⟩ else 0
  refine ⟨x,(enumerate (d.monic n) (d.p.natDegree_eq n) ?_ ?_).1⟩
  · intro i j ij hj
    dsimp [x]
    rw [dite_eq_left hj, dite_eq_left (show i < n by omega)]
    exact (s.orderEmbOfFin H).strictMono (Fin.mk_lt_mk.mpr (by omega))
  intro i hi
  dsimp [x]
  rw [dite_eq_left hi]
  exact (mem_roots (d.p.ne_zero n)).mp (Multiset.mem_toFinset.mp (s.orderEmbOfFin_mem H _))

lemma derivativeSign (n : ℕ) (x : ℕ → ℝ) (hx : Lists (d.p n) n x)
    (i : ℕ) (hi : i < n) : 0 < (-1:ℝ)^i * eval (x i) (derivative (d.p n)) := by
  have e := (enumerate (d.monic n) (d.p.natDegree_eq n) hx.1
    (fun j hj => (hx.2 _).2 ⟨j,hj,rfl⟩)).2
  let A := ∏ j ∈ Finset.range i, (X-C (x j))
  let B := ∏ j ∈ Finset.range (n-(i+1)), (X-C (x (i+1+j)))
  have E : d.p n = A * (X-C (x i)) * B := by
    rw [e]
    conv_lhs => rw [← Nat.add_sub_of_le (show i+1 ≤ n from hi), Finset.prod_range_add,
      Finset.prod_range_succ]
  rw [E, derivative_mul, derivative_mul, derivative_sub, derivative_X, derivative_C]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    sub_zero, mul_zero, zero_mul, zero_add, add_zero, mul_one]
  rw [← mul_assoc]
  apply mul_pos
  · unfold A
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact signProd x _ i i le_rfl (fun j hj => hx.1 j i hj hi) (by intros; omega)
  unfold B
  rw [eval_prod]
  apply Finset.prod_pos
  intro j hj
  rw [eval_sub, eval_X, eval_C]
  exact sub_pos.mpr (hx.1 _ _ (by omega) (by have := Finset.mem_range.mp hj; omega))

/-- ana.orthogonal.recurrence.proof-by-kernel, by the signs of derivatives at neighbouring zeros. -/
theorem interlace (n : ℕ) : Interlaces (d.p n) (d.p (n+1)) n := by
  obtain ⟨y,hy⟩ := sorted d (n+1)
  have sign (i : ℕ) (hi : i ≤ n) : 0 < (-1:ℝ)^i * eval (y i) (d.p n) := by
    have H := Christoffel.pos d n (y i)
    rw [diagonal, (hy.2 _).2 ⟨i,Nat.lt_succ_of_le hi,rfl⟩, mul_zero, sub_zero] at H
    have L := pos_of_mul_pos_right H (div_pos one_pos (d.pos n)).le
    have D := derivativeSign d _ y hy i (Nat.lt_succ_of_le hi)
    apply pos_of_mul_pos_left _ (sq_nonneg (eval (y i) (derivative (d.p (n+1)))))
    convert mul_pos D L using 1
    ring
  obtain ⟨x,hx,h⟩ := gaps (d.monic n) (d.p.natDegree_eq n) y hy.1 sign
  exact ⟨x,y,hx,hy,h⟩
