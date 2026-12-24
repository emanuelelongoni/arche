import Mathlib
import Arche.Lessons.Designs.Parameters
import Arche.Lessons.Designs.Design

namespace Arche.Lessons.Designs.FisherVariance
open Finset Arche.Lessons.Designs.Design
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] {t k l : ℕ}
open Arche.Lessons.Designs.Parameters

variable (D : Family X J 2 k l) (i : J)
def meet (j : J) := (D.block i ∩ D.block j).card

lemma moment (a c : ℕ) (h : ∀ T : Finset X, T.card = a → through D.block T = c) :
    ∑ j, (meet D i j).choose a = k.choose a * c := by
  let S := powersetCard a (D.block i)
  have col (j : J) : (meet D i j).choose a = #{T ∈ S | T ⊆ D.block j} := by
    unfold meet
    rw [← card_powersetCard]
    congr 1
    ext T
    simp [S, subset_inter_iff, and_assoc, and_comm]
  simp_rw [col, ← sum_boole_nat]
  rw [sum_comm]
  simp_rw [sum_boole_nat]
  change ∑ T ∈ S, through D.block T = _
  rw [sum_congr rfl (fun T ht => h T (mem_powersetCard.mp ht).2)]
  simp [D.size]

variable [DecidableEq J]
noncomputable def x (j : J) : ℝ := meet D i j

lemma first :
    ∑ j ∈ univ.erase i, x D i j = k * ((rep X k l : ℝ)-1) := by
  have a := moment D i 1 (rep X k l) (by
    intro T ht
    obtain ⟨z,rfl⟩ := card_eq_one.mp ht
    exact point D z)
  simp only [Nat.choose_one_right] at a
  have b : ∑ j, x D i j = (k : ℝ) * rep X k l := by unfold x; exact_mod_cast a
  rw [← add_sum_erase _ _ (mem_univ i)] at b
  have e : x D i i = k := by simp [x,meet,D.size]
  rw [e] at b
  linarith

lemma second :
    ∑ j ∈ univ.erase i, x D i j ^ 2 =
      k * ((k : ℝ)-1) * ((l : ℝ)-1) + k * ((rep X k l : ℝ)-1) := by
  have a := moment D i 2 l D.cover
  have e (n : ℕ) : (n.choose 2 : ℝ) * 2 = (n : ℝ)^2 - n := by
    cases n with
    | zero => norm_num
    | succ m =>
      have g := twice (m+1)
      simp only [Nat.add_sub_cancel] at g
      have u : ((m+1).choose 2 : ℝ) * 2 = ((m : ℝ)+1)*m := by exact_mod_cast g
      rw [u]; push_cast; ring
  have b : ∑ j, (x D i j ^ 2 - x D i j) = ((k : ℝ)^2-k)*l := by
    unfold x
    simp_rw [← e, ← sum_mul]
    rw [← Nat.cast_sum,a,Nat.cast_mul]
    ring
  rw [← add_sum_erase _ _ (mem_univ i),sum_sub_distrib,first] at b
  have g : x D i i = k := by simp [x,meet,D.size]
  rw [g] at b
  linarith

lemma identity (b v K r L : ℝ) (h : b*K = v*r) (g : r*(K-1) = L*(v-1)) :
    ((b-1)*(K*(K-1)*(L-1)+K*(r-1))-(K*(r-1))^2)*(v-1) =
      r*(r-K)*(v-K)^2 := by
  linear_combination ((K-1)*(L-1)+(r-1))*(v-1)*h - (v*r-K)*(K-1)*g

noncomputable def gap :=
  ((Fintype.card J : ℝ)-1)*(∑ j ∈ univ.erase i, x D i j ^ 2) -
    (∑ j ∈ univ.erase i, x D i j)^2

lemma variance : 0 ≤ gap D i ∧ gap D i * ((Fintype.card X : ℝ)-1) =
    (rep X k l : ℝ)*(rep X k l - (k : ℝ))*((Fintype.card X : ℝ)-k)^2 := by
  have hk := D.middle
  have hv := D.upper
  have hj : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨i⟩
  constructor
  · have cs := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1 : ℝ)) (x D i)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    rw [card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub hj,Nat.cast_one] at cs
    exact sub_nonneg.mpr cs
  · rw [gap,first,second]
    apply identity
    · exact_mod_cast (relations D).1
    · have e := congrArg (Nat.cast : ℕ → ℝ) (relations D).2
      push_cast [Nat.cast_sub (show 1 ≤ k by omega),
        Nat.cast_sub (show 1 ≤ Fintype.card X by omega)] at e
      exact e

/-- comb.designs.fisher.proof-by-variance, with the exact gap in variance. -/
theorem fisher (D : Family X J 2 k l) : Fintype.card X ≤ Fintype.card J := by
  classical
  have hk := D.middle
  have hv := D.upper
  have hl := D.positive
  obtain ⟨a,b⟩ := relations D
  have hr : 0 < rep X k l := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at b
    exact (Nat.mul_pos hl (show 0 < Fintype.card X-1 by omega)).ne b
  have hj : 0 < Fintype.card J := Nat.pos_of_mul_pos_right
    (a.symm ▸ Nat.mul_pos (show 0 < Fintype.card X by omega) hr)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hj
  obtain ⟨hn,he⟩ := variance D j
  have u : (k : ℝ) < Fintype.card X := by exact_mod_cast hv
  have w : (1 : ℝ) < Fintype.card X := by exact_mod_cast (show 1 < Fintype.card X by omega)
  have m := mul_nonneg hn (sub_nonneg.mpr w.le)
  rw [he] at m
  have p := nonneg_of_mul_nonneg_left m (sq_pos_of_pos (sub_pos.mpr u))
  have q : (0 : ℝ) < rep X k l := by exact_mod_cast hr
  have r : k ≤ rep X k l := by exact_mod_cast sub_nonneg.mp (nonneg_of_mul_nonneg_right p q)
  apply le_of_mul_le_mul_right _ (show 0 < k by omega)
  rw [a]
  exact Nat.mul_le_mul_left _ r

lemma equal (hb : Fintype.card J = Fintype.card X) (hr : rep X k l = k)
    (j : J) (hj : j ≠ i) : meet D i j = l := by
  have hk := D.middle
  have hv := D.upper
  have e := (relations D).2
  rw [hr] at e
  have c := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast [Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_sub (show 1 ≤ Fintype.card X by omega)] at c
  have w : (1 : ℝ) < Fintype.card X := by exact_mod_cast (show 1 < Fintype.card X by omega)
  have zero := (variance D i).2
  rw [hr,sub_self,mul_zero,zero_mul] at zero
  have vanish := (mul_eq_zero.mp zero).resolve_right (sub_pos.mpr w).ne'
  have mean := first D i
  rw [hr,c] at mean
  have a : ∑ u ∈ univ.erase i, (x D i u - l)^2 = 0 := by
    apply mul_left_cancel₀ (sub_pos.mpr w).ne'
    rw [mul_zero,← vanish,gap,hb,mean]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      mean, sum_const, nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
      hb,Nat.cast_sub (show 1 ≤ Fintype.card X by omega),Nat.cast_one]
    ring
  have b := (sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (x D i u - l))).mp a j
    (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have f := sub_eq_zero.mp (sq_eq_zero_iff.mp b)
  unfold x at f
  exact_mod_cast f

end Arche.Lessons.Designs.FisherVariance
