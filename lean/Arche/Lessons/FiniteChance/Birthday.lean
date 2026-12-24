import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.Birthday
open Finset Arche.Lessons.FiniteChance.Space

open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty B]

lemma freq [Nonempty A] (T : A → Prop) [DecidablePred T] :
    P (uniform A) T = (Fintype.card {x // T x} : ℝ) / Fintype.card A := by
  unfold P
  rw [uniformE,Fintype.card_subtype,← sum_boole]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : T i <;> simp [h]

lemma prescribed [DecidableEq A] (s : Finset A) (b : A → B) :
    P (uniform (A → B)) (fun f => ∀ i ∈ s, f i = b i) =
      (1 / (Fintype.card B : ℝ)) ^ s.card := by
  let t := fun i => if i ∈ s then ({b i} : Finset B) else univ
  have eq : univ.filter (fun f : A → B => ∀ i ∈ s, f i = b i) = Fintype.piFinset t := by
    ext f
    simp [Fintype.mem_piFinset,t]
    apply forall_congr'
    intro i
    by_cases h : i ∈ s <;> simp [h]
  rw [freq,Fintype.card_subtype,eq,Fintype.card_piFinset,Fintype.card_fun]
  have c (i) : (t i).card = if i ∈ sᶜ then Fintype.card B else 1 := by
    by_cases h : i ∈ s <;> simp [h,t]
  simp_rw [c]
  rw [prod_ite_mem_eq _ (fun _ => Fintype.card B),prod_const,card_compl]
  push_cast
  rw [pow_sub₀ _ (by positivity) (card_le_univ s)]
  rw [div_pow,one_pow]
  field_simp

lemma unionBound {ι : Type} (p : Law A) (s : Finset ι) (T : ι → A → Prop) :
    P p (fun w => ∃ j ∈ s, T j w) ≤ ∑ j ∈ s, P p (T j) := by
  unfold P
  rw [← sums]
  apply mono
  intro w
  split
  · next h =>
      obtain ⟨j,hj,h⟩ := h
      exact le_trans (by simp [h]) (single_le_sum
        (f := fun i => if T i w then (1:ℝ) else 0)
        (fun i _ => by split <;> norm_num) hj)
  · exact sum_nonneg fun _ _ => by split <;> norm_num

variable {k n : ℕ} [NeZero n]
abbrev ListOf (k n : ℕ) := Fin k → Fin n
def distinct (k n : ℕ) [NeZero n] :=
  P (uniform (ListOf k n)) Function.Injective

lemma formula (k n : ℕ) [NeZero n] :
    distinct k n = ∏ i ∈ range k, (1 - (i:ℝ)/n) := by
  let e : {f : ListOf k n // Function.Injective f} ≃ (Fin k ↪ Fin n) :=
    ⟨fun f => ⟨f.val,f.property⟩,fun f => ⟨f,f.injective⟩,fun _ => rfl,fun _ => rfl⟩
  unfold distinct
  rw [freq]
  trans (n.descFactorial k : ℝ) / Fintype.card (ListOf k n)
  · congr 2
    apply Eq.trans (Fintype.card_congr e)
    simp [Fintype.card_embedding_eq]
  simp only [ListOf,Fintype.card_fun,Fintype.card_fin,Nat.descFactorial_eq_prod_range]
  by_cases h : k ≤ n
  · push_cast
    rw [← show (∏ _i ∈ range k, (n:ℝ)) = n^k by simp,← prod_div_distrib]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans h)]
    rw [sub_div,div_self (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  · rw [prod_eq_zero (mem_range.mpr (not_le.mp h)) (by simp),
        prod_eq_zero (mem_range.mpr (not_le.mp h)) (by simp [NeZero.ne n])]
    simp

set_option maxHeartbeats 600000 in
lemma agree (i j : Fin k) (h : i ≠ j) :
    P (uniform (ListOf k n)) (fun f => f i = f j) ≤ 1 / (n:ℝ) := by
  let T := fun (x : Fin n) (f : ListOf k n) => ∀ a ∈ ({i,j} : Finset _), f a = x
  have b := unionBound (uniform (ListOf k n)) univ T
  refine (eventMono _ ?_).trans (b.trans_eq ?_)
  · intro f hf
    exact ⟨f j,mem_univ _,by change ∀ a ∈ ({i,j} : Finset _), f a = f j; simp [hf]⟩
  · have u (x) : P (uniform (ListOf k n)) (T x) = (1/(n:ℝ))^2 := by
      have q := prescribed ({i,j} : Finset (Fin k)) (fun _ => (x : Fin n))
      rw [Fintype.card_fin,card_pair h] at q
      exact q
    simp_rw [u]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp

lemma triangle (k : ℕ) : (∑ i ∈ range k, (i:ℝ)) = k * ((k:ℝ)-1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

lemma lower (k n : ℕ) [NeZero n] :
    1 - k*((k:ℝ)-1)/((2:ℝ)*n) ≤ distinct k n := by
  let p := uniform (ListOf k n)
  let T := fun (j : Fin k) (f : ListOf k n) => ∃ i ∈ Iio j, f i = f j
  have pairBound (j : Fin k) : P p (T j) ≤ (j.val:ℝ) * (1/n) := by
    refine (unionBound p (Iio j) (fun i f => f i = f j)).trans ?_
    have h := sum_le_sum (s := Iio j) (fun i hi => agree (n := n) i j (mem_Iio.mp hi).ne)
    simpa [p,Fin.card_Iio] using h
  have bad : P p (fun f => ¬ Function.Injective f) ≤ k*((k:ℝ)-1)/((2:ℝ)*n) := by
    refine (eventMono _ ?_).trans ((unionBound p univ T).trans
      ((sum_le_sum (fun j _ => pairBound j)).trans_eq ?_))
    · intro f hf
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i,j,e,d⟩ := hf
      rcases lt_or_gt_of_ne d with a|a
      · exact ⟨j,mem_univ _,i,mem_Iio.mpr a,e⟩
      · exact ⟨i,mem_univ _,j,mem_Iio.mpr a,e.symm⟩
    · rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)),triangle]
      ring
  have total : distinct k n + P p (fun f => ¬ Function.Injective f) = 1 := by
    unfold distinct P E
    rw [← sum_add_distrib]
    apply Eq.trans _ p.total
    apply sum_congr rfl
    intro f _
    by_cases h : Function.Injective f <;> simp [h,p]
  linarith

lemma upper (k n : ℕ) [NeZero n] :
    distinct k n ≤ Real.exp (-(k*((k:ℝ)-1)/((2:ℝ)*n))) := by
  rw [formula]
  by_cases h : n < k
  · rw [prod_eq_zero (mem_range.mpr h) (by simp [NeZero.ne n])]
    exact (Real.exp_pos _).le
  calc
    _ ≤ ∏ i ∈ range k, Real.exp (-(i:ℝ)/n) := by
      apply prod_le_prod₀
      · intro i hi
        have a : (i:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le.trans (not_lt.mp h)
        exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)).mpr a)
      · intro i _
        rw [sub_eq_add_neg,add_comm,← neg_div]
        exact Real.add_one_le_exp _
    _ = _ := by
      rw [← Real.exp_sum,← sum_div,sum_neg_distrib,triangle]
      congr 1
      ring

lemma strict (k n : ℕ) [NeZero n] (h : Real.log 2 < k*((k:ℝ)-1)/((2:ℝ)*n)) :
    distinct k n < 1/2 := by
  apply lt_of_le_of_lt (upper k n)
  rw [show (1:ℝ)/2 = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div],Real.exp_lt_exp]
  exact neg_lt_neg h

attribute [local irreducible] distinct
/-- prob.finite.birthday.proof, retaining the harmless factor at index zero. -/
theorem birthday (k n : ℕ) [NeZero n] :
    distinct k n = ∏ i ∈ range k, (1 - (i:ℝ)/n) ∧
    1 - k*((k:ℝ)-1)/((2:ℝ)*n) ≤ distinct k n ∧
    distinct k n ≤ Real.exp (-(k*((k:ℝ)-1)/((2:ℝ)*n))) ∧ distinct 23 365 < 1/2 := by
  have h : Real.log 2 < (↑(23:ℕ):ℝ)*((↑(23:ℕ):ℝ)-1)/(2*(↑(365:ℕ):ℝ)) := by
    norm_num
    linarith [Real.log_two_lt_d9]
  have z := @strict 23 365 (by infer_instance) h
  exact ⟨formula k n,lower k n,upper k n,z⟩

end Arche.Lessons.FiniteChance.Birthday
