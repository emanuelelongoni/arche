import Arche.Lessons.Cooperation.Core

open Finset
namespace Arche.Lessons.Cooperation.ConvexGames
open Voting.Shapley Arche.Lessons.Cooperation.Core

variable {N : Type} [Fintype N] [DecidableEq N]

/-- A convex game. -/
def IsConvex (g : Game N) : Prop :=
  ∀ S T : Finset N, g.v S + g.v T ≤ g.v (S ∪ T) + g.v (S ∩ T)

/-- The players before `i` in the order `r`. -/
def before (r : Rank N) (i : N) : Finset N := univ.filter fun j => r j < r i

/-- What the arrival of `i` adds in the order `r`. -/
def pay (g : Game N) (r : Rank N) (i : N) : ℝ := g.v (insert i (before r i)) - g.v (before r i)

lemma pay_eq (g : Game N) (r : Rank N) (i : N) : pay g r i = gain g i r := rfl

-- The members of `S` arrive alone in the same order; `S_j` consists of those of rank below `k`.
lemma arrive {g : Game N} (h : IsConvex g) (r : Rank N) (S : Finset N) (k : ℕ) :
    g.v (S.filter fun i => (r i).val < k) ≤ ∑ i ∈ S with (r i).val < k, pay g r i := by
  induction k with
  | zero => simp [g.empty]
  | succ k ih =>
    by_cases ex : ∃ i ∈ S, (r i).val = k
    · obtain ⟨i, hi, rfl⟩ := ex
      let S' := S.filter fun j => (r j).val < (r i).val
      have next : (S.filter fun j => (r j).val < (r i).val + 1) = insert i S' := by
        ext j
        simp only [S', mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, r.apply_eq_iff_eq]
        constructor
        · tauto
        · rintro (rfl | t)
          · exact ⟨hi, .inr rfl⟩
          · exact ⟨t.1, .inl t.2⟩
      have out : i ∉ S' := by simp [S']
      have union : insert i S' ∪ before r i = insert i (before r i) := by
        ext j; simp [S', before]; tauto
      have inter : insert i S' ∩ before r i = S' := by
        ext j
        simp only [S', before, mem_inter, mem_insert, mem_filter, mem_univ, true_and, Fin.lt_def]
        constructor
        · rintro ⟨rfl | t, u⟩
          · exact (lt_irrefl _ u).elim
          · exact t
        · exact fun t => ⟨.inr t, t.2⟩
      have c := h (insert i S') (before r i)
      rw [union, inter] at c
      rw [next, sum_insert out]
      have ih' : g.v S' ≤ ∑ j ∈ S', pay g r j := ih
      unfold pay at ih' ⊢
      linarith
    · have same : (S.filter fun j => (r j).val < k + 1) = S.filter fun j => (r j).val < k := by
        apply filter_congr
        intro j hj
        have : (r j).val ≠ k := fun e => ex ⟨j, hj, e⟩
        omega
      rw [same]
      exact ih

-- Step 1
lemma order_mem {g : Game N} (h : IsConvex g) (r : Rank N) : pay g r ∈ core g := by
  refine ⟨telescope g r, fun S => ?_⟩
  have all : (S.filter fun i => (r i).val < Fintype.card N) = S :=
    filter_true_of_mem fun i _ => (r i).isLt
  simpa only [all] using arrive h r S (Fintype.card N)

-- Step 2: the conditions of the core are linear, so they pass to the mean.
lemma mean_mem {g : Game N} (h : ∀ r : Rank N, pay g r ∈ core g) : mean g ∈ core g := by
  have ne : Nonempty (Rank N) := ⟨Fintype.equivFin N⟩
  have pos : (0 : ℝ) < Fintype.card (Rank N) := by exact_mod_cast Fintype.card_pos
  have swap (S : Finset N) :
      ∑ i ∈ S, mean g i = (∑ r : Rank N, ∑ i ∈ S, pay g r i) / Fintype.card (Rank N) := by
    unfold mean
    rw [← sum_div, sum_comm]
    rfl
  constructor
  · rw [swap, sum_congr rfl fun r _ => (h r).1, div_eq_iff pos.ne']
    simp [mul_comm]
  · intro S
    rw [swap, le_div_iff₀ pos]
    calc
      _ = ∑ _r : Rank N, g.v S := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun r _ => (h r).2 S

/-- comb.cooperation.convex.proof: in a convex game the payments in each order of arrival are in
the core, and so is the Shapley value: the mean `mean g` over all orders, which is also the only
value with the four properties of Shapley. -/
theorem convex_games [Nonempty N] (g : Game N) (h : IsConvex g) :
    (∀ r : Rank N, pay g r ∈ core g) ∧ mean g ∈ core g ∧
      ∀ f : Value N, Fair f → f g ∈ core g := by
  have m := mean_mem (order_mem h)
  refine ⟨order_mem h, m, fun f hf => ?_⟩
  rw [shapley.2 f hf]
  exact m

end Arche.Lessons.Cooperation.ConvexGames
