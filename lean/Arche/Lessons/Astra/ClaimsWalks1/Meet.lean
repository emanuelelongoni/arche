import Arche.Lessons.FiniteChance.Polya

noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Meet

open Arche.Lessons.FiniteChance.Polya Finset Filter Topology
open scoped Classical

section
variable {A D : Type} [Zero A] [Fintype D] [Nonempty D] (move : A → D → A)

/-- Probability of the k-th future visit to zero occurring at exactly time n.
The zeroth visit is a sentinel at time zero. The recursion averages all branches
of the finite tree, decrementing the remaining count on each arrival. -/
def kth : ℕ → ℕ → A → ℝ
  | 0,0,_ => 1
  | 0,_+1,_ => 0
  | _+1,0,_ => 0
  | k+1,n+1,x => avg fun i =>
      if move x i = 0 then kth k n 0 else kth (k+1) n (move x i)
termination_by _ n _ => n

omit [Nonempty D] in
lemma split_first (k n : ℕ) (x : A) :
    kth move (k+1) (n+1) x =
      ∑ j ∈ range (n+1), hit move j x * kth move k (n-j) 0 := by
  induction n generalizing x with
  | zero =>
    rw [kth,sum_range_one,hit,avg,avg,div_mul_eq_mul_div,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : move x i = 0 <;> simp [h,kth,u]
  | succ n ih =>
    rw [kth,sum_range_succ',hit]
    simp only [hit,avg,Nat.add_sub_add_right,div_mul_eq_mul_div,← sum_div,← add_div,sum_mul]
    rw [sum_comm (s := range _),← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : move x i = 0
    · simp [h,u]
    · simpa [h,u] using ih (move x i)

lemma returns (k : ℕ) : HasSum (fun n => kth move k n 0) (F move ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) using 1
    funext n
    cases n <;> simp [kth]
  | succ k ih =>
    have t := hasSum_sum_range_mul_of_summable_norm (finiteHit move).norm ih.summable.norm
    rw [ih.tsum_eq] at t
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,kth,sub_zero,pow_succ',split_first]
    exact t

/-- The events "at least k returns" decrease to "infinitely many returns". -/
def infinitelyOften (p : ℝ) :=
  Tendsto (fun k => ∑' n, kth move k n 0) atTop (𝓝 p)

lemma recurrent (h : F move = 1) : infinitelyOften move 1 := by
  unfold infinitelyOften
  simp_rw [fun k => (returns move k).tsum_eq,h,one_pow]
  exact tendsto_const_nhds

lemma transient (h : F move < 1) : infinitelyOften move 0 := by
  unfold infinitelyOften
  simp_rw [fun k => (returns move k).tsum_eq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (tsum_nonneg fun n => positive move n 0) h

lemma bound : F move ≤ 1 :=
  le_of_tendsto (finiteHit move).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun j => total move j 0)

end

section
variable {A D : Type} [Zero A] [Fintype D] (move : A → D → A) (rev : D ≃ D)

/-- An ordered pair of independent uniform directions updates the difference. -/
def joint (x : A) (i : D × D) : A := move (move x i.1) (rev i.2)

lemma twice (n : ℕ) (x : A) : u (joint move rev) n x = u move (2*n) x := by
  induction n generalizing x with
  | zero => simp [u]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,u,u]
    simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,ih,joint]
    simp_rw [fun i => (Equiv.sum_comp rev (fun j => u move (2*n) (move (move x i) j)))]
    simp only [u,avg,← sum_div,div_div]

end

def opposite {B : Type} : B × Bool ≃ B × Bool where
  toFun i := (i.1,!i.2)
  invFun i := (i.1,!i.2)
  left_inv _ := by simp
  right_inv _ := by simp

abbrev town := joint plane opposite
abbrev lattice := joint space opposite

lemma town_step (x y : ℤ × ℤ) (i j : Bool × Bool) :
    town (x-y) (i,j) = plane x i - plane y j := by
  rcases i with ⟨(_|_),(_|_)⟩ <;> rcases j with ⟨(_|_),(_|_)⟩ <;>
    simp [town,joint,plane,opposite,line,Prod.ext_iff] <;> omega

lemma lattice_step (x y : Site) (i j : Dir) :
    lattice (x-y) (i,j) = space x i - space y j := by
  funext k
  rcases j with ⟨j,(_|_)⟩ <;> simp [lattice,joint,space,step,opposite] <;> split_ifs <;> ring

lemma meet_town (n : ℕ) : U town n = a n ^ 2 := by
  rw [U,twice,rotated]
  simp [← evenLine,U,sq]

lemma town_sure : F town = 1 := by
  apply (criterion town).mpr
  intro h
  apply Real.not_summable_one_div_natCast
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (h.mul_left 4)
  intro n
  by_cases hn : n = 0
  · simp [hn,meet_town]
    positivity
  rw [meet_town,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  nlinarith [lower n (by omega)]

lemma lattice_not_sure : F lattice < 1 := by
  apply lt_of_le_of_ne (bound _)
  intro h
  apply (criterion lattice).mp h
  have t := visitsFinite.comp_injective (show Function.Injective (fun n : ℕ => 2*n)
    from fun i j h => by dsimp at h; omega)
  change Summable (fun n => u (joint space opposite) n 0)
  simp_rw [twice]
  exact t

theorem certificate :
    (∀ x y i j, town (x-y) (i,j) = plane x i - plane y j) ∧
    (∀ x y i j, lattice (x-y) (i,j) = space x i - space y j) ∧
    (∀ n, U town n = a n ^ 2 ∧ U lattice n = U space (2*n)) ∧
    F town = 1 ∧ F lattice < 1 ∧ infinitelyOften town 1 ∧ infinitelyOften lattice 0 :=
  ⟨town_step,lattice_step,fun n => ⟨meet_town n,twice space opposite n 0⟩,
    town_sure,lattice_not_sure,recurrent _ town_sure,transient _ lattice_not_sure⟩

end Arche.Lessons.Astra.ClaimsWalks1.Meet
