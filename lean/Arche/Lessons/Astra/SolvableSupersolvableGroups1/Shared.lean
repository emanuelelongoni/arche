import Mathlib
import Arche.Lessons.Solvable.MaximalSubgroupsOfSolvable

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Shared

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors Arche.Lessons.Solvable.SupersolvableClosure
open Arche.Lessons.Solvable.MaximalSubgroupsOfSolvable Arche.Lessons.Solvable.MinimalNormalElementaryAbelian

variable {G : Type*} [Group G]

/-- A normal series segment, recording the actual prime indices from top to bottom. -/
inductive Chain : Subgroup G → Subgroup G → List ℕ → Prop where
  | nil {A : Subgroup G} (ha : A.Normal) : Chain A A []
  | cons {A B C : Subgroup G} {p : ℕ} {l : List ℕ} (ha : A.Normal)
      (le : B ≤ A) (idx : B.relIndex A = p) (hp : p.Prime) (tail : Chain B C l) :
      Chain A C (p :: l)

theorem below {S : Series G} (hn : S.IsNormal)
    (hf : S.FactorsHave fun Q _ => (Nat.card Q).Prime) (i : ℕ) :
    ∃ l : List ℕ, Chain (tm S i) ⊥ l := by
  induction e : S.length - i generalizing i with
  | zero =>
    rw [tm_of_le S (by omega)]
    exact ⟨[], .nil inferInstance⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih (i+1) (by omega)
    have := isNormal_iff.mp hn (i+1)
    exact ⟨_,.cons (isNormal_iff.mp hn i) (tm_antitone S i.le_succ) rfl
      (primeFactor_iff.mp (factorsHave_iff.mp hf i (by omega))) hl⟩

variable {A B C : Subgroup G} {l m : List ℕ}

theorem Chain.le (h : Chain A B l) : B ≤ A := by
  induction h with
  | nil => exact le_rfl
  | cons _ le _ _ _ ih => exact ih.trans le

theorem Chain.prod [Finite G] (h : Chain A B l) : l.prod = B.relIndex A := by
  induction h with
  | nil => simp
  | cons _ le idx _ tail ih =>
    rw [List.prod_cons, ih, ← idx, mul_comm, relIndex_mul_relIndex _ _ _ tail.le le]

theorem Chain.primes (h : Chain A B l) : ∀ p ∈ l, Nat.Prime p := by
  induction h with
  | nil => simp
  | cons _ _ _ hp _ ih => simpa using And.intro hp ih

theorem Chain.append (h : Chain A B l) (k : Chain B C m) : Chain A C (l ++ m) := by
  induction h with
  | nil => exact k
  | cons n le idx hp _ ih => exact .cons n le idx hp (ih k)

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Shared
