import Arche.Lessons.Astra.PermutationsClassSplitting1.Parts
import Arche.Lessons.Astra.PermutationsClassSplitting1.Witness


namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Split

open Equiv Equiv.Perm Equiv.Perm.OnCycleFactors
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.Permutations.ClassSplitting
variable {n : ℕ}

open Parts

lemma flags (x : Perm (Fin n)) :
    good x.partition.parts ↔ DistinctOdd n x.cycleType := by
  rw [full]
  exact criterion fun _ h => two_le_of_mem_cycleType h

lemma size (x : Perm (Fin n)) (h : DistinctOdd n x.cycleType) :
    (snClass x).ncard / 2 = n.factorial / (2 * x.partition.parts.prod) := by
  have prod : ∏ a ∈ x.cycleType.toFinset, (x.cycleType.count a).factorial = 1 :=
    Finset.prod_eq_one fun a _ => Nat.factorial_eq_one.mpr
      (Multiset.nodup_iff_count_le_one.mp h.2.2 a)
  have f := Nat.factorial_eq_one.mpr (show n - x.cycleType.sum ≤ 1 by have := h.2.1; omega)
  rw [ncard_snClass,countS,prod,f,one_mul,mul_one,Nat.div_div_eq_div_mul,full,fill,
    Multiset.prod_add,Multiset.prod_replicate,one_pow,mul_one,mul_comm]

lemma one (x : A n) (odd : CommutesWithOdd x.val) :
    pieces (snClass x.val) = {anClass x} := by
  ext C
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [repair x odd] at hy
    exact (sameClass (x := x) (y := y) (inClass.mp hy)).symm
  · rintro (rfl : C = anClass x)
    exact ⟨x,selfSn _,rfl⟩

theorem certificate (hn : 2 ≤ n) (x : A n) :
    ((pieces (snClass x.val)).ncard = 2 ↔ good x.val.partition.parts) ∧
    (good x.val.partition.parts → TwoClasses x (snClass x.val) ∧
      ∀ C ∈ pieces (snClass x.val), C.ncard = n.factorial / (2 * x.val.partition.parts.prod)) ∧
    (¬ good x.val.partition.parts → CommutesWithOdd x.val ∧ snClass x.val = anClass x ∧
      pieces (snClass x.val) = {anClass x}) ∧ Witness.Exhibits x.val := by
  have test := commutesWithOdd_iff x.val
  rw [← flags] at test
  obtain ⟨_,whole,split,_⟩ := splitting_criterion hn x _ rfl
  by_cases h : good x.val.partition.parts
  · have halves := split (fun odd => test.mp odd h)
    refine ⟨iff_of_true halves.2.1 h,fun _ => ⟨halves,?_⟩,fun e => (e h).elim,Witness.exhibits _⟩
    obtain ⟨t,ht⟩ := oddExists hn
    obtain ⟨_,p,_,_,_,_,c,d,_⟩ := halves.2.2 t ht
    rw [p]
    rintro C (rfl|rfl) <;> rw [← size x.val ((flags _).mp h)] <;> omega
  · have odd := test.mpr h
    refine ⟨iff_of_false ?_ h,fun e => (h e).elim,fun _ => ⟨odd,whole odd,one x odd⟩,Witness.exhibits _⟩
    rw [one x odd,Set.ncard_singleton]; decide

lemma three_in_five (x : A 5) (h : x.val.cycleType = {3}) :
    pieces (snClass x.val) = {anClass x} := by
  apply one
  rw [commutesWithOdd_iff,h]
  decide

lemma singleton (x : A 1) : good x.val.partition.parts ∧
    pieces (snClass x.val) = {anClass x} := by
  have e : x.val = 1 := Subsingleton.elim _ _
  refine ⟨by rw [flags,e,cycleType_one]; decide,?_⟩
  ext C
  constructor
  · rintro ⟨y,_,rfl⟩
    rw [Subsingleton.elim y x]
    rfl
  · rintro (rfl : C = anClass x)
    exact ⟨x,selfSn _,rfl⟩

end Arche.Lessons.Astra.PermutationsClassSplitting1.Split
