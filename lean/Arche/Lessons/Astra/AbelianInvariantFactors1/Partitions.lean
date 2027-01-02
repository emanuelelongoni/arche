import Arche.Lessons.CertFour.AbFinite.CountGroups
import Mathlib

namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Partitions
open Nat.Partition Arche.Lessons.CertFour.AbFinite.CountGroups
noncomputable section

abbrev Bound (n k : ℕ) := {p : Nat.Partition n // ∀ i ∈ p.parts, i ≤ k}

def includeSmall (n k : ℕ) : Bound n k → Bound n (k+1) :=
  fun p => ⟨p.val, fun i h => (p.property i h).trans (Nat.le_succ k)⟩

def insert (n k : ℕ) (p : Bound n (k+1)) : Bound (n+(k+1)) (k+1) :=
  ⟨⟨(k+1) ::ₘ p.val.parts,by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|h
      · omega
      · exact p.val.parts_pos h,
    by rw [Multiset.sum_cons,p.val.parts_sum,add_comm]⟩,
    by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|h
      · exact le_rfl
      · exact p.property i h⟩

lemma without {n k : ℕ} (p : Bound n (k+1)) (h : k+1 ∉ p.val.parts) :
    ∃ a : Bound n k, includeSmall n k a = p := by
  refine ⟨⟨p.val,fun i hi => ?_⟩,rfl⟩
  have := p.property i hi
  have ne : i ≠ k+1 := by rintro rfl; contradiction
  omega

lemma counting (n k : ℕ) : Nat.card (Bound (n+(k+1)) (k+1)) =
    Nat.card (Bound (n+(k+1)) k) + Nat.card (Bound n (k+1)) := by
  let f := Sum.elim (includeSmall (n+(k+1)) k) (insert n k)
  have no (x : Bound (n+(k+1)) k) (y : Bound n (k+1)) :
      includeSmall _ k x ≠ insert n k y := by
    intro eq
    have e : x.val.parts = (k+1) ::ₘ y.val.parts := congrArg (fun z => z.val.parts) eq
    have := x.property (k+1) (by rw [e]; simp)
    omega
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Bound (n+(k+1)) (k+1) => z.val) h))
      · exact (no a b h).elim
      · exact (no b a h.symm).elim
      · have e : (k+1) ::ₘ a.val.parts = (k+1) ::ₘ b.val.parts :=
          congrArg (fun z => z.val.parts) h
        exact congrArg Sum.inr (Subtype.ext (Nat.Partition.ext (by simpa using e)))
    · intro p
      by_cases h : k+1 ∈ p.val.parts
      · have e := Multiset.cons_erase h
        have s := p.val.parts_sum
        rw [← e,Multiset.sum_cons] at s
        let a : Bound n (k+1) :=
          ⟨⟨p.val.parts.erase (k+1),fun h => p.val.parts_pos (Multiset.mem_of_mem_erase h),
            by omega⟩,fun i hi => p.property i (Multiset.mem_of_mem_erase hi)⟩
        exact ⟨.inr a,Subtype.ext (Nat.Partition.ext e)⟩
      · obtain ⟨a,ha⟩ := without p h
        exact ⟨.inl a,ha⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sum]

def tally (n k : ℕ) : ℕ :=
  match k with
  | 0 => if n = 0 then 1 else 0
  | k+1 => tally n k + if k+1 ≤ n then tally (n-(k+1)) (k+1) else 0
termination_by n+k
decreasing_by all_goals omega

lemma card_bound (n k : ℕ) : Nat.card (Bound n k) = tally n k := by
  rw [tally.eq_def]
  cases k with
  | zero =>
    simp only
    split_ifs with h
    · subst n
      have : Nonempty (Bound 0 0) := ⟨⟨default,fun _ hi => le_of_mem_parts hi⟩⟩
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,this⟩
    · have : IsEmpty (Bound n 0) := by
        constructor
        intro p
        have : p.val.parts = 0 := Multiset.eq_zero_of_forall_notMem
          fun i hi => (p.val.parts_pos hi).not_ge (p.property i hi)
        exact h (by simpa [this] using p.val.parts_sum.symm)
      simp
  | succ k =>
    simp only
    split_ifs with h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_comm (k+1) m,counting, Nat.add_sub_cancel]
      rw [card_bound (m+(k+1)) k,card_bound m (k+1)]
    · have bij : Function.Bijective (includeSmall n k) :=
        ⟨fun _ _ he => Subtype.ext (congrArg (fun z : Bound n (k+1) => z.val) he),
          fun p => without p (fun hi => h (le_of_mem_parts hi))⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ bij),add_zero,card_bound n k]
termination_by n+k
decreasing_by all_goals omega

def P (n : ℕ) := Fintype.card (Nat.Partition n)

lemma compute (n : ℕ) : P n = tally n n := by
  rw [← card_bound, Nat.card_congr (Equiv.subtypeUnivEquiv
    (p := fun p : Nat.Partition n => ∀ i ∈ p.parts, i ≤ n) (fun _ _ h => le_of_mem_parts h)),
    Nat.card_eq_fintype_card]
  rfl

theorem small : [P 0,P 1,P 2,P 3,P 4,P 5,P 6,P 7,P 8] = [1,1,2,3,5,7,11,15,22] := by
  simp only [compute]
  norm_num [tally]

theorem primePower (p a : ℕ) (hp : p.Prime) : numberOfClasses (p^a) = P a := by
  rw [count _ (pow_ne_zero _ hp.ne_zero)]
  by_cases ha : a = 0
  · subst a
    simp [P]
  · rw [Nat.primeFactors_pow _ ha,hp.primeFactors,Finset.prod_singleton,
      Nat.factorization_pow,hp.factorization]
    simp [P]

theorem coprime (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    numberOfClasses (m*n) = numberOfClasses m * numberOfClasses n := by
  rw [count _ (mul_ne_zero hm hn),count _ hm,count _ hn,Nat.primeFactors_mul hm hn,
    Finset.prod_union, Nat.factorization_mul hm hn]
  · congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have no : ¬ i ∣ n := fun hi' => (Nat.mem_primeFactors.mp hi).1.not_dvd_one
        (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hi).2.1 hi')
      simp [Nat.factorization_eq_zero_of_not_dvd no]
    · apply Finset.prod_congr rfl
      intro i hi
      have no : ¬ i ∣ m := fun hi' => (Nat.mem_primeFactors.mp hi).1.not_dvd_one
        (h.gcd_eq_one ▸ Nat.dvd_gcd hi' (Nat.mem_primeFactors.mp hi).2.1)
      simp [Nat.factorization_eq_zero_of_not_dvd no]
  · exact Finset.disjoint_left.mpr fun i hi hi' => (Nat.mem_primeFactors.mp hi).1.not_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hi).2.1 (Nat.mem_primeFactors.mp hi').2.1)
end
end Arche.Lessons.Astra.AbelianInvariantFactors1.Partitions
