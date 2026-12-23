import Mathlib

noncomputable section
open Finset Equiv
namespace Arche.Lessons.Counting.Derangements

open scoped Classical in
lemma avoid {X : Type} [Fintype X] (n : ℕ) (P : Fin n → X → Prop)
    (f : ℕ → ℕ)
    (h : ∀ t : Finset (Fin n), Nat.card {x // ∀ i ∈ t, P i x} = f t.card) :
    (Nat.card {x // ∀ i, ¬ P i x} : ℤ) =
      ∑ k ∈ range (n+1), (n.choose k : ℤ) * ((-1)^k * f k) := by
  classical
  let A (i : Fin n) := univ.filter (P i)
  have mem (t : Finset (Fin n)) (B : Fin n → Finset X) (x : X) :
      x ∈ t.inf B ↔ ∀ i ∈ t, x ∈ B i := by
    rw [← singleton_subset_iff]
    rw [Finset.le_inf_iff]
    exact forall_congr' fun _ => forall_congr' fun _ => singleton_subset_iff
  have hi (t : Finset (Fin n)) : (t.inf A).card = f t.card := by
    rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [mem, A]
  have he : univ.filter (fun x => ∀ i, ¬ P i x) =
      univ.inf (fun i => (A i)ᶜ) := by
    ext x
    simp [mem, A]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he, inclusion_exclusion_card_inf_compl]
  simp_rw [hi]
  simpa [nsmul_eq_mul] using
    (sum_powerset_apply_card (x := (univ : Finset (Fin n))) (fun k => (-1 : ℤ)^k * f k))

def D (n : ℕ) := Fintype.card (derangements (Fin n))

lemma prescribed (n : ℕ) (t : Finset (Fin n)) :
    Fintype.card {σ : Perm (Fin n) // ∀ i ∈ t, σ i = i} = (n-t.card).factorial := by
  let e := Perm.subtypeEquivSubtypePerm (fun i => i ∉ t)
  have c := Fintype.card_congr e
  rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe] at c
  simpa [Function.IsFixedPt] using c.symm

/-- comb.count.derangements.proof-by-inclusion-exclusion -/
theorem byExclusion (n : ℕ) :
    (D n : ℚ) = n.factorial * ∑ k ∈ range (n+1), (-1 : ℚ)^k / k.factorial := by
  have h := avoid n (fun i (σ : Perm (Fin n)) => σ i = i)
    (fun k => (n-k).factorial) (by intro t; rw [Nat.card_eq_fintype_card]; exact prescribed n t)
  change (Nat.card (derangements (Fin n)) : ℤ) = _ at h
  rw [Nat.card_eq_fintype_card] at h
  change (D n : ℤ) = _ at h
  have q := congrArg (Int.cast (R := ℚ)) h
  push_cast at q
  rw [q, mul_sum]
  apply sum_congr rfl
  intro k hk
  have c := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  have a := congrArg (Nat.cast (R := ℚ)) c
  push_cast at a
  have hk' : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [← a]
  ring

lemma splitCycle (n : ℕ) : D (n+2) = (n+1)*(D n + D (n+1)) := by
  classical
  -- none denotes the last letter. Remove it and record its image i.
  let e : Fin (n+2) ≃ Option (Fin (n+1)) := Fintype.equivOfCardEq (by simp)
  have remove := Fintype.card_congr (e.derangementsCongr.trans
    derangements.derangementsOptionEquivSigmaAtMostOneFixedPoint)
  -- A fixed i after splicing out none means the original cycle was a pair.
  have fiber (i : Fin (n+1)) :
      Fintype.card {σ : Perm (Fin (n+1)) // Function.fixedPoints σ ⊆ {i}} =
        D n + D (n+1) := by
    rw [Fintype.card_congr (derangements.atMostOneFixedPointEquivSum_derangements i),
      Fintype.card_sum]
    congr 1
    exact Fintype.card_congr (Equiv.derangementsCongr (Fintype.equivOfCardEq
      (by rw [Fintype.card_compl_set]; simp)))
  unfold D at *
  rw [remove, Fintype.card_sigma]
  apply Eq.trans (sum_congr rfl fun i _ => fiber i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma initial : D 0 = 1 ∧ D 1 = 0 := by
  unfold D
  decide

lemma difference (n : ℕ) :
    (D (n+1) : ℚ) - (n+1 : ℚ)*D n = (-1 : ℚ)^(n+1) := by
  induction n with
  | zero => norm_num [initial.1, initial.2]
  | succ n ih =>
    rw [splitCycle, pow_succ _ (n+1), ← ih]
    push_cast
    ring

/-- comb.count.derangements.proof-by-recursion -/
theorem byRecursion (n : ℕ) :
    (D n : ℚ) = n.factorial * ∑ k ∈ range (n+1), (-1 : ℚ)^k / k.factorial := by
  rw [mul_comm, ← div_eq_iff (by positivity : (n.factorial : ℚ) ≠ 0)]
  induction n with
  | zero => simp [initial.1]
  | succ n ih =>
    rw [sum_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    field_simp
    linarith [difference n]

end Arche.Lessons.Counting.Derangements
