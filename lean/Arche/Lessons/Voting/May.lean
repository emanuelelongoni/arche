import Mathlib
namespace Arche.Lessons.Voting.May
open Finset
variable {N : Type} [Fintype N]
def Valid (v : N → ℤ) := ∀ i, -1 ≤ v i ∧ v i ≤ 1

lemma tally (v : N → ℤ) (hv : Valid v) :
    ∑ i, v i = ((univ.filter fun i => v i = 1).card : ℤ) -
      (univ.filter fun i => v i = -1).card := by
  calc
    _ = ∑ i, ((if v i = 1 then 1 else 0 : ℤ) - (if v i = -1 then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      have := hv i
      split_ifs <;> omega
    _ = _ := by rw [sum_sub_distrib, sum_boole, sum_boole]

lemma signOnValid [Nonempty N] (f : (N → ℤ) → ℤ)
    (anon : ∀ v, Valid v → ∀ e : Equiv.Perm N, f v = f (v ∘ e))
    (neutral : ∀ v, Valid v → f (-v) = -f v)
    (resp : ∀ w v, Valid w → Valid v → 0 ≤ f w → v ≠ w → (∀ i, w i ≤ v i) → f v = 1)
    (v : N → ℤ) (hv : Valid v) : f v = Int.sign (∑ i, v i) := by
  classical
  have tie (u : N → ℤ) (hu : Valid u) (h : ∑ i, u i = 0) : f u = 0 := by
    rw [tally u hu] at h
    have eq : (univ.filter fun i => u i = 1).card =
        (univ.filter fun i => u i = -1).card := by omega
    have counts (c : ℤ) : Fintype.card {i // (-u) i = c} =
        Fintype.card {i // u i = c} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      by_cases hc : c = 1
      · subst c
        simpa [neg_eq_iff_eq_neg] using eq.symm
      by_cases hm : c = -1
      · subst c
        simpa [neg_eq_iff_eq_neg] using eq
      congr 1
      ext i
      simp only [mem_filter, Pi.neg_apply, mem_univ, true_and]
      have := hu i
      omega
    let e := fun c => Fintype.equivOfCardEq (counts c)
    have perm : u ∘ Equiv.ofFiberEquiv e = -u := funext (Equiv.ofFiberEquiv_map e)
    have a := anon u hu (Equiv.ofFiberEquiv e)
    rw [perm, neutral u hu] at a
    omega
  have positive (u : N → ℤ) (hu : Valid u) (h : 0 < ∑ i, u i) : f u = 1 := by
    obtain ⟨s, hs, size⟩ := exists_subset_card_eq
      (show (∑ i, u i).toNat ≤ (univ.filter fun i => u i = 1).card by
        rw [tally u hu]; omega)
    let w := fun i => if i ∈ s then (0 : ℤ) else u i
    have one (i) (hi : i ∈ s) := (mem_filter.mp (hs hi)).2
    have valid : Valid w := by intro i; unfold w; split <;> simp [hu i]
    have zero : ∑ i, w i = 0 := by
      calc
        _ = ∑ i, (u i - if i ∈ s then 1 else 0) := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ s <;> simp [w, hi, one]
        _ = 0 := by rw [sum_sub_distrib, sum_boole]; simp [size, h.le]
    apply resp w u valid hu (tie w valid zero).ge
    · intro he
      rw [← he] at zero
      omega
    · intro i
      by_cases hi : i ∈ s <;> simp [w, hi, one]
  rcases lt_trichotomy 0 (∑ i, v i) with h|h|h
  · rw [positive v hv h, Int.sign_eq_one_of_pos h]
  · rw [tie v hv h.symm, ← h]; rfl
  · have hn : Valid (-v) := by
      intro i
      simp only [Pi.neg_apply]
      have := hv i
      omega
    have a := positive (-v) hn (by simp [sum_neg_distrib,h])
    rw [neutral v hv] at a
    rw [Int.sign_eq_neg_one_of_neg h]
    omega

abbrev Ballot (N : Type) := {v : N → ℤ // Valid v}
abbrev Vote := {z : ℤ // -1 ≤ z ∧ z ≤ 1}

def reverseVotes (v : Ballot N) : Ballot N :=
  ⟨-v.val, by
    intro i
    simp only [Pi.neg_apply]
    have := v.property i
    omega⟩

def reorder (v : Ballot N) (e : Equiv.Perm N) : Ballot N :=
  ⟨v.val ∘ e, fun i => v.property (e i)⟩

/-- comb.choices.may.proof -/
theorem may [Nonempty N] (f : Ballot N → Vote)
    (anon : ∀ v e, f v = f (reorder v e))
    (neutral : ∀ v, (f (reverseVotes v)).val = -(f v).val)
    (resp : ∀ w v : Ballot N, 0 ≤ (f w).val → v ≠ w →
      (∀ i, w.val i ≤ v.val i) → (f v).val = 1)
    (v : Ballot N) : (f v).val = Int.sign (∑ i, v.val i) := by
  classical
  let g (u : N → ℤ) := if h : Valid u then (f ⟨u,h⟩).val else 0
  have eval (u : Ballot N) : g u.val = (f u).val := dite_eq_left u.property
  rw [← eval v]
  refine signOnValid g ?_ ?_ ?_ v.val v.property
  · intro u hu e
    exact (eval ⟨u,hu⟩).trans ((congrArg Subtype.val (anon ⟨u,hu⟩ e)).trans
      (eval (reorder ⟨u,hu⟩ e)).symm)
  · intro u hu
    exact (eval (reverseVotes ⟨u,hu⟩)).trans ((neutral ⟨u,hu⟩).trans
      (congrArg Neg.neg (eval ⟨u,hu⟩).symm))
  · intro w u hw hu ge ne le
    exact (eval ⟨u,hu⟩).trans (resp ⟨w,hw⟩ ⟨u,hu⟩
      (ge.trans_eq (eval ⟨w,hw⟩)) (fun e => ne (congrArg Subtype.val e)) le)
end Arche.Lessons.Voting.May
