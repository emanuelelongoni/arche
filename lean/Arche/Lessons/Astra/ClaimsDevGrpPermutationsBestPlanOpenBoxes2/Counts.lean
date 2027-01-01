import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
import Arche.Developments.HundredBoxes.Claim3

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts

open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Arche.Developments.HundredBoxes.Claim3 Finset
open scoped Classical

variable {n : ℕ}

def Short (m : ℕ) (s : Arr n) : Prop :=
  ∀ x, (Finset.univ.filter (fun y => s.SameCycle x y)).card ≤ m

noncomputable def count (n m : ℕ) :=
  (Finset.univ.filter (fun s : Arr n => Short m s)).card

noncomputable def has (n k : ℕ) : Finset (Arr n) :=
  {s | ∃ x, #(cyc s x) = k}

private lemma size (s : Arr n) (x : Fin n) : #(cyc s x) ≤ n := by
  simpa using card_le_univ (cyc s x)

private lemma longer (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ n) (h2 : n < 2 * k) :
    k * #(has n k) = n.factorial := by
  have e := long (X := Fin n) k hk (by simpa using hle) (by simpa using h2)
  rw [Fintype.card_fin] at e
  refine e.symm ▸ ?_
  congr 2
  ext s
  simp [has]

theorem individual : #(has 4 4) = 6 ∧ #(has 5 4) = 30 ∧ #(has 5 5) = 24 := by
  have a := longer (n := 4) 4 (by decide) (by decide) (by decide)
  have b := longer (n := 5) 4 (by decide) (by decide) (by decide)
  have c := longer (n := 5) 5 (by decide) (by decide) (by decide)
  rw [show Nat.factorial 4 = 24 by decide] at a
  rw [show Nat.factorial 5 = 120 by decide] at b c
  omega

private lemma split (h : n ≤ 5) : count n 3 + (#(has n 4) + #(has n 5)) = n.factorial := by
  have bad : (univ.filter fun s : Arr n => ¬Short 3 s) = has n 4 ∪ has n 5 := by
    ext s
    simp only [has, mem_union, mem_filter, mem_univ, true_and, Short, not_forall, not_le]
    change (∃ x, 3 < #(cyc s x)) ↔ _
    constructor
    · rintro ⟨x,hx⟩
      have := size s x
      by_cases e : #(cyc s x) = 4
      · exact Or.inl ⟨x,e⟩
      exact Or.inr ⟨x, by omega⟩
    · rintro (⟨x,hx⟩ | ⟨x,hx⟩) <;> exact ⟨x, by omega⟩
  have disj : Disjoint (has n 4) (has n 5) := by
    rw [disjoint_left]
    intro s ha hb
    obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
    obtain ⟨y,hy⟩ := (mem_filter.mp hb).2
    have e := (cyc_eq_iff s x y).mpr (same s (by rw [Fintype.card_fin]; omega))
    rw [e,hy] at hx
    contradiction
  have e := card_filter_add_card_filter_not (s := (univ : Finset (Arr n))) (Short 3)
  rw [bad, card_union_of_disjoint disj, card_univ, Fintype.card_perm, Fintype.card_fin] at e
  exact e

theorem only_id (s : Arr n) : Short 1 s ↔ s = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro x
    exact card_le_one.mp (show #(cyc s x) ≤ 1 from h x) (s x)
      ((mem_cyc _ _ _).mpr ⟨1, by simp⟩) x ((mem_cyc _ _ _).mpr (.refl _ _))
  · rintro rfl x
    simp [Equiv.Perm.sameCycle_one, card_le_one]

theorem small : count 4 3 = 18 ∧ count 5 3 = 66 ∧ count 3 1 = 1 := by
  have empty : has 4 5 = ∅ := by
    rw [has, filter_eq_empty_iff]
    rintro s _ ⟨x,hx⟩
    have := size s x
    omega
  obtain ⟨a,b,c⟩ := individual
  have e := split (n := 4) (by decide)
  have f := split (n := 5) (by decide)
  rw [empty, card_empty, a, show Nat.factorial 4 = 24 by decide] at e
  rw [b,c, show Nat.factorial 5 = 120 by decide] at f
  refine ⟨by omega, by omega, ?_⟩
  rw [count, show (univ.filter fun s : Arr 3 => Short 1 s) = {1} by ext s; simp [only_id], card_singleton]

theorem hundred : (0.3118 : ℚ) < (count 100 50 : ℚ) / (Nat.factorial 100 : ℚ) ∧
    (count 100 50 : ℚ) / (Nat.factorial 100 : ℚ) < 0.3119 := by
  have e : (count 100 50 : ℚ) = (Nat.factorial 100 : ℚ) * (1 - tail 50) := by
    have eq (s : Arr 100) : (∀ C ∈ cycles s, #C ≤ 50) ↔ Short 50 s := by
      simp only [cycles, mem_image, mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      rfl
    have h := noLong (X := Fin 100) 50 (by simp)
    simp only [eq] at h
    exact h
  have hn : (Nat.factorial 100 : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 100).ne'
  rw [e, mul_div_cancel_left₀ _ hn]
  exact ⟨by decide +kernel, by decide +kernel⟩

end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts
