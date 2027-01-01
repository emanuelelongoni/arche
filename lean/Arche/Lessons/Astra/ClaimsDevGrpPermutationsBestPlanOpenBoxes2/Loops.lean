import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts
import Arche.Developments.HundredBoxes.Claim1

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Loops

open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts
open Arche.Developments.HundredBoxes.Claim1
open Finset Function
noncomputable section

variable {n : ℕ}

private lemma mem (s : Arr n) (p : Fin n) (k : ℕ) : opened s p k ∈ cyc s p := by
  rw [opened_eq]
  exact mem_filter.mpr ⟨mem_univ _, ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩⟩

private lemma early (s : Arr n) (p : Fin n) {i j : ℕ}
    (hi : i < #(cyc s p)) (hj : j < #(cyc s p)) (e : opened s p i = opened s p j) :
    i = j := by
  rw [card_cyc] at hi hj
  rw [opened_eq, opened_eq] at e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp e

/-- After returning to p, list the unopened boxes in increasing order. -/
private def pick (s : Arr n) (p i : Fin n) : Fin n :=
  if h : i.val < #(cyc s p) then opened s p i.val
  else (cyc s p)ᶜ.orderEmbOfFin (show card ((cyc s p)ᶜ) = n - #(cyc s p) by rw [card_compl, Fintype.card_fin])
    ⟨i.val - #(cyc s p), by omega⟩

private lemma inject (s : Arr n) (p : Fin n) : Injective (pick s p) := by
  intro i j e
  unfold pick at e
  split at e <;> split at e
  · exact Fin.ext (early s p (by assumption) (by assumption) e)
  · have h := mem s p i.val
    rw [e] at h
    exact False.elim ((mem_compl.mp (orderEmbOfFin_mem _ _ _)) h)
  · have h := mem s p j.val
    rw [← e] at h
    exact False.elim ((mem_compl.mp (orderEmbOfFin_mem _ _ _)) h)
  · have eq := congrArg Fin.val (((cyc s p)ᶜ.orderEmbOfFin (show card ((cyc s p)ᶜ) = n - #(cyc s p) by rw [card_compl, Fintype.card_fin])).injective e)
    dsimp at eq
    omega

private def order (p : Fin n) (s : Arr n) : Arr n :=
  Equiv.ofBijective (pick s p) (Finite.injective_iff_bijective.mp (inject s p))

private lemma before (s : Arr n) (p i : Fin n) (h : i.val < #(cyc s p)) :
    order p s i = opened s p i.val := by
  change pick s p i = _
  simp [pick,h]

private lemma causal (p : Fin n) (s t : Arr n) (i : Fin n)
    (h : ∀ j < i, s (order p s j) = t (order p s j)) :
    order p s i = order p t i := by
  have eq (k : ℕ) (hk : k ≤ i.val) (hc : k ≤ #(cyc s p)) :
      opened s p k = opened t p k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := h ⟨k, by omega⟩ (by exact hk)
      rw [before s p ⟨k, by omega⟩ hc] at e
      rw [opened, opened, ← ih (by omega) (by omega)]
      exact e
  have sub (k : ℕ) (hk : k ≤ i.val+1) (hc : k ≤ #(cyc s p)) : k ≤ #(cyc t p) := by
    rw [← card_range k]
    refine card_le_card_of_injOn (opened s p) ?_ ?_
    · intro j hj
      have hj' := mem_range.mp hj
      change opened s p j ∈ cyc t p
      rw [eq j (by omega) (by omega)]
      exact mem t p j
    · intro j hj l hl e
      exact early s p ((mem_range.mp hj).trans_le hc) ((mem_range.mp hl).trans_le hc) e
  by_cases hi : i.val < #(cyc s p)
  · rw [before s p i hi, before t p i (sub _ le_rfl hi)]
    exact eq _ le_rfl hi.le
  have ht : #(cyc t p) ≤ #(cyc s p) := by
    obtain ⟨j,hj,ret,_⟩ := (certificate s).1 p
    refine (finds_iff t _ p).mp ⟨j, by omega, ?_⟩
    rw [← opened, ← eq (j+1) (by omega) hj.le, opened, ret]
  have sets : cyc s p = cyc t p := by
    refine eq_of_subset_of_card_le ?_ ht
    intro x hx
    obtain ⟨k,rfl⟩ := (mem_filter.mp hx).2.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq]
    have hk := Nat.mod_lt k (period_pos s p)
    rw [← card_cyc] at hk
    rw [← opened_eq, eq _ (by rw [← card_cyc]; omega) (by rw [← card_cyc]; omega)]
    exact mem t p _
  change pick s p i = pick t p i
  unfold pick
  simp only [sets, show ¬ i.val < #(cyc t p) by omega, dite_false]
  rfl

def plan (p : Fin n) : Plan n := ⟨order p, causal p⟩

theorem loops (n : ℕ) : ∃ P : Fin n → Plan n, ∀ (m : ℕ) (s : Arr n),
    (∀ p, Finds (P p) m p s) ↔ Short m s := by
  refine ⟨plan, fun m s => forall_congr' fun p => ?_⟩
  change Finds (plan p) m p s ↔ #(cyc s p) ≤ m
  constructor
  · rintro ⟨i,hi,e⟩
    by_cases h : i.val < #(cyc s p)
    · change s (order p s i) = p at e
      rw [before s p i h] at e
      exact (finds_iff s m p).mp ⟨i.val,hi,e⟩
    · omega
  · intro h
    obtain ⟨i,hi,ret,_⟩ := (certificate s).1 p
    have hn : #(cyc s p) ≤ n := by simpa using card_le_univ (cyc s p)
    let j : Fin n := ⟨i,by omega⟩
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    change s (order p s j) = p
    rw [before s p j (by dsimp [j]; omega)]
    exact ret

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Loops
