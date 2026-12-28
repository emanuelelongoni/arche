import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Individual

open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Finset
open scoped Classical
noncomputable section

abbrev Team := Fin 100 → Plan 100
abbrev Result := Fin 100 → Arr 100 → Prop

def full (P : Team) : Result := fun p s => Finds (P p) 50 p s

def chance (W : Result) (p : Fin 100) : ℚ :=
  (∑ s, if W p s then (1 : ℚ) else 0) / Fintype.card (Arr 100)

def score (W : Result) (s : Arr 100) : ℕ :=
  #{p | W p s}

def average (W : Result) : ℚ :=
  (∑ s, (score W s : ℚ)) / Fintype.card (Arr 100)

private lemma pos : 0 < (Fintype.card (Arr 100) : ℚ) := by
  exact_mod_cast Fintype.card_pos

private lemma first (P : Plan 100) (s : Arr 100) (p : Fin 100) :
    Finds P 50 p s ↔ ((row P s).symm p).val < 50 := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · exact fun h => ⟨_, h, Equiv.apply_symm_apply _ _⟩

/-- Reversal pairs rows with the slip in the first half with rows in the second. -/
theorem half (P : Team) (p : Fin 100) : chance (full P) p = 1/2 := by
  let a (s : Arr 100) : ℚ := if (s.symm p).val < 50 then 1 else 0
  let rev (s : Arr 100) := Fin.revPerm.trans s
  have hr : Function.Involutive rev := by
    intro s
    ext i
    simp [rev]
  have both (s : Arr 100) : a s + a (rev s) = 1 := by
    have ar := Fin.add_rev_cast (n := 99) (s.symm p)
    simp only [a, rev, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    split_ifs <;> norm_num <;> omega
  have e : (∑ s, if full P p s then (1 : ℚ) else 0) = ∑ s, a s := by
    refine Fintype.sum_bijective _ (bij (P p)) _ _ fun s => ?_
    simp [full, first, a]
  have e' : (∑ s, a (rev s)) = ∑ s, a s :=
    Fintype.sum_bijective _ hr.bijective _ _ fun _ => rfl
  have h : (∑ s, a s) + (∑ s, a s) = (Fintype.card (Arr 100) : ℚ) := by
    nth_rw 2 [← e']
    rw [← sum_add_distrib]
    simp only [both, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [chance, e, div_eq_iff pos.ne']
  linarith

private lemma linearity (W : Result) : average W = ∑ p, chance W p := by
  unfold average chance score
  rw [← sum_div, sum_comm (s := (univ : Finset (Fin 100)))]
  simp only [sum_boole]

/-- Early stops and repeated looks can only remove successes from the extended plan. -/
theorem bounds (P : Team) (W : Result) (hw : ∀ p s, W p s → full P p s) :
    (∀ p, chance W p ≤ 1/2) ∧ average W ≤ 50 ∧ average W ≠ 60 := by
  have one (p) : chance W p ≤ 1/2 := by
    rw [← half P p]
    apply div_le_div_of_nonneg_right _ pos.le
    exact sum_le_sum fun s _ => by
      by_cases h : W p s
      · simp [h, hw p s h]
      · rw [ite_eq_right h]; split <;> norm_num
  have all : average W ≤ 50 := by
    rw [linearity]
    refine (sum_le_sum (s := univ) (fun p _ => one p)).trans ?_
    norm_num
  exact ⟨one, all, ne_of_lt (all.trans_lt (by norm_num))⟩

/-- Every person opens the first fifty boxes in numerical order. -/
def same : Team := fun _ => ⟨fun _ => Equiv.refl _, fun _ _ _ _ => rfl⟩

theorem shared (s : Arr 100) : score (full same) s = 50 := by
  have e : (univ.filter fun p => full same p s) = (Iio (50 : Fin 100)).map s.toEmbedding := by
    ext p
    simp only [mem_filter, mem_univ, true_and, full, first, mem_map, mem_Iio,
      Equiv.toEmbedding_apply]
    change (s.symm p).val < 50 ↔ ∃ i < (50 : Fin 100), s i = p
    constructor
    · exact fun h => ⟨_, h, s.apply_symm_apply p⟩
    · rintro ⟨i,hi,rfl⟩
      rw [s.symm_apply_apply]
      exact hi
  rw [score, e, card_map, Fin.card_Iio]
  rfl

theorem certificate :
    (∀ (P : Team) (W : Result), (∀ p s, W p s → full P p s) →
       (∀ p, chance W p ≤ 1/2) ∧ average W ≤ 50 ∧ average W ≠ 60) ∧
    (∀ P p, chance (full P) p = 1/2) ∧
    (∃ P, chance (full P) 0 = 1/2 ∧ ∀ s, score (full P) s = 50) :=
  ⟨bounds, half, same, half same 0, shared⟩

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Individual
