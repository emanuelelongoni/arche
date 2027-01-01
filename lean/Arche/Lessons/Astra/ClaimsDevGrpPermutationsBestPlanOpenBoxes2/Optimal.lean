import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Upper
import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Individual
import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Loops
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Optimal
noncomputable section
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open Finset
open scoped Classical
variable {n : ℕ}
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Counts
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Upper
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Individual
open Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Loops

/-- The number won by a full plan. A player can always continue to an
unopened box. Stopping sooner or spending looks on repeats can only
remove successes, so the same upper bound applies to every such outcome. -/
def Best (n m k : ℕ) : Prop :=
  (∀ (P : Fin n → Plan n) (W : Arr n → Prop), (∀ s, W s → wins m P s) →
    #(univ.filter W) ≤ k) ∧
  ∃ P : Fin n → Plan n, (∀ s, wins m P s ↔ Short m s) ∧ #(univ.filter (wins m P)) = k

theorem sharp (n m : ℕ) : Best n m (count n m) := by
  obtain ⟨P,h⟩ := loops n
  constructor
  · intro Q W hW
    exact le_trans (card_le_card (fun s hs => mem_filter.mpr ⟨mem_univ _, hW s (mem_filter.mp hs).2⟩)) (upper m Q)
  · refine ⟨P, h m, ?_⟩
    exact congrArg Finset.card (filter_congr fun s _ => h m s)

theorem smallTeams :
    Best 4 3 18 ∧ Best 5 3 66 ∧ Best 3 1 1 ∧
    #(has 4 4) = 6 ∧ #(has 5 4) = 30 ∧ #(has 5 5) = 24 ∧
    (∀ s : Arr 3, Short 1 s ↔ s = 1) := by
  obtain ⟨a,b,c⟩ := small
  exact ⟨a ▸ sharp 4 3, b ▸ sharp 5 3, Eq.mp (congrArg (Best 3 1) c) (sharp 3 1),
    individual.1, individual.2.1, individual.2.2, only_id⟩

def winsCount (W : Arr 100 → Prop) : ℕ := #(univ.filter W)

def allChance (W : Result) : ℚ :=
  (↑(winsCount fun s => ∀ p, W p s) : ℚ) / (Nat.factorial 100 : ℚ)


private lemma ratio {a b c : ℕ} (h : a ≤ b) (h' : (b : ℚ) / c < 0.3119) :
    (a : ℚ) / c < 0.4 :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _))
    (h'.trans (by norm_num))

lemma teamBound (P : Team) (W : Result) (h : ∀ p s, W p s → full P p s) :
    allChance W < 0.4 := by
  have a : winsCount (fun s => ∀ p, W p s) ≤ count 100 50 :=
    (sharp 100 50).1 P (fun s => ∀ p, W p s) fun s hs p => h p s (hs p)
  exact ratio a hundred.2

theorem largeTeam :
    Best 100 50 (count 100 50) ∧
    (0.3118 : ℚ) < (count 100 50 : ℚ) / (Nat.factorial 100 : ℚ) ∧
    (count 100 50 : ℚ) / (Nat.factorial 100 : ℚ) < 0.3119 ∧
    (∀ (P : Team) (W : Result), (∀ p s, W p s → full P p s) →
      allChance W < 0.4 ∧ (∀ p, chance W p ≤ 1/2) ∧ average W ≤ 50 ∧ average W ≠ 60) ∧
    (∃ P, chance (full P) 0 = 1/2 ∧ ∀ s, score (full P) s = 50) :=
  ⟨sharp 100 50, hundred.1, hundred.2, fun P W h => ⟨teamBound P W h, bounds P W h⟩, certificate.2.2⟩

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Optimal
