import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Plans
import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Loops
import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Orders
import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Count

set_option autoImplicit false
namespace Arche.Lessons.Astra.PermutationsBoxesAndNails1.Best
noncomputable section

open Equiv Finset MeasureTheory Shared Plans Orders Loops
open Arche.Developments.HundredBoxes.Claim1
open scoped Classical
variable {X : Type*} [LinearOrder X] [Fintype X]

def winners (m : ℕ) (P : Plan X) := univ.filter (Wins m P)
def boundedCycles (X : Type*) [LinearOrder X] [Fintype X] (m : ℕ) :=
  univ.filter (fun s : Perm X => ∀ C ∈ cycles s, C.card ≤ m)
def turns (m : ℕ) (u : X) :=
  (univ : Finset X).toList.permutations.toFinset.filter (Short m u)

/-- Compare with the plan-independent number of orders with short turns. -/
theorem compare_orders (m : ℕ) (P : Plan X) (u : X) :
    (winners m P).card ≤ (turns m u).card := by
  rw [← card_image_of_injective _ (inject (play m P) u)]
  apply card_le_card
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (order_perm _ _ _)),
    transfer m P u s (mem_filter.mp hs).2⟩

theorem turn_count (m : ℕ) (u : X) :
    (turns m u).card = (boundedCycles X m).card := by
  have eq : winners m (loops : Plan X) = boundedCycles X m := by
    ext s
    simp [winners, boundedCycles, loop_win]
  apply le_antisymm _ (eq ▸ compare_orders m loops u)
  rw [← card_image_of_injective _ (inject (follow m) u)]
  apply card_le_card
  intro t ht
  obtain ⟨hp,hs⟩ := mem_filter.mp ht
  obtain ⟨s,rfl,_⟩ := Orders.every (follow m) u t (List.mem_permutations.mp (List.mem_toFinset.mp hp))
  exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,short_cycles m u s hs⟩,rfl⟩

theorem optimal (m : ℕ) (P : Plan X) (u : X) :
    (winners m P).card ≤ (boundedCycles X m).card :=
  (compare_orders m P u).trans_eq (turn_count m u)

/-- Sum over equally likely arrangements, with the same probability law
on the private and shared coins for each arrangement. -/
theorem random_bound (m : ℕ) (u : X)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Plan X) (meas : ∀ s, MeasurableSet {ω | Wins m (P ω) s}) :
    (∑ s : Perm X, μ.real {ω | Wins m (P ω) s}) / (Fintype.card X).factorial ≤
      ((boundedCycles X m).card : ℝ) / (Fintype.card X).factorial := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f := fun s : Perm X => Set.indicator {ω | Wins m (P ω) s} (fun _ => (1:ℝ))
  have hi (s : Perm X) : Integrable (f s) μ := (integrable_const _).indicator (meas s)
  calc
    _ = ∫ ω, ∑ s : Perm X, f s ω ∂μ := by
      rw [integral_finsetSum _ (fun s _ => hi s)]
      exact sum_congr rfl fun s _ => (integral_indicator_one (μ := μ) (meas s)).symm
    _ ≤ ∫ _ : Ω, ((boundedCycles X m).card : ℝ) ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun s _ => hi s)) (integrable_const _)
      intro ω
      have h := optimal m (P ω) u
      simp only [winners, card_filter] at h
      simp only [f, Set.indicator, Set.mem_ofPred_eq]
      exact_mod_cast h
    _ = _ := by simp

/-- With loops the winning placements already account for every good order. -/
theorem no_loss (m : ℕ) (u : X) (s : Perm X) :
    Short m u (order (play m loops) u s) ↔ Wins m loops s := by
  refine ⟨fun h => ?_, transfer _ _ _ _⟩
  let f := order (play m loops) u
  have eq : (winners m loops).image f = turns m u := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (order_perm _ _ _)),
        transfer m loops u r (mem_filter.mp hr).2⟩
    · rw [card_image_of_injective _ (inject _ _), turn_count]
      exact card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, (loop_win m r).mpr (mem_filter.mp hr).2⟩
  have mem : f s ∈ turns m u :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (order_perm _ _ _)),h⟩
  rw [← eq] at mem
  obtain ⟨r,hr,he⟩ := mem_image.mp mem
  rw [← inject (play m loops) u he]
  exact (mem_filter.mp hr).2

/-- All six steps of the open-box proof. The underlying finite ordered type
numbers both persons and boxes. A random seed selects the entire adaptive
plan, including any choices contingent on the person's observations. -/
theorem certificate (X : Type*) [LinearOrder X] [Fintype X] (m : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ Fintype.card X) :
    (∀ u : X, ∀ P : Plan X,
      (∀ s, Wins m P s → Short m u (order (play m P) u s)) ∧
      (∀ l : List X, l.Perm univ.toList → ∃! s, order (play m P) u s = l) ∧
      (winners m P).card ≤ (turns m u).card ∧
      (turns m u).card = (boundedCycles X m).card ∧
      (∀ s, Short m u (order (play m loops) u s) ↔ Wins m loops s)) ∧
    (∀ s : Perm X, Wins m loops s ↔ ∀ C ∈ cycles s, C.card ≤ m) ∧
    (∀ P : Plan X, (winners m P).card ≤ (boundedCycles X m).card) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (P : Ω → Plan X), (∀ s, MeasurableSet {ω | Wins m (P ω) s}) →
      (∑ s : Perm X, μ.real {ω | Wins m (P ω) s}) / (Fintype.card X).factorial ≤
        ((boundedCycles X m).card : ℝ) / (Fintype.card X).factorial) ∧
    (Fintype.card X ≤ 2*m →
      ((boundedCycles X m).card : ℝ) / (Fintype.card X).factorial =
        1 - ∑ k ∈ Ioc m (Fintype.card X), 1 / (k : ℝ)) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (hm.trans hn)
  refine ⟨fun v P => ⟨transfer m P v, Orders.every _ _, compare_orders m P v, turn_count m v,
    no_loss m v⟩, loop_win m, fun P => optimal m P u,
    fun _ _ μ _ P => random_bound m u μ P, fun h => ?_⟩
  unfold boundedCycles
  rw [Count.count X m hm hn h]
  field_simp


end
end Arche.Lessons.Astra.PermutationsBoxesAndNails1.Best
