import Arche.Lessons.Astra.PermutationsBoxesAndNails3.One
import Arche.Lessons.Astra.PermutationsBoxesAndNails3.Relabel
import Arche.Lessons.Astra.PermutationsBoxesAndNails1.Best

/-! The three answers for the same private, adaptive search model as the
general best-plan theorem. A random seed may correlate the players' choices,
but it has the same distribution for every arrangement. -/

noncomputable section
namespace Arche.Lessons.Astra.PermutationsBoxesAndNails3.Other

open Equiv Finset MeasureTheory
open PermutationsBoxesAndNails1 PermutationsBoxesAndNails1.Plans
open Arche.Developments.HundredBoxes
open scoped Classical

universe u
variable {n : ℕ}

def chance (m : ℕ) (P : Plan (Fin n)) : ℝ :=
  (↑(Best.winners m P).card : ℝ) / n.factorial

def Greatest (n m : ℕ) (v : ℝ) : Prop :=
  IsGreatest (Set.range (chance (n := n) m)) v ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Plan (Fin n)), (∀ s, MeasurableSet {ω | Wins m (P ω) s}) →
    (∑ s : Perm (Fin n), μ.real {ω | Wins m (P ω) s}) / n.factorial ≤ v

def share (n m : ℕ) : ℝ :=
  (↑(univ.filter (Relabel.Short (n := n) m)).card : ℝ) / n.factorial

lemma short (m : ℕ) (s : Perm (Fin n)) :
    (∀ C ∈ Claim1.cycles s, C.card ≤ m) ↔ Relabel.Short m s := by
  simp only [Claim1.cycles, mem_image, mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  rfl

lemma bounded (n m : ℕ) :
    Best.boundedCycles (Fin n) m = univ.filter (Relabel.Short (n := n) m) :=
  filter_congr fun s _ => short m s

/-- A strategy names π(p) on an empty history and π(q) after seeing q. -/
def renamed (π : Perm (Fin n)) : Plan (Fin n) :=
  fun p h => some (π (h.headD p))

/-- This identifies the actual private searches, including early stops. -/
lemma visits (π s : Perm (Fin n)) (p : Fin n) (m : ℕ) (h : List (Fin n)) :
    boxes (renamed π) s p m h = (boxes loops (s * π) p m h).map π := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    simp only [boxes, renamed, loops, List.map_cons]
    by_cases c : s (π (h.headD p)) = p
    · rw [ite_eq_left c, ite_eq_left (show (s * π) (h.headD p) = p from c)]
      rfl
    · rw [ite_eq_right c, ite_eq_right (show (s * π) (h.headD p) ≠ p from c)]
      exact congrArg (List.cons _) (ih _)

lemma wins (π s : Perm (Fin n)) (m : ℕ) :
    Wins m (renamed π) s ↔ Relabel.Short m (s * π) := by
  rw [← short, ← loop_win]
  apply forall_congr'
  intro p
  rw [visits, List.mem_map]
  constructor
  · rintro ⟨x, hx, e⟩
    change π.symm (s.symm p) ∈ _
    rwa [← e, π.symm_apply_apply]
  · intro h
    exact ⟨π.symm (s.symm p), h, π.apply_symm_apply _⟩

lemma achieves (π : Perm (Fin n)) (m : ℕ) : chance m (renamed π) = share n m := by
  obtain ⟨_, eq, cnt⟩ := Relabel.certificate π m
  have same : Best.winners m (renamed π) = univ.filter (Relabel.Wins π m) :=
    filter_congr fun s _ => (wins π s m).trans (eq s).symm
  rw [chance, same, cnt, share]

theorem greatest (hn : 2 ≤ n) (m : ℕ) : Greatest.{u} n m (share n m) := by
  let p : Fin n := ⟨0, by omega⟩
  refine ⟨⟨⟨_, achieves (1 : Perm (Fin n)) m⟩, ?_⟩, ?_⟩
  · rintro _ ⟨P, rfl⟩
    have h := Best.optimal m P p
    rw [bounded] at h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  · intro Ω inst μ prob P meas
    simpa only [Fintype.card_fin, bounded, share] using Best.random_bound m p μ P meas

/-- At budget one, even a strategy with provisions for every history is
evaluated only on empty histories. A choice of none sees no slip. -/
def initial (P : Plan (Fin n)) : One.Plan n := fun p => P p []

lemma single (P : Plan (Fin n)) (s : Perm (Fin n)) :
    Wins 1 P s ↔ One.Wins (initial P) s := by
  apply forall_congr'
  intro p
  cases h : P p [] with
  | none => simp [initial, boxes, h]
  | some b =>
    simp only [initial, h, boxes, Option.some.injEq, ite_self, List.mem_singleton]
    constructor
    · exact fun he => ⟨b, rfl, (s.symm_apply_eq.mp he).symm⟩
    · rintro ⟨_, rfl, e⟩
      exact s.symm_apply_eq.mpr e.symm

lemma one_chance (P : Plan (Fin n)) : chance 1 P = One.chance (initial P) := by
  have eq : Best.winners 1 P = One.winners (initial P) := filter_congr fun s _ => single P s
  rw [chance, eq, One.chance, Fintype.card_perm, Fintype.card_fin]

lemma share_one (n : ℕ) : share n 1 = 1 / (n.factorial : ℝ) := by
  have eq : univ.filter (Relabel.Short (n := n) 1) = {1} := by
    ext s
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ _)]
    exact One.cycles s
  rw [share, eq, card_singleton, Nat.cast_one]

/-- Answers (a), (b), (c). The first-return index is counted from one.
The displayed trace is continued as long as necessary to identify that
return. The private search itself stops at success or the given budget. -/
theorem solution (hn : 2 ≤ n) :
    (Greatest.{u} n 1 (1 / (n.factorial : ℝ)) ∧
      (∀ P : Plan (Fin n), chance 1 P = 1 / (n.factorial : ℝ) ↔
        (∀ p, ∃ b, P p [] = some b) ∧ ∀ p q b, P p [] = some b → P q [] = some b → p = q) ∧
      (∀ P : Plan (Fin n), ¬ One.Distinct (initial P) → chance 1 P = 0) ∧
      ∀ π s : Perm (Fin n), Wins 1 (renamed π) s ↔ s = π.symm) ∧
    Greatest.{u} n (n - 1) (1 - 1 / (n : ℝ)) ∧
    ∀ π : Perm (Fin n),
      (∀ (s : Perm (Fin n)) p i, s (Claim7.opened s π p i) = (s * π)^[i+1] p) ∧
      (∀ (s : Perm (Fin n)) p, ∃ i, i+1 = #(Claim7.cyc (s * π) p) ∧
        s (Claim7.opened s π p i) = p ∧ ∀ j < i, s (Claim7.opened s π p j) ≠ p) ∧
      Function.Bijective (fun s : Perm (Fin n) => s * π) ∧
      ∀ m : ℕ, (∀ s, Wins m (renamed π) s ↔ Relabel.Short m (s * π)) ∧
        chance m (renamed π) = share n m ∧ Greatest.{u} n m (chance m (renamed π)) := by
  refine ⟨⟨?_, ?_, ?_, fun π s => (single _ _).trans (One.inverse π s)⟩, ?_, ?_⟩
  · rw [← share_one]
    exact greatest hn 1
  · intro P
    rw [one_chance]
    exact One.optimal _
  · intro P h
    rw [one_chance, One.prob, ite_eq_right h]
  · have eq : share n (n-1) = 1 - 1 / (n : ℝ) := Relabel.share hn
    rw [← eq]
    exact greatest hn _
  · intro π
    refine ⟨fun s => Claim7.found s π, Relabel.first π, ?_, fun m =>
      ⟨fun s => wins π s m, achieves π m, ?_⟩⟩
    · exact ⟨fun _ _ h => mul_right_cancel h, fun t => ⟨t * π⁻¹, by simp⟩⟩
    · rw [achieves]
      exact greatest hn _

end Arche.Lessons.Astra.PermutationsBoxesAndNails3.Other
