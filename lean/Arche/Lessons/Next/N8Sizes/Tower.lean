import Arche.Lessons.InfiniteSets.KonigSum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# A set with more sequences than elements

`set.match.eg-tower`: the tower of the sets of subsets, and what decides.
-/

namespace Arche.Lessons.Next.N8Sizes.Tower

open Cardinal

universe u

/-- The floors: the whole numbers, then always the set of all subsets of the floor below. -/
def Floor : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (Floor n)

/-- The tower is the disjoint union of its floors. -/
abbrev Whole : Type := Σ n, Floor n

/-- No floor is as large as the next one. -/
theorem floor_lt (n : ℕ) : #(Floor n) < #(Floor (n + 1)) := by
  change #(Floor n) < #(Set (Floor n))
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

theorem floor_le (n : ℕ) : #(Floor n) ≤ #Whole :=
  Cardinal.mk_le_of_injective (f := fun x : Floor n => (⟨n, x⟩ : Whole)) sigma_mk_injective

/-- The tower is larger than the line, because it contains the second floor. -/
theorem line_lt : #ℝ < #Whole := by
  have h : #ℝ = #(Floor 1) := by
    change #ℝ = #(Set ℕ)
    rw [Cardinal.mk_real, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rw [h]
  exact (floor_lt 1).trans_le (floor_le 2)

/-- An element of the product of the floors `1, 2, 3, …` is a sequence of elements of the tower. -/
theorem product_le : #(∀ n, Floor (n + 1)) ≤ #(ℕ → Whole) := by
  refine Cardinal.mk_le_of_injective (f := fun y n => (⟨n + 1, y n⟩ : Whole)) ?_
  intro y z h
  funext n
  exact sigma_mk_injective (congrFun h n)

/-- The claim: König's inequality for the parts `X_n` and the partners `X_{n+1}`. -/
theorem tower_lt : #Whole < #(ℕ → Whole) :=
  (InfiniteSets.KonigSum.konig (Y := fun n => Floor (n + 1)) floor_lt).trans_le product_le

/-- What decides: a union of countably many sets that are smaller than `X` has fewer elements than
sequences. Every part has the partner `X` itself. -/
theorem more_sequences {X : Type u} (P : ℕ → Set X) (small : ∀ n, #(P n) < #X)
    (cover : ⋃ n, P n = Set.univ) : #X < #(ℕ → X) := by
  have onto : Function.Surjective fun p : Σ n, P n => (p.2 : X) := by
    intro x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (cover ▸ Set.mem_univ x)
    exact ⟨⟨n, x, hn⟩, rfl⟩
  have parts : (Σ n, P n) ≃ Σ i : ULift.{u} ℕ, P i.down :=
    (Equiv.sigmaCongrLeft' Equiv.ulift.symm)
  calc #X ≤ #(Σ n, P n) := Cardinal.mk_le_of_surjective onto
    _ = #(Σ i : ULift.{u} ℕ, P i.down) := Cardinal.mk_congr parts
    _ < #(ULift.{u} ℕ → X) :=
        InfiniteSets.KonigSum.konig (Y := fun _ => X) fun i : ULift.{u} ℕ => small i.down
    _ = #(ℕ → X) := Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift (Equiv.refl X))

/-- The tower is such a union: its floors are smaller than the tower. -/
theorem tower_is_union : ∃ P : ℕ → Set Whole, (∀ n, #(P n) < #Whole) ∧ ⋃ n, P n = Set.univ := by
  refine ⟨fun n => Set.range fun x : Floor n => (⟨n, x⟩ : Whole), fun n => ?_, ?_⟩
  · exact Cardinal.mk_range_le.trans_lt ((floor_lt n).trans_le (floor_le (n + 1)))
  · ext ⟨n, x⟩
    simp

/-- The line has as many sequences as points. -/
theorem line_sequences : #(ℕ → ℝ) = #ℝ := by
  simp [Cardinal.mk_real, Cardinal.continuum_power_aleph0]

/-- For the whole numbers there are more sequences than elements. -/
theorem nat_sequences : #ℕ < #(ℕ → ℕ) := by
  simp [Cardinal.aleph0_lt_continuum]

/-- `set.match.eg-tower`. The set of sequences has the size of the set for the line and is larger for
the whole numbers. The tower is larger than the line and has more sequences than elements. This holds
for every set that is a union of countably many smaller sets; the tower is one, the line is not. -/
theorem tower :
    (#(ℕ → ℝ) = #ℝ ∧ #ℕ < #(ℕ → ℕ)) ∧
    ((∀ n, #(Floor n) < #(Floor (n + 1))) ∧ #ℝ < #Whole ∧ #Whole < #(ℕ → Whole)) ∧
    (∀ (X : Type u) (P : ℕ → Set X), (∀ n, #(P n) < #X) → ⋃ n, P n = Set.univ → #X < #(ℕ → X)) ∧
    (∃ P : ℕ → Set Whole, (∀ n, #(P n) < #Whole) ∧ ⋃ n, P n = Set.univ) ∧
    ¬ ∃ P : ℕ → Set ℝ, (∀ n, #(P n) < #ℝ) ∧ ⋃ n, P n = Set.univ := by
  refine ⟨⟨line_sequences, nat_sequences⟩, ⟨floor_lt, line_lt, tower_lt⟩,
    fun _ => more_sequences, tower_is_union, ?_⟩
  rintro ⟨P, small, cover⟩
  exact (more_sequences P small cover).ne line_sequences.symm

end Arche.Lessons.Next.N8Sizes.Tower
