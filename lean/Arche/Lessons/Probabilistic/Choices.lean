import Arche.Lessons.FiniteChance.LocalLemma
import Arche.Lessons.Probabilistic.Shared

/-! The local lemma for independent uniform choices, when each event depends only on some of the
choices. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Choices
open Arche.Lessons.FiniteChance Arche.Lessons.FiniteChance.LocalLemma

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- The probability of an event for independent uniform choices. -/
def chance (A : (∀ i, V i) → Prop) : ℝ := (univ.filter A).card / Fintype.card (∀ i, V i)

/-- The event `A` depends only on the choices in `S`. -/
def UsesOnly (A : (∀ i, V i) → Prop) (S : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (A x ↔ A y)

/-- One coordinate has a given value with the probability `1 / |V a|`. -/
lemma chance_value (a : I) (u : V a) :
    chance (fun x : ∀ i, V i => x a = u) = 1 / Fintype.card (V a) := by
  have e : (univ.filter fun x : ∀ i, V i => x a = u) =
      Fintype.piFinset (Function.update (fun i => (univ : Finset (V i))) a {u}) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i => ?_, fun h => by simpa using h a⟩
    by_cases hi : i = a
    · subst hi; simp [h]
    · simp [hi]
  have n0 (i) : (Fintype.card (V i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have c : (univ.filter fun x : ∀ i, V i => x a = u).card * Fintype.card (V a) =
      Fintype.card (∀ i, V i) := by
    rw [e, Fintype.card_piFinset, Fintype.card_pi, ← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase univ (fun i => Fintype.card (V i)) (mem_univ a), mul_right_comm]
    simp only [Function.update_self, card_singleton, one_mul]
    congr 1
    exact prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi]
  have m0 : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chance, div_eq_div_iff m0 (n0 a), one_mul]
  exact_mod_cast c

/-- Events that depend on disjoint sets of choices are independent. -/
lemma chance_and (A B : (∀ i, V i) → Prop) (S T : Finset I) (hA : UsesOnly A S)
    (hB : UsesOnly B T) (h : Disjoint S T) :
    chance (fun x => A x ∧ B x) = chance A * chance B := by
  have c := Shared.independentCount A B S hA fun x y e =>
    hB x y fun i hi => e i (disjoint_right.mp h hi)
  have m0 : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have c' : ((univ.filter fun x => A x ∧ B x).card : ℝ) * Fintype.card (∀ i, V i) =
      (univ.filter A).card * (univ.filter B).card := by exact_mod_cast c
  unfold chance
  field_simp
  convert c'

lemma mass_uniform (E : Finset (∀ i, V i)) :
    mass (Space.uniform (∀ i, V i)) E = E.card / Fintype.card (∀ i, V i) := by
  simp [mass, Space.uniform, div_eq_mul_inv]

/-- If the choices on which `A j` depends are disjoint from those of all `A j'` with
`j' ∉ D j`, then `A j` is independent of the events formed from them, and the local lemma gives
a choice that avoids all events. -/
theorem avoidAll {J : Type*} [Fintype J] (A : J → (∀ i, V i) → Prop) (S : J → Finset I)
    (hA : ∀ j, UsesOnly (A j) (S j)) (D : J → Finset J)
    (hD : ∀ j j', j' ≠ j → ¬ Disjoint (S j) (S j') → j' ∈ D j) (d : ℕ) (p : ℝ)
    (degree : ∀ j, (D j).card ≤ d) (small : ∀ j, chance (A j) ≤ p)
    (hp : Real.exp 1 * p * (d + 1) ≤ 1) : ∃ x, ∀ j, ¬ A j x := by
  have n0 : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := localLemma (Space.uniform (∀ i, V i)) (fun j => univ.filter (A j)) D d p degree
    (fun j => (mass_uniform _).trans_le (small j)) (fun j T hj hT => ?_) hp
  · obtain ⟨x, hx⟩ : (avoid (fun j => univ.filter (A j)) univ).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at h
      simp [mass] at h
    simp only [avoid, mem_filter, mem_univ, true_and] at hx
    exact ⟨x, fun j => hx j trivial⟩
  · have c := @Shared.independentCount I _ _ V _ (A j) (fun x => ∀ j' ∈ T, ¬ A j' x)
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) (S j) (hA j) ?_
    · have e : univ.filter (A j) ∩ avoid (fun j => univ.filter (A j)) T =
          univ.filter fun x => A j x ∧ ∀ j' ∈ T, ¬ A j' x := by ext; simp [avoid]
      have e' : avoid (fun j => univ.filter (A j)) T =
          univ.filter fun x => ∀ j' ∈ T, ¬ A j' x := by ext; simp [avoid]
      have c' : (((univ.filter (A j)) ∩ avoid (fun j => univ.filter (A j)) T).card : ℝ) *
          Fintype.card (∀ i, V i) =
            (univ.filter (A j)).card * (avoid (fun j => univ.filter (A j)) T).card := by
        rw [e, e']; exact_mod_cast (by convert c)
      refine (mass_uniform _).trans (Eq.trans ?_ (congrArg₂ _ (mass_uniform _) (mass_uniform _)).symm)
      field_simp
      convert c'
    · intro x y hxy
      refine forall₂_congr fun j' hj' => not_congr (hA j' x y fun i hi => hxy i fun hi' => ?_)
      refine disjoint_left.mp hT hj' (hD j j' ?_ (not_disjoint_iff.mpr ⟨i, hi', hi⟩))
      rintro rfl
      exact hj hj'

end Arche.Lessons.Probabilistic.Choices
