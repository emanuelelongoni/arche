import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HatsInALine.Claim4

/-!
Certificate for the claim `m4` of `dev.set.maps.choice.hats-in-a-line`: on a union "`x` and `y` lie
in the same set" need not be an equivalence relation. The example is `{1, 2}` and `{2, 3}`.
-/

universe u v

/-- The two sets `{1, 2}` and `{2, 3}`. -/
def pair : Fin 2 → Set ℕ := ![{1, 2}, {2, 3}]

theorem mem_pair (x : ℕ) (i : Fin 2) : x ∈ pair i ↔ (i = 0 ∧ (x = 1 ∨ x = 2)) ∨
    (i = 1 ∧ (x = 2 ∨ x = 3)) := by
  fin_cases i <;> simp [pair]

theorem union_pair : ⋃ i, pair i = {1, 2, 3} := by
  ext x
  simp only [Set.mem_iUnion, mem_pair, Fin.exists_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  simp
  omega

/-- `1` and `2` lie in a common set, `2` and `3` do, and `1` and `3` do not. -/
theorem steps : (∃ i, 1 ∈ pair i ∧ 2 ∈ pair i) ∧ (∃ i, 2 ∈ pair i ∧ 3 ∈ pair i) ∧
    ¬ ∃ i, 1 ∈ pair i ∧ 3 ∈ pair i := by
  simp [mem_pair]

/-- So the relation on the union is not transitive. -/
theorem not_equivalence :
    ¬ Equivalence fun x y : (⋃ i, pair i : Set ℕ) => ∃ i, (x : ℕ) ∈ pair i ∧ (y : ℕ) ∈ pair i := by
  intro h
  obtain ⟨h12, h23, h13⟩ := steps
  have mem : ∀ x : ℕ, x = 1 ∨ x = 2 ∨ x = 3 → x ∈ ⋃ i, pair i := fun x hx => by
    rw [union_pair]
    exact hx
  exact h13 (h.trans (x := ⟨1, mem 1 (by simp)⟩) (y := ⟨2, mem 2 (by simp)⟩)
    (z := ⟨3, mem 3 (by simp)⟩) h12 h23)

/-- The claim `m4`. -/
theorem certificate :
    -- two non-empty subsets that cover a set, and the relation is not an equivalence relation
    (∃ (X : Type) (A : Fin 2 → Set X), (∀ i, (A i).Nonempty) ∧ ⋃ i, A i = Set.univ ∧
      ¬ Equivalence fun x y : X => ∃ i, x ∈ A i ∧ y ∈ A i) ∧
    -- the example `{1, 2}` and `{2, 3}`, with the union `{1, 2, 3}`
    (∃ A : Fin 2 → Set ℕ, A 0 = {1, 2} ∧ A 1 = {2, 3} ∧ ⋃ i, A i = {1, 2, 3} ∧
      ((∃ i, 1 ∈ A i ∧ 2 ∈ A i) ∧ (∃ i, 2 ∈ A i ∧ 3 ∈ A i) ∧ ¬ ∃ i, 1 ∈ A i ∧ 3 ∈ A i) ∧
      ¬ Equivalence fun x y : (⋃ i, A i : Set ℕ) => ∃ i, (x : ℕ) ∈ A i ∧ (y : ℕ) ∈ A i) ∧
    -- side by side, "the same index" is an equivalence relation for every family
    ∀ (I : Type u) (X : Type v) (A : I → Set X),
      Equivalence fun p q : (Σ i, A i) => p.1 = q.1 := by
  refine ⟨⟨(⋃ i, pair i : Set ℕ), fun i => {x | (x : ℕ) ∈ pair i}, fun i => ?_, ?_,
    not_equivalence⟩, ⟨pair, rfl, rfl, union_pair, steps, not_equivalence⟩,
    fun I X A => ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩
  · -- the number `2` lies in both sets
    have h : 2 ∈ pair i := by
      rw [mem_pair]
      omega
    exact ⟨⟨2, Set.mem_iUnion.2 ⟨i, h⟩⟩, h⟩
  · ext ⟨x, hx⟩
    simpa using hx

end Arche.Developments.HatsInALine.Claim4
