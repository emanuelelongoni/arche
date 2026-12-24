import Mathlib

namespace Arche.Lessons.TableauxAndPaths.FalseUnsigned

open Matrix
-- The two summands distinguish the source and sink layers.
abbrev V := Sum (Fin 2) (Fin 2)

def edge : V → V → Bool
  | .inl i, .inr j => i != j
  | _, _ => false

inductive Walk : V → V → Prop
  | nil (v) : Walk v v
  | cons {u v w} : edge u v → Walk v w → Walk u w

lemma sink {i v} (h : Walk (.inr i) v) : v = .inr i := by
  cases h with
  | nil => rfl
  | cons he _ => cases he

lemma direct (i j : Fin 2) : Walk (.inl i) (.inr j) ↔ i ≠ j := by
  constructor
  · intro h
    cases h with
    | @cons _ v _ he ht =>
      cases v with
      | inl => cases he
      | inr k =>
        obtain rfl := Sum.inr.inj (sink ht)
        simpa [edge] using he
  · intro h
    exact .cons (by simpa [edge] using h) (.nil _)

-- Every possible path is the single edge. Families are indexed by their ends.
def families := (Finset.univ : Finset (Fin 2 → Fin 2)).filter fun f =>
  f 0 ≠ f 1 ∧ ∀ i, edge (.inl i) (.inr (f i)) = true

def counts : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if edge (.inl i) (.inr j) then 1 else 0

-- The correction follows from the signed path formula for unit weights.
lemma identityOnly {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (familiesAt : Equiv.Perm (Fin k) → ℕ)
    (signed : M.det = ∑ σ, (Equiv.Perm.sign σ : ℤ) * (familiesAt σ : ℤ))
    (ordered : ∀ σ, familiesAt σ ≠ 0 → σ = 1) :
    M.det = ∑ σ, (familiesAt σ : ℤ) := by
  rw [signed]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : familiesAt σ = 0
  · simp [h]
  · rw [ordered σ h]
    simp

/-- comb.tableaux.false-unsigned.witness. Distinct sinks give disjoint paths. -/
theorem certificate :
    (∀ i j, Walk (.inl i) (.inr j) ↔ i ≠ j) ∧
    (∀ u v w, edge u v → edge v w → False) ∧
    families.card = 1 ∧ counts = !![0,1;1,0] ∧ counts.det = -1 := by
  have short : ∀ u v w, edge u v → edge v w → False := by
    intro u v w
    cases u <;> cases v <;> simp [edge]
  have unique : families.card = 1 := by decide
  have matrix : counts = !![0,1;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨direct, short, unique, matrix, ?_⟩
  rw [matrix, Matrix.det_fin_two]
  norm_num

end Arche.Lessons.TableauxAndPaths.FalseUnsigned
