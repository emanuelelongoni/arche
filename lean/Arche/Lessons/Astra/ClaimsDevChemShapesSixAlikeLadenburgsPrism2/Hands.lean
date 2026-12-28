import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesSixAlikeLadenburgsPrism2.Hands
open Matrix

abbrev Axis := Fin 3
abbrev Point := Axis → ℝ
abbrev Corner := Axis × Bool
abbrev Town := Fin 6

/-- A symmetry reversing orientation that fixes every place given a distinct label. -/
def Mirror {ι : Type} (p : ι → Point) (marked : ι → Prop) : Prop :=
  ∃ (A : Matrix Axis Axis ℝ) (σ : Equiv.Perm ι),
    Aᵀ * A = 1 ∧ A.det = -1 ∧ (∀ i, A *ᵥ p i = p (σ i)) ∧ ∀ i, marked i → σ i = i

noncomputable def refl (k : Axis) : Matrix Axis Axis ℝ :=
  diagonal fun i => if i = k then -1 else 1

private lemma reflect (k : Axis) : (refl k)ᵀ * refl k = 1 ∧ (refl k).det = -1 := by
  constructor
  · rw [refl, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split <;> norm_num
  · rw [refl, det_diagonal, Fin.prod_univ_three]
    fin_cases k <;> norm_num

private lemma plane (p : Town → Point) (hp : ∀ i, p i 2 = 0) : Mirror p (fun _ => True) := by
  refine ⟨refl 2, Equiv.refl _, (reflect 2).1, (reflect 2).2, ?_, fun _ _ => rfl⟩
  intro i
  ext j
  rw [refl, mulVec_diagonal]
  by_cases h : j = 2 <;> simp [h, hp]

/-- A regular octahedron in coordinates, with arbitrary circumradius.
The two signs of a given axis give opposite corners. -/
noncomputable def oct (r : ℝ) (c : Corner) : Point :=
  fun i => if i = c.1 then (if c.2 then r else -r) else 0

def flip (k : Axis) (c : Corner) : Corner := (c.1, if c.1 = k then !c.2 else c.2)

private lemma adjacent (r : ℝ) (a b : Corner) (h : a.1 ≠ b.1) :
    Mirror (oct r) (fun c => c = a ∨ c = b) := by
  have spare : ∀ i j : Axis, i ≠ j → ∃ k : Axis, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,ha,hb⟩ := spare _ _ h
  have hi : Function.Involutive (flip k) := by
    rintro ⟨i,s⟩
    by_cases e : i = k <;> simp [flip, e]
  refine ⟨refl k, ⟨flip k, flip k, hi, hi⟩, (reflect k).1, (reflect k).2, ?_, ?_⟩
  · intro c
    change refl k *ᵥ oct r c = oct r (flip k c)
    ext i
    rw [refl, mulVec_diagonal]
    by_cases e : i = c.1
    · subst i
      by_cases d : c.1 = k <;> cases t : c.2 <;> simp [oct, flip, d, t]
    · simp [oct, flip, e]
  · intro c hc
    change flip k c = c
    rcases hc with rfl|rfl
    · simp [flip,ha]
    · simp [flip,hb]

/-- Use the full prism action and its proper subgroup from
chem.shapes.six-alike (a,b), subtracting one from each place number. -/
abbrev Motion := Town × Bool
def act (m : Motion) (i : Town) := if m.2 then m.1 - i else m.1 + i
abbrev proper (m : Motion) : Prop := m.1.val % 2 = (if m.2 then 1 else 0 : ℕ)

/-- A and B mark disjoint sets. All other places carry hydrogen. -/
def handed (A B : Finset Town) : Prop :=
  ∀ m, A.image (act m) = A → B.image (act m) = B → proper m

/-- All five options. The plane reflection fixes even individually marked
places, and the octahedral reflection fixes the two named neighbours.
Even indices are upper corners, and adding three goes to the other level. -/
theorem hands :
    (∀ p : Town → Point, (∀ i, p i 2 = 0) → Mirror p (fun _ => True)) ∧
    (∀ i : Town, ¬ handed {i} {i+3}) ∧
    (∀ i j : Town, i ≠ j → i.val % 2 = 0 → j.val % 2 = 0 → handed {i} {j}) ∧
    (∀ r : ℝ, 0 < r → ∀ a b : Corner, a.1 ≠ b.1 → Mirror (oct r) (fun c => c = a ∨ c = b)) ∧
    (∀ i j : Town, i ≠ j → i.val % 2 = 0 → j.val % 2 = 0 → handed {i,j} {i+3}) := by
  refine ⟨plane, ?_, ?_, fun r _ => adjacent r, ?_⟩ <;> unfold handed <;> decide +kernel

end Arche.Lessons.Astra.ClaimsDevChemShapesSixAlikeLadenburgsPrism2.Hands
