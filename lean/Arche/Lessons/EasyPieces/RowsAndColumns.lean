import Mathlib

/-! Certificate of `x.grp.free.words-and-relations.15.solution`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.RowsAndColumns

variable {G : Type*} [Group G]

/-- Left multiplication by `a`. -/
def lmul (a : G) : G → G := fun x => a * x

/-- Right multiplication by `a`. -/
def rmul (a : G) : G → G := fun x => x * a

/-- (a): rows compose as the product of their labels. -/
theorem lmul_comp (a b : G) : lmul a ∘ lmul b = lmul (a * b) := by
  funext x
  exact (mul_assoc a b x).symm

/-- (a): columns compose in the opposite order. -/
theorem rmul_comp (a b : G) : rmul a ∘ rmul b = rmul (b * a) := by
  funext x
  exact mul_assoc x b a

/-- (a): every row commutes with every column. -/
theorem lmul_commute_rmul (a b : G) : lmul a ∘ rmul b = rmul b ∘ lmul a := by
  funext x
  exact (mul_assoc a x b).symm

/-- (b): a map that commutes with every column is left multiplication by its value at `e`. -/
theorem eq_lmul_of_commute_rmul (φ : G → G) (h : ∀ b : G, φ ∘ rmul b = rmul b ∘ φ) :
    φ = lmul (φ 1) := by
  funext x
  simpa [lmul, rmul] using congrFun (h x) 1

/-- Every result of the solution: the three identities of (a), and the characterisation (b).
Remarks on the multiplication table and the citation of the rows test are out of scope. -/
theorem main :
    (∀ {G : Type*} [Group G] (a b : G),
        ((fun x : G => a * x) ∘ (fun x : G => b * x) = fun x : G => (a * b) * x) ∧
        ((fun x : G => x * a) ∘ (fun x : G => x * b) = fun x : G => x * (b * a)) ∧
        ((fun x : G => a * x) ∘ (fun x : G => x * b) =
          (fun x : G => x * b) ∘ (fun x : G => a * x))) ∧
    (∀ {G : Type*} [Group G] (φ : G → G),
        (∀ b : G, φ ∘ (fun x : G => x * b) = (fun x : G => x * b) ∘ φ) →
        φ = fun x : G => φ 1 * x) := by
  refine ⟨?_, ?_⟩
  · intro G _ a b
    exact ⟨lmul_comp a b, rmul_comp a b, lmul_commute_rmul a b⟩
  · intro G _ φ h
    exact eq_lmul_of_commute_rmul φ h

end Arche.Lessons.EasyPieces.RowsAndColumns
