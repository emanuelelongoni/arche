import Arche.Lessons.Singular.Chains

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Point
open Arche.Lessons.Singular.Chains
noncomputable section

/-- Index by number of vertices, including the empty simplex. -/
def c (k : ℕ) : C(Δ k,Unit) →₀ ℤ :=
  Finsupp.single (ContinuousMap.const _ ()) 1

def coefficient (n : ℕ) := ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val

theorem formula (n : ℕ) :
    bd ℤ Unit n (c (n+1)) = coefficient n • c n ∧
    coefficient n = if Even n then 1 else 0 := by
  constructor
  · have same (i : Fin (n+1)) : (Finsupp.single
        ((ContinuousMap.const (Δ (n+1)) ()).comp (face i)) (1:ℤ)) = c n := rfl
    unfold c
    rw [bd_single]
    simp only [same, ← Finset.sum_smul]
    rfl
  · unfold coefficient
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ)^i),neg_one_geom_sum]
    by_cases h : Even n <;> simp [Nat.even_add_one,h]

theorem answers :
    (∀ n, bd ℤ Unit n (c (n+1)) = coefficient n • c n) ∧
    coefficient 2 = 1 ∧ coefficient 3 = 0 ∧ coefficient 4 = 1 := by
  exact ⟨fun n => (formula n).1, by decide, by decide, by decide⟩

end
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Point
