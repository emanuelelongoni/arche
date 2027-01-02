import Arche.Lessons.TableauxAndPaths.Paths

namespace Arche.Lessons.Astra.ClaimsDeterminant1.Families
open Arche.Lessons.TableauxAndPaths.Paths Equiv
open scoped Classical

/-- Give every edge weight one in the signed disjoint-path expansion. -/
theorem certificate {V E : Type*} [Fintype V] [Finite E] {n : ℕ}
    (G : Graph V E) (ac : Acyclic G) (A B : Fin n → V) :
    (Matrix.of fun i j => ((paths ac (A i) (B j)).card : ℤ)).det =
      ∑ σ : Perm (Fin n),
        ∑ p ∈ Fintype.piFinset (fun i => paths ac (A i) (B (σ i))) with Apart G A p,
          (Perm.sign σ : ℤ) := by
  have one (p : List E) : weight (fun _ => (1 : ℤ)) p = 1 := by
    induction p <;> simp_all [weight]
  simpa [one, mul_comm] using det_eq_sum_apart (fun _ => (1 : ℤ)) A B ac

end Arche.Lessons.Astra.ClaimsDeterminant1.Families
