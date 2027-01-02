import Arche.Lessons.Next.N1Cancel.Addition

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim5

/-!
Rings with a squarefree number of elements.
-/

open Arche.Lessons.Next.N1Cancel

/-- Let `n ≥ 1` be squarefree. Every ring with exactly `n` elements, not assumed commutative, is
isomorphic to `ℤ/n`, by the map that sends the class of `k` to `k 1`; so it is commutative. The numbers
`6`, `10` and `30` are squarefree. -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n → Squarefree n → ∀ (R : Type*) [Ring R], Nat.card R = n →
      (∃ f : ZMod n ≃+* R, ∀ k : ℤ, f (k : ZMod n) = k • (1 : R)) ∧ ∀ x y : R, x * y = y * x) ∧
    Squarefree 6 ∧ Squarefree 10 ∧ Squarefree 30 := by
  have h30 : Squarefree 30 := Nat.squarefree_iff_prime_squarefree.mpr fun q hq h =>
    Addition.squarefree.{0}.2.2 q hq (by rwa [pow_two])
  refine ⟨fun n hn hsq R _ hR => ?_, h30.squarefree_of_dvd (by norm_num),
    h30.squarefree_of_dvd (by norm_num), h30⟩
  · obtain ⟨⟨f, hf⟩, hc⟩ := Addition.squarefree.1 n hn (fun q hq h =>
      Nat.squarefree_iff_prime_squarefree.mp hsq q hq (by rwa [← pow_two])) R hR
    exact ⟨⟨f, fun k => by rw [hf, zsmul_one]⟩, hc⟩

end Arche.Developments.TheHalfTurn.Claim5
