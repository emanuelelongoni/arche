import Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Decision
import Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Pair

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Periodic

open Decision Filter Topology

/-- All representatives of the selected class give the same answer.
Using j+1 also covers the wrap from residue five to residue zero. -/
theorem certificate (A : Type*) [TopologicalSpace A] :
    (∀ U : Ultrafilter ℕ+, ∀ m : ℕ, 0 < m → ∃! r : Fin m, residue m r ∈ U) ∧
    (∀ (U : Ultrafilter ℕ+) (x : ℕ+ → A) (c : A),
      (∃ S ∈ U, ∀ n ∈ S, x n = c) → Tendsto x (U : Filter ℕ+) (𝓝 c)) ∧
    (∀ a : Fin 2, ∀ b : Fin 3, ∃ U : Ultrafilter ℕ+, (U : Filter ℕ+) ≤ cofinite ∧
      residue 2 a ∈ U ∧ residue 3 b ∈ U) ∧
    ∀ (U : Ultrafilter ℕ+) (x : ℕ+ → A), (∀ n, x (n + 6) = x n) →
      ∀ r : Fin 6, residue 6 r ∈ U → ∀ j ∈ residue 6 r,
        Tendsto x (U : Filter ℕ+) (𝓝 (x j)) ∧
        Tendsto (fun n => x (n+1)) (U : Filter ℕ+) (𝓝 (x (j+1))) := by
  refine ⟨Decision.unique, along, Pair.pair, ?_⟩
  intro U x h r hr j hj
  have eq (n : ℕ+) (hn : n ∈ residue 6 r) : n.val % 6 = j.val % 6 :=
    (show n.val % 6 = r.val from hn).trans (Eq.symm hj)
  refine ⟨along U x _ ⟨_,hr,fun n hn => same x h n j (eq n hn)⟩, ?_⟩
  apply along
  refine ⟨_,hr, fun n hn => same x h (n+1) (j+1) ?_⟩
  change (n.val + 1) % 6 = (j.val + 1) % 6
  rw [Nat.add_mod, eq n hn, ← Nat.add_mod]

end Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Periodic
