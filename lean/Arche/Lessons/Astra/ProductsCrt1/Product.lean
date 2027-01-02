import Arche.Lessons.Products.ChineseRemainder
import Arche.Lessons.Astra.ProductsCrt1.Shared

namespace Arche.Lessons.Astra.ProductsCrt1.Product
open Arche.Lessons.Products.ChineseRemainder
open Arche.Lessons.Astra.ProductsCrt1.Shared

/-- Use the shared-prime deletion and the coprime induction in ChineseRemainder.
The common multiples may also be negative. -/
theorem criterion {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    (∀ z : ℤ, (↑(Finset.univ.lcm n) : ℤ) ∣ z ↔ ∀ i, (n i : ℤ) ∣ z) ∧
    (Finset.univ.lcm n = ∏ i, n i ↔ Pairwise (fun i j => Nat.Coprime (n i) (n j))) := by
  constructor
  · intro z
    simpa only [Int.natCast_dvd, Finset.mem_univ, forall_true_left] using finiteLcmDividesExactlyCommonMultiples Finset.univ n z.natAbs
  · simpa [Set.Pairwise, Pairwise] using finiteLcmEqProductIffPairwiseCoprime Finset.univ n (fun i _ => hn i)

/-- Exercise 6, referenced in the last sentence of Theorem 4. -/
theorem infiniteFactor {ι : Type*} (A : ι → Type*) [∀ i, AddGroup (A i)]
    [∀ i, IsAddCyclic (A i)] (i : ι) [Infinite (A i)] :
    IsAddCyclic (∀ j, A j) ↔ ∀ j, j ≠ i → Subsingleton (A j) :=
  crtEx06CyclicIffOtherFactorsTrivial A i

universe u

theorem inductionRoute (m : ℕ) :
    (∀ (G : Fin m → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)], Classification G) ∧
    (∀ n : Fin m → ℕ, (∀ i, 0 < n i) → Special n) := by
  constructor
  · intro G _ _
    exact classify G (finiteCyclicProductByLastFactorInduction m G)
  · intro n hn
    let (i : Fin m) : NeZero (n i) := ⟨(hn i).ne'⟩
    exact specialize n (classify _ (finiteCyclicProductByLastFactorInduction m (fun i => C (n i))))

theorem orders (m : ℕ) :
    (∀ (G : Fin m → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)], Classification G) ∧
    (∀ n : Fin m → ℕ, (∀ i, 0 < n i) → Special n) := by
  constructor
  · intro G _ _
    exact classify G (finiteCyclicProductByOrders G)
  · intro n hn
    let (i : Fin m) : NeZero (n i) := ⟨(hn i).ne'⟩
    exact specialize n (classify _ (finiteCyclicProductByOrders (fun i => C (n i))))

end Arche.Lessons.Astra.ProductsCrt1.Product
