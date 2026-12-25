import Arche.Lessons.Permutations.AutOfSn
import Arche.Lessons.Permutations.ProductsOfInvolutions

/-!
The automorphisms of the symmetric groups in degrees other than 6: the class of transpositions is
recognised by the orders of the products of two of its elements. No class is counted.
-/

namespace Arche.Lessons.Permutations.AutByOrdersOfProducts

open Equiv Equiv.Perm AutOfSn ProductsOfInvolutions

/-- A class `T_k` is carried onto the class of the image of any of its elements, and these are
elements of order 2. So the image of the transpositions is some `T_k`. -/
theorem imageIsSomeClass {n : ℕ} (hn : 2 ≤ n) (phi : MulAut (Perm (Fin n))) :
    ∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧ phi '' T n 1 = T n k := by
  have hx : swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∈ T n 1 :=
    mem_T_one.mpr ⟨_, _, fun h => by simpa using congrArg Fin.val h, rfl⟩
  generalize swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ = x at hx
  have cls : ∀ {k} {g : Perm (Fin n)}, g ∈ T n k → {y | IsConj g y} = T n k := by
    intro k g hg
    ext y
    rw [Set.mem_ofPred_eq, isConj_iff_cycleType_eq, show g.cycleType = _ from hg]
    exact eq_comm
  obtain ⟨image, ord, -⟩ := transportClass phi x
  obtain ⟨k, hk, fit, shape⟩ :=
    (primeOrderCycleType n 2 Nat.prime_two (phi x)).mp (ord.trans (mem_T_one.mp hx).orderOf)
  exact ⟨k, hk, fit, by rw [← cls hx, image, cls shape]⟩

/-- An automorphism keeps the orders of the products of two elements of a set. -/
theorem ordersOfImage {n k l : ℕ} (phi : MulAut (Perm (Fin n))) (h : phi '' T n k = T n l) :
    orders n l = orders n k := by
  ext q
  constructor
  · rintro ⟨x', hx, y', hy, hq⟩
    rw [← h] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x, hx, y, hy, by rw [← hq, ← map_mul, phi.orderOf_eq]⟩
  · rintro ⟨x, hx, y, hy, hq⟩
    exact ⟨phi x, h ▸ ⟨x, hx, rfl⟩, phi y, h ▸ ⟨y, hy, rfl⟩, by
      rw [← map_mul, phi.orderOf_eq, hq]⟩

/-- Step 2: for `n ≥ 3` and `n ≠ 6` every automorphism carries the class of transpositions onto
itself. -/
theorem transpositionsKept {n : ℕ} (hn : 3 ≤ n) (h6 : n ≠ 6) (phi : MulAut (Perm (Fin n))) :
    phi '' T n 1 = T n 1 := by
  obtain ⟨k, hk, fit, image⟩ := imageIsSomeClass (by omega) phi
  have same := ordersOfImage phi image
  obtain ⟨⟨a, a3⟩, b, c4, -, -⟩ := productsOfTwoConjugateInvolutions n (by omega)
  -- the order 3 occurs
  have three : 3 ∈ orders n k := same ▸ a3.mpr hn
  -- no order is larger than 3
  have small : ∀ q ∈ orders n k, q ≤ 3 := by
    rw [same]
    rintro q ⟨x, hx, y, hy, rfl⟩
    rcases a x hx y hy with g | g | g <;> omega
  suffices k = 1 by rw [image, this]
  by_contra ne
  by_cases h4 : n = 4 ∧ k = 2
  · -- in `T_2` in degree 4 the order 3 does not occur
    obtain ⟨rfl, rfl⟩ := h4
    rw [c4 rfl] at three
    simp at three
  · obtain ⟨x, hx, y, hy, long⟩ := b k (by omega) fit h4 fun h => h6 h.1
    have := small _ ⟨x, hx, y, hy, rfl⟩
    omega

/-- grp.permutations.aut-of-sn, all three parts, by
grp.permutations.aut-of-sn.proof-transpositions-by-orders-of-products. -/
theorem byOrdersOfProducts (n : ℕ) (hn : n ≠ 6) :
    Function.Surjective (MulAut.conj : Perm (Fin n) →* _) ∧ conjugationConclusions n := by
  have onto : Function.Surjective (MulAut.conj : Perm (Fin n) →* _) := by
    intro phi
    -- Step 1
    by_cases small : n < 3
    · exact ⟨1, (smallDegreeIdentity small phi).symm⟩
    -- Step 2
    have kept := transpositionsKept (by omega) hn phi
    -- Step 3
    obtain ⟨σ, hσ, -⟩ := starOfTranspositions n phi fun τ hτ =>
      mem_T_one.mp (kept ▸ ⟨τ, mem_T_one.mpr hτ, rfl⟩)
    exact ⟨σ, MulEquiv.ext fun x => (hσ x).symm⟩
  -- Step 4
  exact ⟨onto, conjugationIsomorphism n onto⟩

end Arche.Lessons.Permutations.AutByOrdersOfProducts
