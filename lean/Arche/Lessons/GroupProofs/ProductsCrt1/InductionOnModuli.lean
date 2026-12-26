import Arche.Lessons.GroupProofs.ProductsCrt1.Shared
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.InductionOnModuli

open Shared

/-- Theorem 1, (1) implies (2), in the language of congruences: for coprime moduli two congruences
amount to one congruence modulo the product. -/
theorem two_moduli {m n : ℕ} (co : m.Coprime n) (a b : ℤ) :
    ∃ x : ℤ, ∀ y : ℤ, (y ≡ a [ZMOD (m : ℤ)] ∧ y ≡ b [ZMOD (n : ℤ)]) ↔
      y ≡ x [ZMOD ((m * n : ℕ) : ℤ)] := by
  let θ := ZMod.chineseRemainder co
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (θ.symm ((a : ZMod m), (b : ZMod n)))
  have hθ (y : ℤ) : θ (y : ZMod (m * n)) = ((y : ZMod m), (y : ZMod n)) := by
    rw [map_intCast]; rfl
  refine ⟨x, fun y => ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff,
    ← ZMod.intCast_eq_intCast_iff, hx, RingEquiv.eq_symm_apply, hθ, Prod.mk.injEq]

/-- Part (b), by induction on the number of moduli: the first `r` congruences are one congruence
modulo their product, which is then combined with the last. -/
theorem solvable_by_induction (r : ℕ) (m : Fin (r + 1) → ℕ)
    (co : Pairwise fun i j => (m i).Coprime (m j)) : SolvableInOneClass m := by
  induction r with
  | zero =>
    intro a
    refine ⟨a 0, fun y => ?_⟩
    rw [Fin.prod_univ_one]
    exact ⟨fun h => h 0, fun h i => by
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      exact h⟩
  | succ r ih =>
    intro a
    obtain ⟨x', hx'⟩ := ih (fun i => m i.castSucc)
      (fun i j ne => co fun h => ne (Fin.castSucc_injective _ h)) (fun i => a i.castSucc)
    have coLast : (∏ i : Fin (r + 1), m i.castSucc).Coprime (m (Fin.last (r + 1))) :=
      Nat.Coprime.prod_left fun i _ => co (Fin.castSucc_lt_last i).ne
    obtain ⟨x, hx⟩ := two_moduli coLast x' (a (Fin.last (r + 1)))
    refine ⟨x, fun y => ?_⟩
    rw [Fin.prod_univ_castSucc, ← hx y, ← hx' y]
    exact Fin.forall_fin_succ'

/-- Certifies `grp.products.crt-congruences.proof-induction-on-moduli`: for `r ≥ 1` pairwise coprime
moduli the reduction map is an isomorphism, and every system of congruences has a solution, unique
modulo the product. -/
theorem crt_by_induction (r : ℕ) (hr : 1 ≤ r) (m : Fin r → ℕ)
    (co : Pairwise fun i j => (m i).Coprime (m j)) :
    ReductionIsIso m ∧ SolvableInOneClass m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  have h := solvable_by_induction r m co
  exact ⟨reductionIsIso_of_solvable m h, h⟩

end Arche.Lessons.GroupProofs.ProductsCrt1.InductionOnModuli
