import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic

/-! # There is no sign on an infinite set

Certificate for `grp.renaming.no-sign.proof`. -/

namespace Arche.Lessons.Next.N2Renaming.NoSign

open Equiv Equiv.Perm

/-- `a` on the indices: it exchanges `2k` and `2k + 1` for all `k ≥ 0`. -/
def a : Perm ℤ where
  toFun i := if 0 ≤ i then (if i % 2 = 0 then i + 1 else i - 1) else i
  invFun i := if 0 ≤ i then (if i % 2 = 0 then i + 1 else i - 1) else i
  left_inv i := by grind
  right_inv i := by grind

theorem a_apply (i : ℤ) : a i = if 0 ≤ i then (if i % 2 = 0 then i + 1 else i - 1) else i := rfl

/-- `s` on the indices: it moves every index on by two. -/
def s : Perm ℤ := Equiv.addRight 2

theorem a_inv : a⁻¹ = a := rfl

/-- `s a s⁻¹` exchanges `2k` and `2k + 1` for all `k ≥ 1`. -/
theorem conj_apply (i : ℤ) : (s * a * s⁻¹) i =
    if 2 ≤ i then (if i % 2 = 0 then i + 1 else i - 1) else i := by
  have : (s * a * s⁻¹) i = a (i - 2) + 2 := rfl
  rw [this, a_apply]
  grind

/-- The exchange of `0` and `1` is `a (s a s⁻¹)`. -/
theorem exchange : swap (0 : ℤ) 1 = a * (s * a * s⁻¹) := by
  ext i
  rw [mul_apply, conj_apply, a_apply, swap_apply_def]
  grind

/-- Different points `x k`, for all integers `k`, with `x 0 = p` and `x 1 = q`. -/
theorem points {X : Type*} [Infinite X] {p q : X} (pq : p ≠ q) :
    ∃ x : ℤ ↪ X, x 0 = p ∧ x 1 = q := by
  classical
  let e : ℤ ↪ X := Equiv.intEquivNat.toEmbedding.trans (Infinite.natEmbedding X)
  let f := swap (e 0) p
  have f0 : f (e 0) = p := swap_apply_left _ _
  have f1 : p ≠ f (e 1) := by rw [← f0, f.injective.ne_iff, e.injective.ne_iff]; decide
  refine ⟨e.trans (swap (f (e 1)) q * f).toEmbedding, ?_, ?_⟩
  · change swap (f (e 1)) q (f (e 0)) = p
    rw [f0, swap_apply_of_ne_of_ne f1 pq]
  · exact swap_apply_left _ _

/-- Step 1: the exchange of `p` and `q` is a commutator, so it goes to `1`. -/
theorem swap_to_one {X B : Type*} [Infinite X] [DecidableEq X] [CommGroup B] (φ : Perm X →* B)
    {p q : X} (pq : p ≠ q) : φ (swap p q) = 1 := by
  obtain ⟨x, x0, x1⟩ := points pq
  let lift := viaEmbeddingHom x
  have lifted : swap p q = lift (swap 0 1) := by
    ext z
    change _ = (swap (0 : ℤ) 1).viaEmbedding x z
    by_cases hz : z ∈ Set.range x
    · obtain ⟨i, rfl⟩ := hz
      rw [viaEmbedding_apply, ← x0, ← x1, x.injective.swap_apply]
    · rw [viaEmbedding_apply_of_notMem _ _ _ hz, swap_apply_of_ne_of_ne]
      · exact fun e => hz ⟨0, by rw [x0, e]⟩
      · exact fun e => hz ⟨1, by rw [x1, e]⟩
  have commutator : swap p q = lift a * lift s * (lift a)⁻¹ * (lift s)⁻¹ := by
    rw [lifted, exchange, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, a_inv]
    simp only [mul_assoc]
  rw [commutator]
  simp only [map_mul, map_inv]
  rw [mul_comm (φ (lift a)), mul_inv_cancel_right, mul_inv_cancel]

/-- `grp.renaming.no-sign.proof`: a homomorphism from `Sym(X)` to a commutative group sends every
permutation that moves only finitely many points to `1`; so there is no sign. -/
theorem no_sign {X : Type*} [Infinite X] [DecidableEq X] :
    (∀ (B : Type*) [CommGroup B] (φ : Perm X →* B) (σ : Perm X), {x | σ x ≠ x}.Finite → φ σ = 1) ∧
    ¬ ∃ φ : Perm X →* ℤˣ, ∀ p q : X, p ≠ q → φ (swap p q) = -1 := by
  constructor
  · -- Step 2: such a permutation is a product of exchanges
    intro B _ φ σ finite
    have mem : σ ∈ Subgroup.closure {τ : Perm X | τ.IsSwap} := mem_closure_isSwap'.2 finite
    have le : Subgroup.closure {τ : Perm X | τ.IsSwap} ≤ φ.ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, q, pq, rfl⟩
      exact swap_to_one φ pq
    exact le mem
  · rintro ⟨φ, h⟩
    obtain ⟨p, q, pq⟩ := exists_pair_ne X
    exact absurd ((h p q pq).symm.trans (swap_to_one φ pq)) (by decide)

end Arche.Lessons.Next.N2Renaming.NoSign
