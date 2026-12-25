import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.TheWayBack.Claim5

/-!
Certificate for the claim `m5` of `dev.set.maps.composite.the-way-back`, the problem
"A secret code". The digits are the elements of `Fin 10`, and `![a, b, ...]` lists the values at `0, 1, ...`.
-/

open Function

/-- The code of the digit `d`: the last digit of `k * d`, a product of natural numbers. -/
def code (k d : Fin 10) : Fin 10 := ⟨(k.val * d.val) % 10, Nat.mod_lt _ (by decide)⟩

/-- Coding with `k` and then with `m` is coding with the last digit of `k * m`: this is
`m (k d) = (k m) d`, and the last digit of a product depends on the last digits only. -/
theorem code_code (k m d : Fin 10) : code m (code k d) = code (code k m) d := by
  apply Fin.ext
  change m.val * (k.val * d.val % 10) % 10 = k.val * m.val % 10 * d.val % 10
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.mul_assoc, Nat.mul_comm m.val k.val]

theorem code_one (d : Fin 10) : code 1 d = d := by
  apply Fin.ext
  change 1 * d.val % 10 = d.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt d.isLt]

/-- The claim `m5`. -/
theorem certificate :
    -- with `k = 3` the number 2026 becomes 6068
    [2, 0, 2, 6].map (code 3) = [6, 0, 6, 8] ∧
    -- no two digits have the same code exactly for `k = 1, 3, 7, 9`
    (∀ k, Injective (code k) ↔ k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9) ∧
    -- the four lists of codes
    (code 1 = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ∧ code 3 = ![0, 3, 6, 9, 2, 5, 8, 1, 4, 7] ∧
      code 7 = ![0, 7, 4, 1, 8, 5, 2, 9, 6, 3] ∧ code 9 = ![0, 9, 8, 7, 6, 5, 4, 3, 2, 1]) ∧
    -- two digits with the code 0, for even `k` and for `k = 5`
    (∀ k : Fin 10, Even k.val → code k 0 = 0 ∧ code k 5 = 0) ∧
    (code 5 0 = 0 ∧ code 5 2 = 0) ∧
    -- without trying anything out: if `code k` is injective, it is surjective, and so some `m` has
    -- the code 1
    (∀ k, Injective (code k) → Surjective (code k) ∧ ∃ m, code k m = 1) ∧
    -- `m (k d) = (k m) d`, and so every such `m` reads the message
    (∀ k m d, code m (code k d) = code (code k m) d) ∧
    (∀ k m, code k m = 1 → ∀ d, code m (code k d) = d) ∧
    -- for `k = 3` this `m` is 7
    ∀ m, code 3 m = 1 ↔ m = 7 := by
  refine ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩, ?_, by decide,
    fun k inj => ?_, code_code, fun k m h d => by rw [code_code, h, code_one], by decide⟩
  · rintro k ⟨r, hr⟩
    constructor <;> apply Fin.ext
    · change k.val * 0 % 10 = 0
      omega
    · change k.val * 5 % 10 = 0
      omega
  · have sur : Surjective (code k) := Finite.surjective_of_injective inj
    exact ⟨sur, sur 1⟩

end Arche.Developments.TheWayBack.Claim5
