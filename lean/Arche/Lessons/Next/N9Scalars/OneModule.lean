import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# One module can know its ring

Certificates for `mod.scalars.one-module.proof` and `mod.scalars.false-faithful.witness`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.OneModule

section one

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The linear map `f(x) = u(x) m`, from `M` to `R` and back to `M`. -/
def through (u : M →ₗ[R] R) (m : M) : M →ₗ[R] M where
  toFun x := u x • m
  map_add' x y := by rw [map_add, add_smul]
  map_smul' s x := by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

/-- Step 1: `t` is multiplication by `r = ∑ uᵢ(t(mᵢ))`. -/
theorem eq_smul {n : ℕ} (u : Fin n → M →ₗ[R] R) (m : Fin n → M) (h : ∑ i, u i (m i) = 1)
    (t : M →+ M) (ht : ∀ (f : M →ₗ[R] M) (x : M), t (f x) = f (t x)) (x : M) :
    t x = (∑ i, u i (t (m i))) • x :=
  calc t x = t ((∑ i, u i (m i)) • x) := by rw [h, one_smul]
    _ = ∑ i, t (through (u i) x (m i)) := by rw [Finset.sum_smul, map_sum]; rfl
    _ = ∑ i, through (u i) x (t (m i)) := by simp only [ht]
    _ = (∑ i, u i (t (m i))) • x := by rw [Finset.sum_smul]; rfl

/-- Step 2: the element is unique. -/
theorem unique {n : ℕ} (u : Fin n → M →ₗ[R] R) (m : Fin n → M) (h : ∑ i, u i (m i) = 1)
    {r r' : R} (e : ∀ x : M, r • x = r' • x) : r = r' := by
  rw [← sub_eq_zero]
  calc r - r' = (r - r') * ∑ i, u i (m i) := by rw [h, mul_one]
    _ = ∑ i, u i ((r - r') • m i) := by
      rw [Finset.mul_sum]; simp only [map_smul, smul_eq_mul]
    _ = 0 := by simp only [sub_smul, e, sub_self, map_zero, Finset.sum_const_zero]

/-- **`mod.scalars.one-module.proof`.**  If `∑ uᵢ(mᵢ) = 1`, an additive map that commutes with all
linear maps `M → M` is multiplication by exactly one `r`.  Conversely each multiplication by an
element of `R` is additive and commutes with all linear maps (Step 3; this needs no `uᵢ`). -/
theorem one_module :
    (∀ {n : ℕ} (u : Fin n → M →ₗ[R] R) (m : Fin n → M), ∑ i, u i (m i) = 1 →
      ∀ t : M →+ M, (∀ (f : M →ₗ[R] M) (x : M), t (f x) = f (t x)) →
        ∃! r : R, ∀ x : M, t x = r • x) ∧
    ∀ r : R, (∀ x y : M, r • (x + y) = r • x + r • y) ∧
      ∀ (f : M →ₗ[R] M) (x : M), r • f x = f (r • x) :=
  ⟨fun u m h t ht => ⟨_, eq_smul u m h t ht, fun _ e =>
      unique u m h fun x => by rw [← e x, eq_smul u m h t ht x]⟩,
    fun r => ⟨smul_add r, fun f x => (map_smul f r x).symm⟩⟩

/-- The case of one map `u` and one element `x₀` with `u(x₀) = 1`. -/
theorem one_value (u : M →ₗ[R] R) (x₀ : M) (h : u x₀ = 1) (t : M →+ M)
    (ht : ∀ (f : M →ₗ[R] M) (x : M), t (f x) = f (t x)) : ∃! r : R, ∀ x : M, t x = r • x :=
  one_module.1 (fun _ : Fin 1 => u) (fun _ => x₀) (by simpa using h) t ht

end one

/-- The one-module theorem for a group that is a module over `ℤ/n`: additive maps are linear, so an
additive map that commutes with all additive maps is multiplication by one element of `ℤ/n`. -/
theorem zmod_value {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod n) M] (u : M →+ ZMod n)
    (x₀ : M) (h : u x₀ = 1) (t : M →+ M) (ht : ∀ (f : M →+ M) (x : M), t (f x) = f (t x)) :
    ∃! r : ZMod n, ∀ x : M, t x = r • x :=
  one_value (u.toZModLinearMap n) x₀ h t fun f x => ht f.toAddMonoidHom x

/-- The one-module theorem for a group as a module over `ℤ`. -/
theorem int_value {M : Type*} [AddCommGroup M] (u : M →+ ℤ)
    (x₀ : M) (h : u x₀ = 1) (t : M →+ M) (ht : ∀ (f : M →+ M) (x : M), t (f x) = f (t x)) :
    ∃! r : ℤ, ∀ x : M, t x = r • x :=
  one_value u.toIntLinearMap x₀ h t fun f x => ht f.toAddMonoidHom x

/-! ### Halving the rational numbers -/

/-- The claim of `mod.scalars.false-faithful`: it is enough that only `0` kills the module. -/
def Claim : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
    (∀ r : R, (∀ m : M, r • m = 0) → r = 0) →
    ∀ t : M →+ M, (∀ (f : M →ₗ[R] M) (m : M), t (f m) = f (t m)) → ∃ r : R, ∀ m : M, t m = r • m

/-- `t(x) = x/2` on `ℚ`. -/
def half : ℚ →+ ℚ where
  toFun x := x / 2
  map_zero' := by norm_num
  map_add' x y := add_div x y 2

theorem half_apply (x : ℚ) : half x = x / 2 := rfl

/-- Only `0` kills `ℚ`, as `r = r · 1`. -/
theorem faithful (r : ℤ) (h : ∀ x : ℚ, r • x = 0) : r = 0 := by
  have := h 1
  rw [zsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- Step 1: `2 f(x/2) = f(x)`. -/
theorem half_comm (f : ℚ →+ ℚ) (x : ℚ) : half (f x) = f (half x) := by
  have h : 2 * f (x / 2) = f x := by
    rw [two_mul, ← map_add, add_halves]
  rw [half_apply, half_apply, ← h]
  ring

/-- Step 2: look at `x = 1`. -/
theorem not_integer : ¬ ∃ r : ℤ, ∀ x : ℚ, half x = r • x := by
  rintro ⟨r, h⟩
  have h1 := h 1
  rw [half_apply, zsmul_eq_mul, mul_one] at h1
  have h2 : (1 : ℚ) = 2 * r := by linarith
  have h3 : (1 : ℤ) = 2 * r := by exact_mod_cast h2
  omega

/-- Step 3: an additive map `ℚ → ℤ` is `0`, as its values are divisible by every `n ≥ 1`. -/
theorem to_int_zero (u : ℚ →+ ℤ) : u = 0 := by
  ext x
  have dvd : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ u x := fun n hn => by
    refine ⟨u (x / n), ?_⟩
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast (by omega : n ≠ 0)
  refine Int.eq_zero_of_abs_lt_dvd (dvd ((u x).natAbs + 1) (by omega)) ?_
  push_cast
  omega

/-- **`mod.scalars.false-faithful.witness`.**  The claim is false.  For `R = ℤ`, `M = ℚ` and
`t(x) = x/2`: only `0` kills `ℚ`; `t` commutes with every additive map; `t` is not multiplication by
an integer.  Every additive map `ℚ → ℤ` is `0`, so no sum of values is `1`.  An additive map of
`ℤ ⊕ ℚ` that commutes with all its additive maps is multiplication by an integer. -/
theorem false_faithful :
    ¬ Claim ∧
    (∀ r : ℤ, (∀ x : ℚ, r • x = 0) → r = 0) ∧
    (∀ (f : ℚ →+ ℚ) (x : ℚ), half (f x) = f (half x)) ∧
    (¬ ∃ r : ℤ, ∀ x : ℚ, half x = r • x) ∧
    (∀ u : ℚ →+ ℤ, u = 0) ∧
    (∀ (n : ℕ) (u : Fin n → ℚ →+ ℤ) (m : Fin n → ℚ), ∑ i, u i (m i) ≠ 1) ∧
    (∀ t : ℤ × ℚ →+ ℤ × ℚ, (∀ (f : ℤ × ℚ →+ ℤ × ℚ) (x : ℤ × ℚ), t (f x) = f (t x)) →
      ∃ r : ℤ, ∀ x, t x = r • x) := by
  refine ⟨fun h => not_integer ?_, faithful, half_comm, not_integer, to_int_zero, ?_, ?_⟩
  · exact h ℤ ℚ faithful half fun f x => half_comm f.toAddMonoidHom x
  · intro n u m
    simp [to_int_zero]
  · intro t ht
    exact (int_value (AddMonoidHom.fst ℤ ℚ) (1, 0) rfl t ht).exists

end Arche.Lessons.Next.N9Scalars.OneModule
