import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.DegreeLT

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim4

open Polynomial Module

/-!
Certificate for the claim `m4` of `dev.lin.dimension.size.changing-places`, stated in the section
"A space has a size".
-/

/-- The space `V` has dimension `n`: it has a basis of `n` vectors, and every set of
vectors that indexes a basis of `V`, finite or not beforehand, has exactly `n` elements. -/
def HasDim (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) : Prop :=
  Nonempty (Basis (Fin n) K V) ∧
    ∀ (B : Set V) (_ : Basis B K V), B.Finite ∧ B.ncard = n

theorem hasDim_of_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Basis (Fin n) K V) : HasDim K V n := by
  refine ⟨⟨b⟩, fun B c => ?_⟩
  let e := b.indexEquiv c
  exact ⟨Set.finite_coe_iff.1 (Finite.of_equiv _ e),
    by rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_fin]⟩

/-- The sequences with `a (n + 2) = a (n + 1) + a n` for all `n`. -/
def good (K : Type*) [Field K] : Submodule K (ℕ → K) where
  carrier := {a | ∀ n, a (n + 2) = a (n + 1) + a n}
  zero_mem' n := by simp
  add_mem' {a b} ha hb n := by
    simp only [Pi.add_apply, ha n, hb n]
    ring
  smul_mem' c a ha n := by
    simp only [Pi.smul_apply, smul_eq_mul, ha n]
    ring

/-- The sequence with the rule that begins with `p, q`. -/
def start {K : Type*} [Field K] (p q : K) : ℕ → K
  | 0 => p
  | 1 => q
  | n + 2 => start p q (n + 1) + start p q n

theorem eq_start {K : Type*} [Field K] {a : ℕ → K} (ha : a ∈ good K) :
    ∀ n, a n = start (a 0) (a 1) n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [ha n, eq_start ha (n + 1), eq_start ha n, start]

/-- A sequence with the rule is the same as its first two terms. -/
def firstTwo (K : Type*) [Field K] : good K ≃ₗ[K] (Fin 2 → K) where
  toFun a := ![a.1 0, a.1 1]
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl
  invFun v := ⟨start (v 0) (v 1), fun _ => rfl⟩
  left_inv a := Subtype.ext (funext fun n => (eq_start a.2 n).symm)
  right_inv v := by ext i; fin_cases i <;> rfl

/-- The claim `m4`. -/
theorem certificate (K : Type*) [Field K] :
    -- `K^n` has dimension `n`
    (∀ n : ℕ, HasDim K (Fin n → K) n) ∧
    -- the polynomials of degree at most `d` have the basis `1, x, ..., x^d`, and dimension `d + 1`
    (∀ d : ℕ, HasDim K (degreeLE K d) (d + 1) ∧
      ∃ b : Basis (Fin (d + 1)) K (degreeLE K d), ∀ i, (b i : K[X]) = X ^ (i : ℕ)) ∧
    -- the sequences with the rule: any two numbers are the first two terms of exactly one, and
    -- the dimension is 2
    (∀ p q : K, ∃! a : ℕ → K, (∀ n, a (n + 2) = a (n + 1) + a n) ∧ a 0 = p ∧ a 1 = q) ∧
    HasDim K (good K) 2 ∧
    -- the complex numbers over themselves, and over the real numbers with the basis `1, i`
    HasDim ℂ ℂ 1 ∧ HasDim ℝ ℂ 2 ∧
    (∃ b : Basis (Fin 2) ℝ ℂ, b 0 = 1 ∧ b 1 = Complex.I) := by
  refine ⟨fun n => hasDim_of_basis (Pi.basisFun K (Fin n)), fun d => ?_, fun p q => ?_,
    hasDim_of_basis (Basis.ofEquivFun (firstTwo K)),
    hasDim_of_basis (Basis.singleton (Fin 1) ℂ), hasDim_of_basis Complex.basisOneI,
    Complex.basisOneI, by simp, by simp⟩
  · have hle : degreeLT K (d + 1) = degreeLE K d := by
      ext p
      rw [mem_degreeLT, mem_degreeLE, ← natDegree_le_iff_degree_le, ← Nat.lt_succ_iff]
      by_cases h : p = 0
      · simp [h]
      · rw [natDegree_lt_iff_degree_lt h]
    have h : ∃ b : Basis (Fin (d + 1)) K (degreeLE K d), ∀ i, (b i : K[X]) = X ^ (i : ℕ) := by
      rw [← hle]
      exact ⟨degreeLT.basis K (d + 1), fun i => by simp⟩
    exact ⟨hasDim_of_basis h.choose, h⟩
  · refine ⟨start p q, ⟨fun _ => rfl, rfl, rfl⟩, ?_⟩
    rintro a ⟨ha, rfl, rfl⟩
    exact funext (eq_start ha)

end Arche.Developments.ChangingPlaces.Claim4
