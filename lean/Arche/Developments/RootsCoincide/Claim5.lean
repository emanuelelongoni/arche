import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RootsCoincide.Claim5

open Polynomial DualNumber

/-!
Certificate for the claim `m5` of `dev.fld.embeddings.perfect.roots-coincide`, stated in the problem
"A very small number".

`K[ε]` is Mathlib's ring of dual numbers. `num u v` is the number `u + v ε`, and `aeval z f` is the
value `f(z)`.
-/

/-- The number `u + v ε`. -/
def num {K : Type*} [Field K] (u v : K) : K[ε] := algebraMap K K[ε] u + algebraMap K K[ε] v * ε

section
variable {K : Type*} [Field K]

theorem fst_num (u v : K) : TrivSqZeroExt.fst (num u v) = u := by
  simp [num, TrivSqZeroExt.algebraMap_eq_inl]

theorem snd_num (u v : K) : TrivSqZeroExt.snd (num u v) = v := by
  simp [num, TrivSqZeroExt.algebraMap_eq_inl]

theorem num_inj {u v w z : K} : num u v = num w z ↔ u = w ∧ v = z := by
  constructor
  · intro h
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [fst_num, fst_num] at h1
    rw [snd_num, snd_num] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem num_add (u v w z : K) : num u v + num w z = num (u + w) (v + z) := by
  simp only [num, map_add]
  ring

theorem num_mul (u v w z : K) : num u v * num w z = num (u * w) (u * z + v * w) := by
  simp only [num, map_add, map_mul]
  linear_combination (algebraMap K K[ε] v * algebraMap K K[ε] z) * eps_mul_eps (R := K)

/-- Part (a): first for the powers of `X`, then for their combinations. -/
theorem value (f : K[X]) (r : K) :
    aeval (num r 1) f = num (f.eval r) ((derivative f).eval r) := by
  have power (k : ℕ) : num r 1 ^ (k + 1) = num (r ^ (k + 1)) ((k + 1) * r ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, num_mul, num_inj]
      refine ⟨by ring, ?_⟩
      push_cast
      ring
  have scalar (c u v : K) : algebraMap K K[ε] c * num u v = num (c * u) (c * v) := by
    simp only [num, map_mul]
    ring
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, num_add, derivative_add, eval_add, eval_add]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, derivative_monomial, eval_monomial]
    cases n with
    | zero => simp [num]
    | succ k =>
      rw [power, scalar, num_inj]
      refine ⟨rfl, ?_⟩
      push_cast
      ring

/-- Part (b), deduced from (a): put `r + ε` into `f g`. -/
theorem product_rule (f g : K[X]) (r : K) : (derivative (f * g)).eval r =
    (derivative f).eval r * g.eval r + f.eval r * (derivative g).eval r := by
  have h := value (f * g) r
  rw [map_mul, value, value, num_mul, num_inj] at h
  rw [← h.2]
  ring

end

/-- The claim `m5`, for every field `K`. -/
theorem certificate (K : Type*) [Field K] :
    -- the ring: every element is `u + v ε` for exactly one pair, `ε² = 0`, and the product is as given
    (∀ z : K[ε], ∃! c : K × K, z = num c.1 c.2) ∧ (ε : K[ε]) ^ 2 = 0 ∧
    (∀ u v w z : K, num u v * num w z = num (u * w) (u * z + v * w)) ∧
    -- (a) `f(r + ε) = f(r) + f'(r) ε`
    (∀ (f : K[X]) (r : K), aeval (algebraMap K K[ε] r + ε) f =
      algebraMap K K[ε] (f.eval r) + algebraMap K K[ε] ((derivative f).eval r) * ε) ∧
    -- (b) the product rule
    (∀ (f g : K[X]) (r : K), (derivative (f * g)).eval r =
      (derivative f).eval r * g.eval r + f.eval r * (derivative g).eval r) ∧
    -- (c) `r + ε` is a root of `f` exactly if `f(r) = 0` and `f'(r) = 0`
    (∀ (f : K[X]) (r : K), aeval (algebraMap K K[ε] r + ε) f = 0 ↔
      f.eval r = 0 ∧ (derivative f).eval r = 0) ∧
    -- that is, if `f = 0` or `r` is a multiple root of `f`
    (∀ (f : K[X]) (r : K), aeval (algebraMap K K[ε] r + ε) f = 0 ↔
      f = 0 ∨ (f ≠ 0 ∧ (X - C r) ^ 2 ∣ f)) ∧
    -- `ε` is not `0` and has no inverse, so the ring is not a field
    (ε : K[ε]) ≠ 0 ∧ (¬ ∃ z : K[ε], ε * z = 1) ∧ ¬ IsField K[ε] := by
  have e (r : K) : algebraMap K K[ε] r + ε = num r 1 := by simp [num]
  have zero : (0 : K[ε]) = num 0 0 := by simp [num]
  have root (f : K[X]) (r : K) : aeval (algebraMap K K[ε] r + ε) f = 0 ↔
      f.eval r = 0 ∧ (derivative f).eval r = 0 := by rw [e, value, zero, num_inj]
  have ne : (ε : K[ε]) ≠ 0 := fun h => one_ne_zero (α := K) (by
    simpa using congrArg TrivSqZeroExt.snd h)
  have noinv : ¬ ∃ z : K[ε], ε * z = 1 := by
    rintro ⟨z, hz⟩
    refine ne ?_
    calc (ε : K[ε]) = ε * (ε * z) := by rw [hz, mul_one]
      _ = 0 := by rw [← mul_assoc, eps_mul_eps, zero_mul]
  refine ⟨fun z => ⟨(z.fst, z.snd), ?_, ?_⟩, eps_pow_two, num_mul,
    fun f r => by rw [e, value]; rfl, product_rule, root, fun f r => ?_, ne, noinv,
    fun h => noinv (h.mul_inv_cancel ne)⟩
  · exact TrivSqZeroExt.ext (fst_num _ _).symm (snd_num _ _).symm
  · rintro ⟨u, v⟩ rfl
    exact Prod.ext (fst_num u v).symm (snd_num u v).symm
  · rw [root]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hf : f = 0
      · exact .inl hf
      · refine .inr ⟨hf, ?_⟩
        obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr h1
        rw [product_rule] at h2
        rw [pow_two]
        exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (by simpa using h2))
    · rintro (rfl | ⟨-, h, rfl⟩)
      · simp
      · rw [product_rule]
        simp [derivative_pow]

end Arche.Developments.RootsCoincide.Claim5
