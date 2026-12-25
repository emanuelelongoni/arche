import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.bases.basis.one-name`: polynomials of degree at most 2
and their values at three places, and what two values say about the value at 0.

`degreeLE K 2` is the space `P` of the polynomials of degree at most 2, the polynomial 0 included.
Three different places are an injective `t : Fin 3 → K`.
-/

open Polynomial

variable {K : Type*} [Field K]

/-- A polynomial of degree at most 2 that is 0 at three different places is 0. -/
theorem eq_zero_of_values {t : Fin 3 → K} (ht : Function.Injective t) {p : K[X]}
    (hp : p ∈ degreeLE K 2) (h : ∀ i, p.eval (t i) = 0) : p = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p ht h ?_
  have : p.natDegree ≤ 2 := natDegree_le_of_degree_le (mem_degreeLE.1 hp)
  rw [Fintype.card_fin]
  omega

/-- For any three values there is exactly one polynomial of degree at most 2. -/
theorem existsUnique_values {t : Fin 3 → K} (ht : Function.Injective t) (y : Fin 3 → K) :
    ∃! p : K[X], p ∈ degreeLE K 2 ∧ ∀ i, p.eval (t i) = y i := by
  have hi : Set.InjOn t (Finset.univ : Finset (Fin 3)) := ht.injOn
  refine ⟨Lagrange.interpolate Finset.univ t y, ⟨?_, fun i =>
    Lagrange.eval_interpolate_at_node y hi (Finset.mem_univ i)⟩, ?_⟩
  · have h := Lagrange.degree_interpolate_lt y hi
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mem_degreeLE.2 (Order.le_of_lt_succ h)
  · rintro q ⟨hq, hv⟩
    refine sub_eq_zero.1 (eq_zero_of_values ht (Submodule.sub_mem _ hq ?_) fun i => ?_)
    · have h := Lagrange.degree_interpolate_lt y hi
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact mem_degreeLE.2 (Order.le_of_lt_succ h)
    · rw [eval_sub, hv, Lagrange.eval_interpolate_at_node y hi (Finset.mem_univ i), sub_self]

/-- The map that sends a polynomial of degree at most 2 to its values at the three places. -/
def values (t : Fin 3 → K) : degreeLE K 2 →ₗ[K] (Fin 3 → K) where
  toFun p i := (p : K[X]).eval (t i)
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

/-- The values determine the polynomial, and all values occur. -/
theorem values_bijective {t : Fin 3 → K} (ht : Function.Injective t) :
    Function.Bijective (values t) := by
  constructor
  · intro p q h
    obtain ⟨_, _, hu⟩ := existsUnique_values ht (values t q)
    exact Subtype.ext ((hu p ⟨p.2, fun i => congrFun h i⟩).trans (hu q ⟨q.2, fun _ => rfl⟩).symm)
  · intro y
    obtain ⟨p, ⟨hp, hv⟩, _⟩ := existsUnique_values ht y
    exact ⟨⟨p, hp⟩, funext hv⟩

/-- The claim `m7`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ t : Fin 3 → K, Function.Injective t →
      -- the polynomials `L i` exist, and there is only one choice of them
      (∃! L : Fin 3 → K[X], ∀ i, L i ∈ degreeLE K 2 ∧
        ∀ j, (L i).eval (t j) = if j = i then 1 else 0) ∧
      -- they are a basis of `P`, and the coordinates of `p` are its values
      (∀ L : Fin 3 → K[X],
        (∀ i, L i ∈ degreeLE K 2 ∧ ∀ j, (L i).eval (t j) = if j = i then 1 else 0) →
        ∃ B : Module.Basis (Fin 3) K (degreeLE K 2), (∀ i, (B i : K[X]) = L i) ∧
          ∀ (p : degreeLE K 2) (i : Fin 3), B.repr p i = (p : K[X]).eval (t i)) ∧
      -- for any three values there is exactly one `p` in `P`
      (∀ y : Fin 3 → K, ∃! p : K[X], p ∈ degreeLE K 2 ∧ ∀ i, p.eval (t i) = y i)) ∧
    -- two values at places other than 0 leave every `s` possible, each with exactly one `(b, c)`
    (∀ t₁ t₂ : K, t₁ ≠ t₂ → t₁ ≠ 0 → t₂ ≠ 0 → ∀ y₁ y₂ s : K,
      ∃! bc : K × K, (C s + C bc.1 * X + C bc.2 * X ^ 2 : K[X]).eval t₁ = y₁ ∧
        (C s + C bc.1 * X + C bc.2 * X ^ 2 : K[X]).eval t₂ = y₂) := by
  refine ⟨fun t ht => ⟨?_, fun L hL => ?_, existsUnique_values ht⟩, ?_⟩
  · choose L hL hu using fun i : Fin 3 => existsUnique_values ht (fun j => if j = i then 1 else 0)
    exact ⟨L, hL, fun M hM => funext fun i => hu i (M i) (hM i)⟩
  · let E := LinearEquiv.ofBijective (values t) (values_bijective ht)
    refine ⟨Module.Basis.ofEquivFun E, fun i => ?_, fun p i => rfl⟩
    have h : E ⟨L i, (hL i).1⟩ = Pi.single i 1 := by
      ext j
      rw [Pi.single_apply]
      exact (hL i).2 j
    rw [Module.Basis.coe_ofEquivFun]
    change ((E.symm (Pi.single i 1) : degreeLE K 2) : K[X]) = L i
    rw [← h, LinearEquiv.symm_apply_apply]
  · intro t₁ t₂ h12 h1 h2 y₁ y₂ s
    have h12' : t₁ - t₂ ≠ 0 := sub_ne_zero.2 h12
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    refine ⟨((y₁ - s) / t₁ - ((y₁ - s) / t₁ - (y₂ - s) / t₂) / (t₁ - t₂) * t₁,
      ((y₁ - s) / t₁ - (y₂ - s) / t₂) / (t₁ - t₂)), ⟨?_, ?_⟩, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · rintro ⟨b, c⟩ ⟨e1, e2⟩
      dsimp only at e1 e2
      have q1 : (y₁ - s) / t₁ = b + c * t₁ := by
        rw [div_eq_iff h1]; linear_combination -e1
      have q2 : (y₂ - s) / t₂ = b + c * t₂ := by
        rw [div_eq_iff h2]; linear_combination -e2
      have hc : ((y₁ - s) / t₁ - (y₂ - s) / t₂) / (t₁ - t₂) = c := by
        rw [q1, q2, div_eq_iff h12']; ring
      rw [hc, q1]
      exact Prod.ext (by ring) rfl

end Arche.Developments.OneName.Claim7
