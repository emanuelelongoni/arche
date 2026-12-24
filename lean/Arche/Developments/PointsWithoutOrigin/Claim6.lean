import Arche.Developments.PointsWithoutOrigin.Claim2
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim6

/-!
Certificate for the claim `m6` of `dev.grp.actions.torsor.points-without-origin`, stated in the
section "Where does the sum live?".

From the certificate of `m2`: `average l p O = O + l_1 (p_1 - O) + ... + l_n (p_n - O)`. Here the
points are vectors: `V` is an affine space for itself.
-/

open Claim2 (average average_indep)

/-- The height of a vector of `V × K` is its second entry. -/
def height {K V : Type*} (x : V × K) : K := x.2

theorem average_vectors {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    {l : Fin n → K} (h : ∑ i, l i = 1) (p : Fin n → V) (O : V) :
    average l p O = ∑ i, l i • p i := by
  rw [average_indep h p O 0]
  simp [average]

/-- The claim `m6`. -/
theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    -- let `p_1, ..., p_n` be vectors and `l_1, ..., l_n` weights
    (∀ (n : ℕ) (l : Fin n → K) (p : Fin n → V),
      -- the combination of the vectors `(p_i, 1)` has the height `l_1 + ... + l_n`
      height (∑ i, l i • (p i, (1 : K))) = ∑ i, l i ∧
      -- if this is 1, the combination is `(p, 1)` with `p` the average of the `p_i`
      (∑ i, l i = 1 → ∀ O : V, ∑ i, l i • (p i, (1 : K)) = (average l p O, 1))) ∧
    -- if 2 is not 0, the multiples of `(p, 1) + (q, 1)` with the height 1 are exactly the vector
    -- `((p + q)/2, 1)`
    ((2 : K) ≠ 0 → ∀ p q : V,
      {x : V × K | (∃ m : K, x = m • ((p, (1 : K)) + (q, 1))) ∧ height x = 1} =
        {((1 / 2 : K) • (p + q), 1)}) ∧
    -- let `T` be a linear map and let `T(x) = b` have a solution
    (∀ (W : Type*) [AddCommGroup W] [Module K W] (T : V →ₗ[K] W) (b : W), (∃ x, T x = b) →
      -- the solutions form an affine space for the kernel of `T`: there is one, and the kernel acts
      -- on them by addition in `V`, with exactly one shift from any solution to any other
      (Nonempty {x // T x = b} ∧
        ∃ shift : {x // T x = b} → LinearMap.ker T → {x // T x = b},
          (∀ x v, (shift x v : V) = x + v) ∧
          (∀ x, shift x 0 = x) ∧ (∀ x v w, shift (shift x v) w = shift x (v + w)) ∧
          ∀ x y, ∃! v, shift x v = y) ∧
      -- they contain every average of solutions
      (∀ (n : ℕ) (l : Fin n → K) (x : Fin n → V), ∑ i, l i = 1 → (∀ i, T (x i) = b) →
        ∀ O : V, T (average l x O) = b) ∧
      -- 0 is a solution exactly when `b = 0`
      (T 0 = b ↔ b = 0) ∧
      -- if `b` is not 0, no sum of two solutions is a solution
      (b ≠ 0 → ∀ x y, T x = b → T y = b → T (x + y) ≠ b)) := by
  have hh : ∀ (n : ℕ) (l : Fin n → K) (p : Fin n → V),
      ∑ i, l i • (p i, (1 : K)) = (∑ i, l i • p i, ∑ i, l i) := by
    intro n l p
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  refine ⟨fun n l p => ⟨by rw [hh]; rfl, fun h O => by rw [hh, average_vectors h, h]⟩, ?_, ?_⟩
  · intro h2 p q
    ext x
    constructor
    · rintro ⟨⟨m, rfl⟩, hx⟩
      have hm : m * (1 + 1) = 1 := hx
      have hm' : m = 1 / 2 := by rw [eq_div_iff h2]; linear_combination hm
      subst hm'
      exact Prod.ext rfl hm
    · rintro rfl
      refine ⟨⟨1 / 2, Prod.ext rfl ?_⟩, rfl⟩
      change (1 : K) = 1 / 2 * (1 + 1)
      rw [one_add_one_eq_two, one_div_mul_cancel h2]
  · rintro W _ _ T b ⟨x₀, hx₀⟩
    refine ⟨⟨⟨x₀, hx₀⟩, fun x v => ⟨x + v, ?_⟩, fun _ _ => rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [map_add, x.2, LinearMap.mem_ker.1 v.2, add_zero]
    · exact fun x => Subtype.ext (add_zero _)
    · exact fun x v w => Subtype.ext (add_assoc _ _ _)
    · intro x y
      refine ⟨⟨y - x, by rw [LinearMap.mem_ker, map_sub, x.2, y.2, sub_self]⟩,
        Subtype.ext (add_sub_cancel _ _), fun v hv => Subtype.ext ?_⟩
      exact eq_sub_of_add_eq' (congrArg Subtype.val hv)
    · intro n l x h hx O
      rw [average_vectors h]
      simp only [map_sum, map_smul, hx, ← Finset.sum_smul, h, one_smul]
    · rw [map_zero, eq_comm]
    · intro hb x y hx hy h
      rw [map_add, hx, hy] at h
      exact hb (add_eq_left.1 h)

end Arche.Developments.PointsWithoutOrigin.Claim6
