import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

set_option autoImplicit false

namespace Arche.Developments.BasketsAndPrices.Claim4

open Module Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.dual.second.baskets-and-prices`, stated in the section
"In infinite dimension". The evaluation, which sends `v` to the functional `f ↦ f v`, is
`Dual.eval K V`.
-/

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For an infinite basis the functional with the value 1 at every member is no combination of
the coordinate functionals. -/
theorem notMem_span [Infinite ι] (b : Basis ι K V) {s : Dual K V} (hs : ∀ i, s (b i) = 1) :
    s ∉ Submodule.span K (Set.range fun i => b.coord i) := by
  classical
  intro h
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset c.support
  have h1 := LinearMap.congr_fun hc (b j)
  rw [hs, Finsupp.sum, LinearMap.sum_apply, Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · intro i hi
    have hij : j ≠ i := fun e => hj (e ▸ hi)
    simp [hij]

/-- A functional on the dual space that is 0 at the coordinates and 1 at `s`. -/
theorem exists_stranger [Infinite ι] (b : Basis ι K V) {s : Dual K V} (hs : ∀ i, s (b i) = 1) :
    ∃ Φ : Dual K (Dual K V), (∀ i, Φ (b.coord i) = 0) ∧ Φ s = 1 := by
  obtain ⟨f, hf, hp⟩ := Submodule.exists_le_ker_of_notMem (notMem_span b hs)
  refine ⟨(f s)⁻¹ • f, fun i => ?_, inv_mul_cancel₀ hf⟩
  have h0 : f (b.coord i) = 0 := hp (Submodule.subset_span ⟨i, rfl⟩)
  rw [LinearMap.smul_apply, h0, smul_zero]

/-- Such a functional is the evaluation at no vector. -/
theorem stranger_ne (b : Basis ι K V) {s : Dual K V} {Φ : Dual K (Dual K V)}
    (h0 : ∀ i, Φ (b.coord i) = 0) (h1 : Φ s = 1) (v : V) : Dual.eval K V v ≠ Φ := by
  rintro rfl
  have hv : v = 0 := b.ext_elem fun i => by simpa using h0 i
  rw [hv, map_zero] at h1
  exact zero_ne_one h1

theorem surjective_iff :
    Function.Surjective (Dual.eval K V) ↔ FiniteDimensional K V := by
  constructor
  · intro h
    let b := Basis.ofVectorSpace K V
    cases finite_or_infinite (Basis.ofVectorSpaceIndex K V)
    · exact Module.Finite.of_basis b
    · obtain ⟨Φ, h0, h1⟩ := exists_stranger b (s := b.constr K fun _ => (1 : K))
        fun i => b.constr_basis K _ i
      obtain ⟨v, hv⟩ := h Φ
      exact (stranger_ne b h0 h1 v hv).elim
  · intro _
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (eval_apply_injective K)
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]

/-- The dual of a rational vector space of infinite dimension is uncountable: the values at the
members of an infinite basis can be prescribed. -/
theorem uncountable_dual {W : Type*} [AddCommGroup W] [Module ℚ W]
    (hW : ¬ FiniteDimensional ℚ W) : Uncountable (Dual ℚ W) := by
  let b := Basis.ofVectorSpace ℚ W
  have hι : Infinite (Basis.ofVectorSpaceIndex ℚ W) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hW (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Basis.ofVectorSpaceIndex ℚ W)
  have hsurj : Function.Surjective fun (f : Dual ℚ W) (n : ℕ) => f (b (e n)) := by
    intro g
    refine ⟨b.constr ℚ (Function.extend e g 0), funext fun n => ?_⟩
    change b.constr ℚ (Function.extend e g 0) (b (e n)) = g n
    rw [b.constr_basis, e.injective.extend_apply]
  have hpi : Uncountable (ℕ → ℚ) := by
    refine uncountable_iff_forall_not_surjective.2 fun f hf => ?_
    obtain ⟨n, hn⟩ := hf fun n => f n n + 1
    exact one_ne_zero (left_eq_add.1 (congrFun hn n))
  exact hsurj.uncountable

/-- The claim `m4`. -/
theorem certificate :
    -- the evaluation is surjective exactly in finite dimension
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V],
      Function.Surjective (Dual.eval K V) ↔ FiniteDimensional K V) ∧
    -- for an infinite basis there is exactly one functional `s` with the value 1 at each member
    (∀ (ι K V : Type*) [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V), Infinite ι →
      (∃! s : Dual K V, ∀ i, s (b i) = 1) ∧
      ∀ s : Dual K V, (∀ i, s (b i) = 1) →
        -- there is a functional on the dual space that is 0 at all `b_i^*` and 1 at `s`
        (∃ Φ : Dual K (Dual K V), (∀ i, Φ (b.coord i) = 0) ∧ Φ s = 1) ∧
        -- and every such functional is the evaluation at no vector
        ∀ Φ : Dual K (Dual K V), (∀ i, Φ (b.coord i) = 0) → Φ s = 1 →
          ∀ v, Dual.eval K V v ≠ Φ) ∧
    -- the rational polynomials are countable, and their second dual is not
    (Countable ℚ[X] ∧ ¬ Countable (Dual ℚ (Dual ℚ ℚ[X]))) := by
  refine ⟨fun K V _ _ _ => surjective_iff, fun ι K V _ _ _ b _ => ⟨?_, fun s hs =>
    ⟨exists_stranger b hs, fun Φ h0 h1 => stranger_ne b h0 h1⟩⟩, ?_, ?_⟩
  · refine ⟨b.constr K fun _ => (1 : K), fun i => b.constr_basis K _ i, fun s hs => ?_⟩
    exact b.ext fun i => (hs i).trans (b.constr_basis K (fun _ => (1 : K)) i).symm
  · exact (Polynomial.basisMonomials ℚ).repr.injective.countable
  · rw [not_countable_iff]
    refine uncountable_dual fun h => ?_
    have h1 : FiniteDimensional ℚ ℚ[X] := (finite_dual_iff ℚ).1 h
    have h2 : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials ℚ)
    exact not_finite ℕ

end Arche.Developments.BasketsAndPrices.Claim4
