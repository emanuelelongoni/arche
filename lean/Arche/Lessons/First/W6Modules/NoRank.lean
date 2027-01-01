import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
`mod.first.eg-no-rank`: for a vector space `V` with a basis `e_0, e_1, …` the ring `End_K(V)`,
as a left module over itself, has a basis with `n` elements for every `n ≥ 1`.
In `Module.End K V` the product is the composition, and the left action on itself is this product.
-/

set_option autoImplicit false

open Module Submodule Function

namespace Arche.Lessons.First.W6Modules.NoRank

universe u v

section Ring

variable {R : Type u} [Ring R] {s t p q : R}

/-- "A basis with two elements": `f = (fs)p + (ft)q`, and a relation is multiplied from the
right by `s` and by `t`. -/
theorem pair_basis (ps : p * s = 1) (qt : q * t = 1) (pt : p * t = 0) (qs : q * s = 0)
    (sum : s * p + t * q = 1) : ∃ B : Basis (Fin 2) R R, B 0 = p ∧ B 1 = q := by
  have li : LinearIndependent R ![p, q] := by
    rw [LinearIndependent.pair_iff]
    intro g h rel
    simp only [smul_eq_mul] at rel
    constructor
    · have := congrArg (· * s) rel
      simpa [add_mul, mul_assoc, ps, qs] using this
    · have := congrArg (· * t) rel
      simpa [add_mul, mul_assoc, pt, qt] using this
  have sp : ⊤ ≤ span R (Set.range ![p, q]) := by
    intro f _
    have e : f = (f * s) • p + (f * t) • q := by
      simp only [smul_eq_mul, mul_assoc, ← mul_add, sum, mul_one]
    rw [e]
    exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩))
  exact ⟨Basis.mk li sp, by simp, by simp⟩

/-- "All positive finite numbers": if `R ≅ R²`, then one summand of `R^n`, `n ≥ 1`, is replaced by two. -/
theorem add_one (e : R ≃ₗ[R] (Fin 2 → R)) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((Fin n → R) ≃ₗ[R] (Fin (n + 1) → R)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- `R^(k+1) ≅ R × R^k ≅ R² × R^k ≅ R^(2+k)`
  let split : (Fin (k + 1) → R) ≃ₗ[R] R × (Fin k → R) := (Fin.consLinearEquiv R fun _ => R).symm
  let join : ((Fin 2 → R) × (Fin k → R)) ≃ₗ[R] (Fin 2 ⊕ Fin k → R) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin k) R R).symm
  let number : (Fin 2 ⊕ Fin k → R) ≃ₗ[R] (Fin (k + 1 + 1) → R) :=
    LinearEquiv.funCongrLeft R R ((finCongr (by omega)).trans finSumFinEquiv.symm)
  exact ⟨split.trans ((e.prodCongr (LinearEquiv.refl R _)).trans (join.trans number))⟩

theorem all_powers (e : R ≃ₗ[R] (Fin 2 → R)) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (R ≃ₗ[R] (Fin n → R)) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨(LinearEquiv.funUnique (Fin 1) R R).symm⟩
  | succ n hn ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := add_one e n hn
    exact ⟨a.trans b⟩

end Ring

section Space

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- mod.first.eg-no-rank. The maps `s, t, p, q` with the prescribed values, their five relations,
the bases `1` and `p, q` of the left module `R = End_K(V)`, the isomorphisms `R^n ≅ R^(n+1)` and
`R ≅ R^n` for `n ≥ 1`, bases with `n` elements, and the section "What it means". -/
theorem noRank (e : Basis ℕ K V) :
    ∃ s t p q : Module.End K V,
      ((∀ i, s (e i) = e (2 * i)) ∧ (∀ i, t (e i) = e (2 * i + 1)) ∧
        (∀ i, p (e (2 * i)) = e i) ∧ (∀ i, p (e (2 * i + 1)) = 0) ∧
        (∀ i, q (e (2 * i)) = 0) ∧ (∀ i, q (e (2 * i + 1)) = e i)) ∧
      (p * s = 1 ∧ q * t = 1 ∧ p * t = 0 ∧ q * s = 0 ∧ s * p + t * q = 1) ∧
      (∃ B : Basis (Fin 1) (Module.End K V) (Module.End K V), B 0 = 1) ∧
      (∃ B : Basis (Fin 2) (Module.End K V) (Module.End K V), B 0 = p ∧ B 1 = q) ∧
      (∀ n : ℕ, 1 ≤ n →
        Nonempty ((Fin n → Module.End K V) ≃ₗ[Module.End K V] (Fin (n + 1) → Module.End K V)) ∧
        Nonempty (Module.End K V ≃ₗ[Module.End K V] (Fin n → Module.End K V)) ∧
        Nonempty (Basis (Fin n) (Module.End K V) (Module.End K V))) ∧
      -- a linear map `f` from `V` to `V` corresponds to the pair `f s`, `f t`, and `s`, `t` map `V` onto the two halves
      (∀ g h : Module.End K V, ∃! f : Module.End K V, f * s = g ∧ f * t = h) ∧
      (Injective s ∧ LinearMap.range s = span K (Set.range fun i => e (2 * i))) ∧
      (Injective t ∧ LinearMap.range t = span K (Set.range fun i => e (2 * i + 1))) ∧
      IsCompl (LinearMap.range s) (LinearMap.range t) := by
  let s : Module.End K V := e.constr ℕ fun i => e (2 * i)
  let t : Module.End K V := e.constr ℕ fun i => e (2 * i + 1)
  let p : Module.End K V := e.constr ℕ fun j => if j % 2 = 0 then e (j / 2) else 0
  let q : Module.End K V := e.constr ℕ fun j => if j % 2 = 0 then 0 else e (j / 2)
  have hs (i : ℕ) : s (e i) = e (2 * i) := e.constr_basis ℕ _ i
  have ht (i : ℕ) : t (e i) = e (2 * i + 1) := e.constr_basis ℕ _ i
  have half (i : ℕ) : (2 * i + 1) / 2 = i := by omega
  have p0 (i : ℕ) : p (e (2 * i)) = e i := by simp [p, Basis.constr_basis]
  have p1 (i : ℕ) : p (e (2 * i + 1)) = 0 := by simp [p, Basis.constr_basis]
  have q0 (i : ℕ) : q (e (2 * i)) = 0 := by simp [q, Basis.constr_basis]
  have q1 (i : ℕ) : q (e (2 * i + 1)) = e i := by simp [q, Basis.constr_basis, half]
  -- "Checking on the basis"
  have ps : p * s = 1 := e.ext fun i => by simp [hs, p0]
  have qt : q * t = 1 := e.ext fun i => by simp [ht, q1]
  have pt : p * t = 0 := e.ext fun i => by simp [ht, p1]
  have qs : q * s = 0 := e.ext fun i => by simp [hs, q0]
  have sum : s * p + t * q = 1 := e.ext fun j => by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · simp [p0, q0, hs]
    · simp [p1, q1, ht]
  obtain ⟨B, hB⟩ := pair_basis ps qt pt qs sum
  refine ⟨s, t, p, q, ⟨hs, ht, p0, p1, q0, q1⟩, ⟨ps, qt, pt, qs, sum⟩,
    ⟨Basis.singleton (Fin 1) _, Basis.singleton_apply _ _ _⟩, ⟨B, hB⟩, fun n hn => ?_,
    fun g h => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨a⟩ := all_powers B.equivFun n hn
    exact ⟨add_one B.equivFun n hn, ⟨a⟩, ⟨Basis.ofEquivFun a⟩⟩
  · refine ⟨g * p + h * q, ⟨?_, ?_⟩, ?_⟩
    · simp [add_mul, mul_assoc, ps, qs]
    · simp [add_mul, mul_assoc, pt, qt]
    · rintro f ⟨rfl, rfl⟩
      simp only [mul_assoc, ← mul_add, sum, mul_one]
  · exact LeftInverse.injective (g := p) fun x => LinearMap.congr_fun ps x
  · exact e.constr_range ℕ
  · exact LeftInverse.injective (g := q) fun x => LinearMap.congr_fun qt x
  · exact e.constr_range ℕ
  · constructor
    · rw [disjoint_def]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hx : x = 0 := by
        have h1 : p (s x) = x := LinearMap.congr_fun ps x
        have h2 : p (t y) = 0 := LinearMap.congr_fun pt y
        rw [← h1, ← hy, h2]
      rw [hx, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : s (p x) + t (q x) = x := LinearMap.congr_fun sum x
      rw [← hx]
      exact add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The mathematical claim of mod.first.rank.comparison: parts (a) and (b) of mod.first.rank fail
for some ring with `1 ≠ 0` that is not commutative. The ring is `End_K(V)`, with
`V = ℕ →₀ K` as an instance of a space with a countable basis. -/
theorem rank_fails (K : Type u) [Field K] :
    ∃ (R : Type u) (_ : Ring R), (1 : R) ≠ 0 ∧ (∃ a b : R, a * b ≠ b * a) ∧
      (∃ f : (Fin 1 → R) →ₗ[R] (Fin 2 → R), Surjective f) ∧
      Nonempty (Basis (Fin 1) R R) ∧ Nonempty (Basis (Fin 2) R R) := by
  obtain ⟨s, t, p, q, -, ⟨ps, qt, pt, qs, sum⟩, ⟨A, -⟩, ⟨B, -⟩, -⟩ :=
    noRank (Finsupp.basisSingleOne (R := K) (ι := ℕ))
  have one : (1 : Module.End K (ℕ →₀ K)) ≠ 0 := by
    intro h
    simpa using LinearMap.congr_fun h (Finsupp.single 0 1)
  refine ⟨Module.End K (ℕ →₀ K), inferInstance, one, ⟨p, t, fun h => ?_⟩,
    ⟨(A.equivFun.symm.trans B.equivFun).toLinearMap, LinearEquiv.surjective _⟩, ⟨A⟩, ⟨B⟩⟩
  -- if `tp = pt = 0`, then `t = t p s = 0`, against `qt = 1`
  have t0 : t = 0 := by rw [← mul_one t, ← ps, ← mul_assoc, ← h, pt, zero_mul]
  exact one (by rw [← qt, t0, mul_zero])

end Space

end Arche.Lessons.First.W6Modules.NoRank
