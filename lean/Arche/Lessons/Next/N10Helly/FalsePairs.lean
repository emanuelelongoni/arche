import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Certificate for `geo.helly.false-pairs.witness`, in every dimension `n ≥ 1`. -/

open Finset Module
open scoped RealInnerProductSpace
namespace Arche.Lessons.Next.N10Helly.FalsePairs

/-- `ℝⁿ`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The refuted claim in dimension `n`: if any `n` of `k ≥ n` convex sets have a common point, then
all have one. -/
def Claim (n : ℕ) : Prop :=
  ∀ k, n ≤ k → ∀ C : Fin k → Set (Space n), (∀ i, Convex ℝ (C i)) →
    (∀ t : Finset (Fin k), t.card = n → ∃ x, ∀ i ∈ t, x ∈ C i) → ∃ x, ∀ i, x ∈ C i

/-- The corners of a simplex: `n + 1` points that do not lie in one hyperplane. -/
def Simplex {n : ℕ} (e : Fin (n + 1) → Space n) : Prop :=
  ¬ ∃ u : Space n, u ≠ 0 ∧ ∃ c : ℝ, ∀ i, ⟪u, e i⟫ = c

/-- The wall opposite to `e i`: the hull of all corners but `e i`. -/
def wall {n : ℕ} (e : Fin (n + 1) → Space n) (i : Fin (n + 1)) : Set (Space n) :=
  convexHull ℝ (e '' {j | j ≠ i})

/-- The corners of a simplex give affine coordinates. -/
lemma Simplex.basis {n : ℕ} {e : Fin (n + 1) → Space n} (h : Simplex e) :
    AffineIndependent ℝ e ∧ affineSpan ℝ (Set.range e) = ⊤ := by
  have top : vectorSpan ℝ (Set.range e) = ⊤ := by
    by_contra ne
    obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1
      (mt (Submodule.orthogonal_eq_bot_iff (K := vectorSpan ℝ (Set.range e))).1 ne)
    refine h ⟨u, u0, ⟪u, e 0⟫, fun i => ?_⟩
    have := (Submodule.mem_orthogonal' _ _).1 hu (e i - e 0)
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0))
    rw [inner_sub_right] at this
    linarith
  have ind : AffineIndependent ℝ e := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ e (n := n) (by simp), top]
    simp
  exact ⟨ind, ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

/-- A point of the wall `i` has the affine coordinate `0` at `e i`. -/
lemma coord_wall {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ (Space n)) {i : Fin (n + 1)}
    {x : Space n} (hx : x ∈ wall b i) : b.coord i x = 0 := by
  have : wall b i ⊆ (b.coord i) ⁻¹' {0} := by
    refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i))
    rintro _ ⟨j, hj, rfl⟩
    exact b.coord_apply_ne (Ne.symm hj)
  exact this hx

/-- The walls of a simplex: any `n` of them have a common point, all of them have none. -/
lemma walls {n : ℕ} {e : Fin (n + 1) → Space n} (h : Simplex e) :
    (∀ i, Convex ℝ (wall e i)) ∧ (∀ i, ∀ j ≠ i, e i ∈ wall e j) ∧
    (∀ t : Finset (Fin (n + 1)), t.card = n → ∃ i, ∀ j ∈ t, e i ∈ wall e j) ∧
    ¬ ∃ x, ∀ i, x ∈ wall e i := by
  have corner : ∀ i, ∀ j ≠ i, e i ∈ wall e j := fun i j hj =>
    subset_convexHull ℝ _ ⟨i, hj.symm, rfl⟩
  refine ⟨fun i => convex_convexHull ℝ _, corner, fun t ht => ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ t := by
      by_contra hh
      push Not at hh
      have : t = univ := eq_univ_of_forall hh
      simp [this] at ht
    exact ⟨i, fun j hj => corner i j fun e => hi (e ▸ hj)⟩
  · rintro ⟨x, hx⟩
    let b : AffineBasis (Fin (n + 1)) ℝ (Space n) := ⟨e, h.basis.1, h.basis.2⟩
    have := b.sum_coord_apply_eq_one x
    rw [sum_eq_zero fun i _ => coord_wall b (hx i)] at this
    exact zero_ne_one this

/-- Such points exist: the origin and the unit vectors. -/
lemma exists_simplex (n : ℕ) : ∃ e : Fin (n + 1) → Space n, Simplex e := by
  refine ⟨Fin.cases 0 fun i => EuclideanSpace.single i 1, ?_⟩
  rintro ⟨u, hu, c, h⟩
  have h0 : c = 0 := by simpa using (h 0).symm
  apply hu
  ext i
  simpa [h0, EuclideanSpace.inner_single_right] using h i.succ

/-- **geo.helly.false-pairs.witness.** For every `n ≥ 1`: the walls of any simplex in `ℝⁿ` are
`n + 1` convex sets, any `n` of them, all but the wall `i`, have the common point `e i`, and all of
them have none. There is a simplex, so the claim is false in every dimension `n ≥ 1`. For `n = 2`
the walls are the three sides of a triangle. -/
theorem false_pairs :
    (∀ n : ℕ, 1 ≤ n → (∀ e : Fin (n + 1) → Space n, Simplex e →
        (∀ i, Convex ℝ (wall e i)) ∧ (∀ i, ∀ j ≠ i, e i ∈ wall e j) ∧
        (∀ t : Finset (Fin (n + 1)), t.card = n → ∃ i, ∀ j ∈ t, e i ∈ wall e j) ∧
        ¬ ∃ x, ∀ i, x ∈ wall e i) ∧
      (∃ e : Fin (n + 1) → Space n, Simplex e) ∧ ¬ Claim n) ∧
    ∀ e : Fin 3 → Space 2, wall e 0 = segment ℝ (e 1) (e 2) ∧
      wall e 1 = segment ℝ (e 0) (e 2) ∧ wall e 2 = segment ℝ (e 0) (e 1) := by
  refine ⟨fun n _ => ⟨fun e h => walls h, exists_simplex n, fun claim => ?_⟩, fun e => ?_⟩
  · obtain ⟨e, h⟩ := exists_simplex n
    obtain ⟨cv, -, any, none⟩ := walls h
    exact none (claim (n + 1) (Nat.le_succ n) (wall e) cv fun t ht =>
      let ⟨i, hi⟩ := any t ht; ⟨e i, hi⟩)
  · have s0 : ({j | j ≠ 0} : Set (Fin 3)) = {1, 2} := by ext j; fin_cases j <;> simp
    have s1 : ({j | j ≠ 1} : Set (Fin 3)) = {0, 2} := by ext j; fin_cases j <;> simp
    have s2 : ({j | j ≠ 2} : Set (Fin 3)) = {0, 1} := by ext j; fin_cases j <;> simp
    simp only [wall, s0, s1, s2, Set.image_pair, convexHull_pair, and_self]

end Arche.Lessons.Next.N10Helly.FalsePairs
