import Arche.Lessons.First.G1Between.Partition
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Between.EveryDimension

open Partition Polynomial
open Arche.Lessons.First.G1Affine.LinesConverse (IsAffine)

/-!
`geo.between.false-every-dimension.witness`: in the space of all real polynomials no hyperplane
separates `0` from the convex set of the polynomials with a positive leading coefficient.
-/

/-- The set `B`: the polynomials different from 0 whose leading coefficient is positive. -/
def positive : Set ℝ[X] := {p | p ≠ 0 ∧ 0 < p.leadingCoeff}

theorem mem_positive {p : ℝ[X]} (h : 0 < p.leadingCoeff) : p ∈ positive :=
  ⟨leadingCoeff_ne_zero.1 h.ne', h⟩

/-- In a sum of two elements of `B` the leading terms cannot cancel. -/
theorem add_mem {p q : ℝ[X]} (hp : p ∈ positive) (hq : q ∈ positive) : p + q ∈ positive := by
  apply mem_positive
  rcases lt_trichotomy p.degree q.degree with h | h | h
  · rw [leadingCoeff_add_of_degree_lt h]
    exact hq.2
  · rw [leadingCoeff_add_of_degree_eq h (add_pos hp.2 hq.2).ne']
    exact add_pos hp.2 hq.2
  · rw [leadingCoeff_add_of_degree_lt' h]
    exact hp.2

theorem smul_mem {c : ℝ} (hc : 0 < c) {p : ℝ[X]} (hp : p ∈ positive) : c • p ∈ positive := by
  apply mem_positive
  rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]
  exact mul_pos hc hp.2

theorem positive_convex : IsConvex ℝ positive := by
  rintro p hp q hq _ ⟨t, h0, h1, rfl⟩
  rcases h0.eq_or_lt with rfl | h0
  · rwa [pt_zero]
  rcases h1.eq_or_lt with rfl | h1
  · rwa [pt_one]
  have h2 : pt t p q = (1 - t) • p + t • q := by
    simp only [pt, vsub_eq_sub, vadd_eq_add]
    module
  rw [h2]
  exact add_mem (smul_mem (sub_pos.2 h1) hp) (smul_mem h0 hq)

theorem zero_convex : IsConvex ℝ ({0} : Set ℝ[X]) := by
  rintro _ rfl _ rfl _ ⟨t, -, -, rfl⟩
  simp [pt]

theorem zero_notMem : (0 : ℝ[X]) ∉ positive := fun h => h.1 rfl

/-- For `n` larger than the degree of `p` the polynomial `x ^ n + s p` is in `B`. -/
theorem pow_add_mem (p : ℝ[X]) {n : ℕ} (hn : p.natDegree < n) (s : ℝ) :
    X ^ n + s • p ∈ positive := by
  have h1 : (s • p).degree < n :=
    degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_smul_le s p).trans_lt hn))
  have h2 : (X ^ n + s • p).leadingCoeff = 1 := monic_X_pow_add h1
  exact mem_positive (h2 ▸ one_pos)

/-- If `a + s b ≥ 0` for all real numbers `s`, then `b = 0`. -/
theorem slope_zero {a b : ℝ} (h : ∀ s : ℝ, 0 ≤ a + s * b) : b = 0 := by
  by_contra hb
  have h1 := h (-(a + 1) / b)
  rw [div_mul_cancel₀ _ hb] at h1
  linarith

/-- The main step: an affine function `f` with `f(0) ≤ 0` and `f ≥ 0` on `B` is constant. -/
theorem constant {f : ℝ[X] → ℝ} (hf : IsAffine ℝ f) (hB : ∀ p ∈ positive, 0 ≤ f p) (p q : ℝ[X]) :
    f p = f q := by
  obtain ⟨l, hl⟩ := hf
  have h1 : ∀ p, f p = l p + f 0 := fun p => by simpa using hl 0 p
  have h2 : ∀ p, l p = 0 := by
    intro p
    refine slope_zero (a := l (X ^ (p.natDegree + 1)) + f 0) fun s => ?_
    have h3 := hB _ (pow_add_mem p (Nat.lt_succ_self _) s)
    rw [h1, map_add, map_smul, smul_eq_mul] at h3
    linarith
  rw [h1 p, h1 q, h2, h2]

/-- No hyperplane separates `{0}` and `B`. -/
theorem not_separated : ¬ Separated (K := ℝ) ({0} : Set ℝ[X]) positive := by
  rintro ⟨f, hf, ⟨p, q, hpq⟩, ⟨-, hB⟩ | ⟨-, hB⟩⟩
  · exact hpq (constant hf (fun p hp => hB hp) p q)
  · -- apply this to `-f`
    obtain ⟨l, hl⟩ := hf
    have hf' : IsAffine ℝ (fun p => -f p) := ⟨-l, fun P v => by
      change -f (v +ᵥ P) = (-l) v +ᵥ -f P
      rw [hl, LinearMap.neg_apply, vadd_eq_add, vadd_eq_add, neg_add]⟩
    exact hpq (neg_injective (constant hf' (fun p hp => neg_nonneg.2 (hB hp)) p q))

/-- For any finite number of elements of `B` the linear function `p ↦ p(x₀)` is positive at all of
them, if `x₀` is large. -/
theorem finite_wall (s : Finset ℝ[X]) (hs : ∀ p ∈ s, p ∈ positive) :
    ∃ N : ℝ, ∀ x₀ ≥ N, ∀ p ∈ s, 0 < p.eval x₀ := by
  refine Filter.eventually_atTop.1 ((Filter.eventually_all_finset s).2 fun p hp => ?_)
  rcases lt_or_ge 0 p.degree with h | h
  · exact (tendsto_atTop_of_leadingCoeff_nonneg h (hs p hp).2.le).eventually_gt_atTop 0
  · have h1 := (hs p hp).2
    rw [eq_C_of_degree_le_zero h, leadingCoeff_C] at h1
    refine Filter.Eventually.of_forall fun x => ?_
    rw [eq_C_of_degree_le_zero h, eval_C]
    exact h1

/-- Certificate for `geo.between.false-every-dimension.witness`: `{0}` and `B` are convex, not empty
and have no common point; every affine function on the space of polynomials that has them on its two
closed sides is constant, so no hyperplane separates them. The last part is the remark on finitely
many elements of `B`. -/
theorem certificate :
    IsConvex ℝ ({0} : Set ℝ[X]) ∧ IsConvex ℝ positive ∧ ({0} : Set ℝ[X]).Nonempty ∧
      positive.Nonempty ∧ {0} ∩ positive = ∅ ∧
      (∀ f : ℝ[X] → ℝ, IsAffine ℝ f → (f 0 ≤ 0 ∧ ∀ p ∈ positive, 0 ≤ f p) ∨
        (0 ≤ f 0 ∧ ∀ p ∈ positive, f p ≤ 0) → ∀ p q, f p = f q) ∧
      ¬ Separated (K := ℝ) ({0} : Set ℝ[X]) positive ∧
      ∀ s : Finset ℝ[X], (∀ p ∈ s, p ∈ positive) →
        ∃ N : ℝ, ∀ x₀ ≥ N, ∀ p ∈ s, 0 < p.eval x₀ := by
  refine ⟨zero_convex, positive_convex, Set.singleton_nonempty 0,
    ⟨1, mem_positive (by simp)⟩, Set.singleton_inter_eq_empty.2 zero_notMem, fun f hf h p q => ?_,
    not_separated, finite_wall⟩
  by_contra hpq
  refine not_separated ⟨f, hf, ⟨p, q, hpq⟩, ?_⟩
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨Set.singleton_subset_iff.2 h0, h1⟩
  · exact Or.inr ⟨Set.singleton_subset_iff.2 h0, h1⟩

/-- The claim `geo.between.false-every-dimension` is false. -/
theorem claim_false : ¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (A B : Set V),
    IsConvex ℝ A → IsConvex ℝ B → A.Nonempty → B.Nonempty → A ∩ B = ∅ → Separated (K := ℝ) A B :=
  fun h => not_separated (h ℝ[X] {0} positive zero_convex positive_convex certificate.2.2.1
    certificate.2.2.2.1 certificate.2.2.2.2.1)

end Arche.Lessons.First.G1Between.EveryDimension
