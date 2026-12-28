import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Shared
import Arche.Lessons.Packing.Delsarte
open MeasureTheory Metric Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Tight
noncomputable section

-- Retain the lower estimate of Packing.Delsarte.bound and analyze equality entry by entry.
theorem tight {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (_ : -1 ≤ s) (_ : s < 1) {N : ℕ} (x : Fin N → E n)
    (hx : ∀ i, ‖x i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ s) {m : ℕ} {P : ℕ → ℝ[X]}
    (hP : ∀ k ≤ m, IsP n k (P k)) {c : ℕ → ℝ} (_c0 : 0 < c 0) (hc : ∀ k ≤ m, 0 ≤ c k) {f : ℝ[X]}
    (hf : f = ∑ k ∈ Finset.range (m + 1), C (c k) * P k)
    (neg : ∀ t : ℝ, -1 ≤ t → t ≤ s → f.eval t ≤ 0)
    (eq : f.eval 1 = N * c 0) :
    ∀ i j, i ≠ j → f.eval ⟪x i, x j⟫ = 0 := by
  have ev (t : ℝ) : f.eval t = ∑ k ∈ Finset.range (m + 1), c k * (P k).eval t := by
    rw [hf, eval_finsetSum]
    simp only [eval_mul, eval_C]
  have le {k : ℕ} (hk : k ∈ Finset.range (m + 1)) : k ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have P0 : P 0 = 1 := by
    have h := hP 0 m.zero_le
    have e := eq_C_of_degree_eq_zero h.degree
    have := h.one
    rw [e, eval_C] at this
    rw [e, this, C_1]
  -- the sum is at least `c₀ N²`
  have lower : c 0 * N ^ 2 ≤ ∑ i, ∑ j, f.eval ⟪x i, x j⟫ := by
    have swap : ∑ i, ∑ j, f.eval ⟪x i, x j⟫ =
        ∑ k ∈ Finset.range (m + 1), c k * ∑ i, ∑ j, (P k).eval ⟪x i, x j⟫ := by
      simp only [ev, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    rw [swap]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun k => c k * ∑ i, ∑ j, (P k).eval ⟪x i, x j⟫) (fun k hk => mul_nonneg (hc k (le hk))
        (PositivePolynomials.positive hn (hP k (le hk)) x hx))
      (Finset.mem_range.mpr m.succ_pos))
    simp only [P0, eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq]
  let g (i j : Fin N) := if i = j then f.eval 1 else 0
  have dom (i j : Fin N) : f.eval ⟪x i,x j⟫ ≤ g i j := by
    unfold g
    split
    · subst j
      simp [real_inner_self_eq_norm_sq, hx]
    · have h := abs_real_inner_le_norm (x i) (x j)
      rw [hx,hx,mul_one] at h
      exact neg _ (abs_le.mp h).1 (sep i j ‹_›)
  have eqs : ∑ i, ∑ j, f.eval ⟪x i,x j⟫ = ∑ i, ∑ j, g i j := by
    refine le_antisymm (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => dom i j)
      (le_trans ?_ lower)
    simp [g, eq]
    exact le_of_eq (by ring)
  intro i j hij
  have row := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum fun j _ => dom i j)).mp
    eqs i (Finset.mem_univ _)
  have cell := (Finset.sum_eq_sum_iff_of_le (fun j _ => dom i j)).mp row j (Finset.mem_univ _)
  simpa [g,hij] using cell

