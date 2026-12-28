import Arche.Lessons.Packing.PositivePolynomials

set_option autoImplicit false

open Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Exact

/-- At equality all off-diagonal entries of every optimal Gram matrix
are roots of the same nonzero polynomial. -/
theorem certificate {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (_ : -1 ≤ s) (_ : s < 1)
    {N m : ℕ} {P : ℕ → ℝ[X]} (hP : ∀ k ≤ m, IsP n k (P k))
    {c : ℕ → ℝ} (c0 : 0 < c 0) (hc : ∀ k ≤ m, 0 ≤ c k) {f : ℝ[X]}
    (hf : f = ∑ k ∈ Finset.range (m + 1), C (c k) * P k)
    (neg : ∀ t : ℝ, -1 ≤ t → t ≤ s → f.eval t ≤ 0) (hit : f.eval 1 / c 0 = (N : ℝ)) :
    Set.Finite {t : ℝ | ∃ x : Fin N → E n, (∀ i, ‖x i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ s) ∧ ∃ i j, i ≠ j ∧ ⟪x i, x j⟫ = t} := by
  have ev (t : ℝ) : f.eval t = ∑ k ∈ Finset.range (m + 1), c k * (P k).eval t := by
    rw [hf, eval_finsetSum]
    simp only [eval_mul, eval_C]
  have le {k : ℕ} (hk : k ∈ Finset.range (m + 1)) : k ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpos : 0 < f.eval 1 := by
    rw [ev]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => c k * (P k).eval 1)
      (fun k hk => by rw [(hP k (le hk)).one, mul_one]; exact hc k (le hk))
      (Finset.mem_range.mpr m.succ_pos))
    rwa [(hP 0 m.zero_le).one, mul_one]
  have hnz : f ≠ 0 := by intro h; simp [h] at hpos
  apply (finite_setOfPred_isRoot hnz).subset
  rintro _ ⟨x, hx, sep, i, j, hij, rfl⟩
  -- The lower estimate is the positive-polynomial step of Packing.Delsarte.bound.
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
  let a (u v : Fin N) := f.eval ⟪x u, x v⟫
  let b (u v : Fin N) := if u = v then f.eval 1 else 0
  have cmp (u v : Fin N) : a u v ≤ b u v := by
    by_cases h : u = v
    · simp [a, b, h, hx]
    · rw [show b u v = 0 from ite_eq_right h]
      have hnorm := abs_real_inner_le_norm (x u) (x v)
      rw [hx, hx, mul_one] at hnorm
      exact neg _ (abs_le.mp hnorm).1 (sep u v h)
  have rows (u : Fin N) : ∑ v, a u v ≤ ∑ v, b u v :=
    Finset.sum_le_sum fun v _ => cmp u v
  have eq : ∑ u, ∑ v, a u v = ∑ u, ∑ v, b u v := by
    refine le_antisymm (Finset.sum_le_sum fun u _ => rows u) (le_trans ?_ lower)
    simp [b, (div_eq_iff c0.ne').mp hit]
    exact le_of_eq (by ring)
  have row := (Finset.sum_eq_sum_iff_of_le fun u _ => rows u).mp eq i (Finset.mem_univ _)
  have cell := (Finset.sum_eq_sum_iff_of_le fun v _ => cmp i v).mp row j (Finset.mem_univ _)
  exact cell.trans (ite_eq_right hij)

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Exact
