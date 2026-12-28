import Mathlib
import Arche.Lessons.Next.N9Scalars.Factorials

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Circle
open Arche.Lessons.Next.N9Scalars.Factorials
noncomputable section

abbrev C := AddCircle (1 : ℚ)

private theorem torsion (x : C) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have e : addOrderOf (q : C) = q.den := by
      simpa using AddCircle.addOrderOf_coe_rat (q := q) (p := (1 : ℚ))
    rw [← e]
    exact addOrderOf_nsmul_eq_zero _

private def gen (n : ℕ) : C := ↑(1 / (n:ℚ) : ℚ)

private theorem order {n : ℕ} (hn : 0 < n) : addOrderOf (gen n) = n :=
  AddCircle.addOrderOf_period_div hn

private theorem multiple {n : ℕ} (hn : 0 < n) {x : C} (hx : n • x = 0) :
    ∃ k : ℕ, x = k • gen n := by
  obtain ⟨k,_,rfl⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hx
  refine ⟨k, ?_⟩
  unfold gen
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one, mul_one_div]

private theorem commute (f g : C →+ C) (x : C) : f (g x) = g (f x) := by
  obtain ⟨n,hn,hx⟩ := torsion x
  have he : n • gen n = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (order hn).dvd
  obtain ⟨k,rfl⟩ := multiple hn hx
  obtain ⟨r,hr⟩ := multiple hn (x := f (gen n)) (by rw [← map_nsmul, he, map_zero])
  obtain ⟨s,hs⟩ := multiple hn (x := g (gen n)) (by rw [← map_nsmul, he, map_zero])
  rw [map_nsmul, map_nsmul, map_nsmul, map_nsmul, hs, hr, map_nsmul, map_nsmul, hs, hr,
    smul_comm s r]

private def factorialMap : C →+ C where
  toFun := t
  map_zero' := by simp [t]
  map_add' x y := by
    obtain ⟨m,hm,hx⟩ := torsion x
    obtain ⟨n,hn,hy⟩ := torsion y
    have h : 0 < m*n := mul_pos hm hn
    have h1 : (m*n) • x = 0 := by rw [mul_comm, mul_smul, hx, smul_zero]
    have h2 : (m*n) • y = 0 := by rw [mul_smul, hy, smul_zero]
    rw [t_eq h h1, t_eq h h2, t_eq h (show (m*n) • (x+y) = 0 by rw [smul_add, h1, h2, add_zero]),
      smul_add]

-- Testing an integer on the order-n generator forces it to act the same way
-- on every element killed by n, in particular on all finite groups.
private theorem noninteger : ¬ ∃ N : ℤ, ∀ x : C, factorialMap x = N • x := by
  rintro ⟨N,h⟩
  apply no_integer
  refine ⟨N, ?_⟩
  intro A _ _ a
  obtain ⟨n,hn,ha⟩ := exists_killer a
  have he : n • gen n = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (order hn).dvd
  have ht : t (gen n) = N • gen n := h _
  rw [t_eq hn he, ← natCast_zsmul, ← sub_eq_zero, ← sub_smul,
    ← addOrderOf_dvd_iff_zsmul_eq_zero, order hn] at ht
  rw [t_eq hn ha, ← natCast_zsmul, ← sub_eq_zero, ← sub_smul,
    ← addOrderOf_dvd_iff_zsmul_eq_zero]
  exact (Int.natCast_dvd_natCast.mpr (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)).trans ht

theorem certificate :
    (∀ f g : C →+ C, ∀ x, f (g x) = g (f x)) ∧
    (∀ x : C, {k : ℕ | k.factorial • x ≠ 0}.Finite) ∧
    ∃ h : C →+ C, (∀ x, h x = ∑ᶠ k : ℕ, k.factorial • x) ∧
      ¬ ∃ N : ℤ, ∀ x, h x = N • x := by
  refine ⟨commute, ?_, factorialMap, fun _ => rfl, noninteger⟩
  intro x
  obtain ⟨n,hn,hx⟩ := torsion x
  exact (Set.finite_lt_nat n).subset fun k hk => not_le.mp fun h => hk (term_zero hn hx h)

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Circle
