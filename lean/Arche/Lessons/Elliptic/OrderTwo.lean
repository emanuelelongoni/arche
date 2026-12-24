import Mathlib
import Arche.Lessons.Elliptic.Liouville

/-!
Weierstrass's function `℘` is elliptic of order two (`ana.elliptic.weierstrass`), so by
`ana.elliptic.liouville` (c) it takes every value twice in a parallelogram. This gives the zeros of
`℘ - ℘(u)`, which the proofs of `ana.elliptic.equation` and `ana.elliptic.field` use.
-/

open Filter Set Topology PeriodPair
noncomputable section
namespace Arche.Lessons.Elliptic.OrderTwo
open GoodCorner ResidueSum CountValues

variable (L : PeriodPair) {u w z c : ℂ}

/-- `℘` is an elliptic function. -/
lemma ellP : IsElliptic L ℘[L] where
  holo z := by
    by_cases h : z ∈ L.lattice
    · refine .inr ⟨L.meromorphic_weierstrassP z, ?_⟩
      rw [L.order_weierstrassP z h]
      decide
    · exact .inl (L.analyticOnNhd_weierstrassP z h)
  periodic z _ w hw := L.weierstrassP_add_coe z ⟨w, hw⟩

lemma pole (h : z ∈ L.lattice) : poleOrder ℘[L] z = 2 := by
  rw [poleOrder, L.order_weierstrassP z h]
  rfl

lemma no_pole (h : z ∉ L.lattice) : poleOrder ℘[L] z = 0 :=
  Nat.eq_zero_of_not_pos fun p => absurd
    (L.analyticOnNhd_weierstrassP z h).meromorphicOrderAt_nonneg (not_le.mpr (poleOrder_pos.mp p))

/-- `℘` is not constant, because it has a pole. -/
lemma not_const : ¬ ∃ k, ∀ z, ℘[L] z = k := by
  rintro ⟨k, hk⟩
  have an : AnalyticAt ℂ ℘[L] 0 := by
    rw [show ℘[L] = fun _ => k from funext hk]
    exact analyticAt_const
  exact L.not_continuousAt_weierstrassP 0 (zero_mem _) an.continuousAt

/-- The order is two: there is one lattice point in `P_a`, a double pole. -/
lemma order_two (a : ℂ) : order L ℘[L] a = 2 := by
  rw [order_cell, finsum_mem_eq_sum_of_inter_support_eq (t := {rep L a 0})]
  · rw [Finset.sum_singleton, pole]
    simpa using rep_sub (L := L) (a := a) 0
  ext z
  simp only [mem_inter_iff, Function.mem_support, Finset.coe_singleton, mem_singleton_iff]
  refine and_congr_left fun k => ?_
  have hz : z ∈ L.lattice := by
    by_contra n
    exact k (no_pole L n)
  refine ⟨fun h => cell_unique h (rep_mem 0) ?_, fun h => h ▸ rep_mem 0⟩
  exact sub_mem hz (by simpa using rep_sub (L := L) (a := a) 0)

/-- The order of the zero of `℘ - c` at `z`. -/
def M (c z : ℂ) : ℕ := zeroOrder (fun y => ℘[L] y - c) z

variable {L}

lemma M_periodic (h : w ∈ L.lattice) : M L c (z+w) = M L c z := by
  unfold M zeroOrder
  rw [(sub_const (ellP L) c).germ.order h]

lemma M_rep (z : ℂ) : M L c (rep L 0 z) = M L c z := by
  have := M_periodic (c := c) (z := z) (rep_sub (L := L) (a := 0) z)
  rwa [add_sub_cancel] at this

/-- `℘ - c` has two zeros in `P_0`, counted with their orders, so finitely many points of `P_0`
have together at most two. -/
lemma M_le (c : ℂ) (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ cell L 0) : ∑ z ∈ T, M L c z ≤ 2 := by
  classical
  have nt := order_ne_top (ellP L) (not_const L) c
  have two : ∑ᶠ z ∈ cell L 0, M L c z = 2 := by
    unfold M
    rw [sum_orders (sub_const (ellP L) c).germ nt 0, ← order_two L 0, order_cell]
    simp only [pole_sub (ellP L) c]
  have fin : (cell L 0 ∩ Function.support (M L c)).Finite := by
    refine (cell_finite (order_sparse (sub_const (ellP L) c).mer nt) L 0).subset
      fun z hz => ⟨order_support fun e => hz.2 ?_, hz.1⟩
    dsimp only at e
    rw [M, zeroOrder, e]
    rfl
  rw [← two, finsum_mem_eq_sum_of_inter_support_eq (t := fin.toFinset ∪ T)]
  · exact Finset.sum_le_sum_of_subset Finset.subset_union_right
  · ext z
    simp only [mem_inter_iff, Finset.coe_union, fin.coe_toFinset, mem_union]
    exact ⟨fun k => ⟨.inl k, k.2⟩, fun k => ⟨k.1.elim (·.1) (hT z), k.2⟩⟩

lemma M_pos (hz : z ∉ L.lattice) : 1 ≤ M L c z ↔ ℘[L] z = c := by
  rw [Nat.one_le_iff_ne_zero, M, (zeroOrder_value (ellP L) (not_const L) c z).1]
  exact and_iff_right (L.analyticOnNhd_weierstrassP z hz)

/-- A zero of the derivative counts twice. -/
lemma M_double (hz : z ∉ L.lattice) (h : ℘[L] z = c) (d : ℘'[L] z = 0) : 2 ≤ M L c z := by
  have an := L.analyticOnNhd_weierstrassP z hz
  obtain ⟨e, nt⟩ := (zeroOrder_value (ellP L) (not_const L) c z).2 an
  have : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun y => ℘[L] y - c) z := by
    have as : AnalyticAt ℂ (fun y => ℘[L] y - c) z := an.sub analyticAt_const
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero as]
    intro i hi
    interval_cases i
    · simpa [sub_eq_zero] using h
    · rw [iteratedDeriv_one, deriv_sub_const, L.deriv_weierstrassP, d]
  rw [M, e]
  rw [← Nat.cast_analyticOrderNatAt nt] at this
  exact_mod_cast this

/-- As `℘'` is odd, `℘'(η) = -℘'(-η) = -℘'(η)` for `2η ∈ Λ`. -/
lemma half_zero (h : u + u ∈ L.lattice) : ℘'[L] u = 0 := by
  have hp := L.derivWeierstrassP_add_coe (-u) ⟨_, h⟩
  change ℘'[L] (-u + (u + u)) = _ at hp
  rw [neg_add_cancel_left, L.derivWeierstrassP_neg] at hp
  exact CharZero.eq_neg_self_iff.mp hp

lemma rep_eq {a : ℂ} : rep L a z = rep L a w ↔ z - w ∈ L.lattice := by
  constructor
  · intro h
    have := sub_mem (rep_sub (L := L) (a := a) w) (rep_sub (a := a) z)
    rw [h] at this
    simpa using this
  · intro h
    refine cell_unique (rep_mem z) (rep_mem w) ?_
    convert add_mem (sub_mem (rep_sub (L := L) (a := a) z) (rep_sub (a := a) w)) h using 1
    ring

/-- If `2u ∈ Λ`, then `℘ - ℘(u)` has a double zero at `u` and no zeros in other classes. -/
lemma double (hu : u ∉ L.lattice) (h : u + u ∈ L.lattice) :
    M L (℘[L] u) u = 2 ∧ ∀ z ∉ L.lattice, ℘[L] z = ℘[L] u → z - u ∈ L.lattice := by
  have m2 := M_double hu rfl (half_zero h)
  refine ⟨le_antisymm ?_ m2, fun z hz e => ?_⟩
  · simpa [M_rep] using M_le (L := L) (℘[L] u) {rep L 0 u} (by simpa using rep_mem u)
  · by_contra n
    have k := M_le (L := L) (℘[L] u) {rep L 0 z, rep L 0 u} (by
      simpa using ⟨rep_mem z, rep_mem u⟩)
    rw [Finset.sum_pair (mt rep_eq.mp n), M_rep, M_rep] at k
    have := (M_pos hz).mpr e
    omega

/-- If `2u ∉ Λ`, then `℘ - ℘(u)` has simple zeros at `u` and `-u`, and no zeros in other
classes. -/
lemma simple (hu : u ∉ L.lattice) (h : u + u ∉ L.lattice) :
    M L (℘[L] u) u = 1 ∧ M L (℘[L] u) (-u) = 1 ∧
      ∀ z ∉ L.lattice, ℘[L] z = ℘[L] u → z - u ∈ L.lattice ∨ z + u ∈ L.lattice := by
  have hn : -u ∉ L.lattice := by simpa using hu
  have m1 := (M_pos hu).mpr rfl
  have m2 := (M_pos hn).mpr (L.weierstrassP_neg u)
  have ne : rep L 0 u ≠ rep L 0 (-u) := mt rep_eq.mp (by simpa using h)
  have k := M_le (L := L) (℘[L] u) {rep L 0 u, rep L 0 (-u)} (by
    simpa using ⟨rep_mem u, rep_mem (-u)⟩)
  rw [Finset.sum_pair ne, M_rep, M_rep] at k
  refine ⟨by omega, by omega, fun z hz e => ?_⟩
  by_contra n
  push Not at n
  have k := M_le (L := L) (℘[L] u) {rep L 0 z, rep L 0 u, rep L 0 (-u)} (by
    simpa using ⟨rep_mem z, rep_mem u, rep_mem (-u)⟩)
  have n1 := mt (rep_eq (L := L) (a := 0) (z := z) (w := u)).mp n.1
  have n2 := mt (rep_eq (L := L) (a := 0) (z := z) (w := -u)).mp (by simpa using n.2)
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair ne, M_rep, M_rep, M_rep] at k
  have := (M_pos hz).mpr e
  omega

end Arche.Lessons.Elliptic.OrderTwo
