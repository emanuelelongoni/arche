import Arche.Lessons.Astra.GeoCurvesCurves1.Local

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Branches
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves
open Arche.Lessons.PlaneFlows.Shared
variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

variable {l r : ℝ} {k : ℂ}

def branch (γ : ℝ → ℂ) (a l r b : ℝ) (k w : ℂ) :=
  (2 * π * I)⁻¹ * (arcInt γ (deriv γ) a l w +
    (log (k * (γ r - w)) - log (k * (γ l - w))) + arcInt γ (deriv γ) r b w)

lemma cont (p : Closed γ a b) (al : a < l) (lr : l < r) (rb : r < b)
    (left : w ∉ trace γ a l) (right : w ∉ trace γ r b)
    (kl : k * (γ l - w) ∈ slitPlane) (kr : k * (γ r - w) ∈ slitPlane) :
    ContinuousAt (branch γ a l r b k) w := by
  have q (t : ℝ) : ContinuousAt (fun z => k * (γ t - z)) w := by fun_prop
  have c1 := Local.contArc p le_rfl al.le (lr.trans rb).le left
  have c2 := Local.contArc p (al.trans lr).le rb.le le_rfl right
  exact continuousAt_const.mul ((c1.add (((q r).clog kr).sub ((q l).clog kl))).add c2)

lemma agree (p : Closed γ a b) (al : a < l) (lr : l < r) (rb : r < b)
    (arc : Arc γ (deriv γ) l r) (left : w ∉ trace γ a l) (right : w ∉ trace γ r b)
    (hk : k ≠ 0) (hs : ∀ t ∈ Icc l r, k * (γ t - w) ∈ slitPlane) :
    w ∉ trace γ a b ∧ wind γ a b w = branch γ a l r b k w := by
  have off : w ∉ trace γ a b := by
    rintro ⟨t, ht, e⟩
    rcases le_or_gt t l with h|h
    · exact left ⟨t,⟨ht.1,h⟩,e⟩
    rcases le_or_gt r t with h'|h'
    · exact right ⟨t,⟨h',ht.2⟩,e⟩
    have := hs t ⟨h.le,h'.le⟩
    simp [e] at this
  refine ⟨off, ?_⟩
  let f := fun t => (γ t - w)⁻¹ * deriv γ t
  have i : IntervalIntegrable f volume a b := integrable p (inverseCont p off)
  have part (x y : ℝ) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b) :
      IntervalIntegrable f volume x y :=
    i.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (regular p).1]; exact Icc_subset_Icc h1 h3)
  have e (x y : ℝ) : arcInt γ (deriv γ) x y w = ∫ t in x..y, f t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [f]
    rw [div_eq_mul_inv, mul_comm]
  rw [branch, ← arc.primitive hk hs, e, e, e, intervalIntegral.integral_add_adjacent_intervals
    (part a l le_rfl al.le (lr.trans rb).le) (part l r al.le lr.le rb.le),
    intervalIntegral.integral_add_adjacent_intervals (part a r le_rfl (al.trans lr).le rb.le)
      (part r b (al.trans lr).le rb.le le_rfl)]
  rfl

lemma limitGap (hr : 0 < ((γ r - w) / z).re) (hl : ((γ l - w) / z).re < 0) :
    branch γ a l r b (I / z) w - branch γ a l r b (-I / z) w = 1 := by
  have e1 (u : ℂ) : I / z * u = I * (u / z) := by ring
  have e2 (u : ℂ) : -I / z * u = -I * (u / z) := by ring
  simp only [branch, e1, e2]
  rw [← mul_sub, ← inv_mul_cancel₀ two_pi_I_ne_zero]
  congr 1
  linear_combination log_right hr - log_left hl

lemma discrete {m n : ℂ} (hm : ∃ i : ℤ, m = i) (hn : ∃ j : ℤ, n = j)
    (lt : dist (m - n) 1 < 1) : m - n = 1 := by
  obtain ⟨i,rfl⟩ := hm
  obtain ⟨j,rfl⟩ := hn
  rw [Complex.dist_eq, ← Int.cast_sub, ← Int.cast_one (R := ℂ), ← Int.cast_sub,
    Complex.norm_intCast] at lt
  have h : |i - j - 1| < 1 := by exact_mod_cast lt
  rw [Int.abs_lt_one_iff, sub_eq_zero] at h
  exact_mod_cast h
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Branches

