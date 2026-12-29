import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Area

open Set Filter

/-- Each point belongs to a nondegenerate straight piece of the polygon.
The two endpoint equalities are the conclusion of ana.pieces.string-exact (a). -/
def Chords (u v : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∃ a b m c : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ x ∈ Icc a b ∧
    v a = u a ∧ v b = u b ∧ EqOn v (fun y => m * y + c) (Icc a b)

private lemma below {u v : ℝ → ℝ} (h : ConcaveOn ℝ (Icc (0 : ℝ) 1) u)
    (hv : Chords u v) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : v x ≤ u x := by
  obtain ⟨a, b, m, c, ha, hab, hb, hxab, ea, eb, line⟩ := hv x hx
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  rw [line hxab]
  rw [← segment_eq_Icc hab.le] at hxab
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hxab
  have chord := h.2 ha' hb' hp hq hpq
  rw [← ea, ← eb, line (left_mem_Icc.mpr hab.le), line (right_mem_Icc.mpr hab.le)] at chord
  simp only [smul_eq_mul] at chord ⊢
  linarith [congrArg (fun z : ℝ => z * c) hpq]

/-- On a straight piece the load vanishes even at the endpoints. -/
private lemma flat {u d f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hu : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (d x) x)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt d (-f x) x)
    {a b m c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (line : EqOn u (fun y => m * y + c) (Icc a b)) :
    EqOn f (fun _ => 0) (Icc a b) := by
  have inside : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
  have slope : EqOn d (fun _ => m) (Ioo a b) := by
    intro x hx
    have hm : HasDerivAt (fun y => m * y + c) m x := by
      simpa using ((hasDerivAt_id' x).const_mul m).add_const c
    apply (hu x (inside hx)).unique
    exact hm.congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hx).mono fun _ hy => line (Ioo_subset_Icc_self hy))
  have hz : EqOn f (fun _ => 0) (Ioo a b) := by
    intro x hx
    have hzero : HasDerivAt d 0 x := (hasDerivAt_const x m).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hx).mono fun _ hy => slope hy)
    exact neg_eq_zero.mp ((hd x (inside hx)).unique hzero)
  exact hz.of_subset_closure (hf.mono (Icc_subset_Icc ha hb)) continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])

theorem comparison (u d f v : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hc : ContinuousOn u (Icc (0 : ℝ) 1))
    (hu : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (d x) x)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt d (-f x) x)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1)) (h : Chords u v) :
    (∀ x ∈ Icc (0 : ℝ) 1, v x ≤ u x) ∧
    ((∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) →
      (∫ x in (0 : ℝ)..1, v x) < ∫ x in (0 : ℝ)..1, u x) := by
  have conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) u := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := d) (f'' := fun x => -f x)
      (convex_Icc 0 1) hc
    · rw [interior_Icc]
      exact fun x hx => (hu x hx).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).hasDerivWithinAt
    · exact fun x hx => neg_nonpos.mpr (hn x (interior_subset hx))
  have le := below conc h
  refine ⟨le, ?_⟩
  rintro ⟨x, hx, ne⟩
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hv hc (fun y hy => le y (Ioc_subset_Icc_self hy)) ?_
  by_contra! hge
  obtain ⟨a, b, m, c, ha, hab, hb, hxab, _, _, line⟩ := h x hx
  apply ne
  have eq : EqOn u v (Icc a b) := by
    intro y hy
    have hy' := Icc_subset_Icc ha hb hy
    exact (hge y hy').antisymm (le y hy')
  exact flat hf hu hd ha hab hb (eq.trans line) hxab

end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Area
