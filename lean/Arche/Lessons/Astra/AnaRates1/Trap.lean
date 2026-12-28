import Mathlib

namespace Arche.Lessons.Astra.AnaRates1.Trap

open Set Metric

/-- The energy identity propagates locally. At either endpoint of the
potential well it would force the kinetic energy to be negative. -/
lemma confined {V F x v : ℝ → ℝ} {r h : ℝ} (hh : |h| < r)
    (lo : V h < V (-r)) (hi : V h < V r)
    (d : ∀ y, |y| ≤ r → HasDerivAt V (F y) y)
    (x0 : x 0 = h) (v0 : v 0 = 0) (dx : ∀ t, HasDerivAt x (v t) t)
    (cv : Continuous v) (dv : ∀ t, |x t| ≤ r → HasDerivAt v (-F (x t)) t) :
    ∀ t, |x t| < r ∧ v t ^ 2 / 2 + V (x t) = V h := by
  let E := fun t => v t ^ 2 / 2 + V (x t)
  let S := {t | |x t| ≤ r ∧ E t = V h}
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have energy (t : ℝ) (ht : |x t| ≤ r) : HasDerivAt E 0 t := by
    refine ((((dv t ht).pow 2).div_const 2).add ((d _ ht).comp t (dx t))).congr_deriv ?_
    ring
  have inside {t : ℝ} (ht : t ∈ S) : |x t| < r := by
    have le : V (x t) ≤ V h := by
      rw [← ht.2]
      exact le_add_of_nonneg_left (by positivity)
    apply lt_of_le_of_ne ht.1
    intro he
    rcases le_total 0 (x t) with hp | hn
    · rw [abs_of_nonneg hp] at he
      exact hi.not_ge (he ▸ le)
    · rw [abs_of_nonpos hn, neg_eq_iff_eq_neg] at he
      exact lo.not_ge (he ▸ le)
  have closed : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htr : |x t| ≤ r := closure_minimal
      (show S ⊆ {s | |x s| ≤ r} from fun _ h => h.1)
      (isClosed_le cx.abs continuous_const) ht
    have c : ContinuousAt E t :=
      ((cv.continuousAt.pow 2).div_const 2).add ((d _ htr).continuousAt.comp cx.continuousAt)
    have sub : E '' S ⊆ {V h} := by rintro _ ⟨s, hs, rfl⟩; exact hs.2
    exact ⟨htr, closure_minimal sub isClosed_singleton (mem_closure_image c ht)⟩
  have opened : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun t ht => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp
      (isOpen_lt cx.abs (continuous_const (y := r))) t (inside ht)
    have dz (s : ℝ) (hs : s ∈ ball t ε) := energy s (le_of_lt (hb hs))
    refine ⟨ε, hε, fun s hs => ⟨le_of_lt (hb hs), ?_⟩⟩
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun u hu => (dz u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (dz u hu).deriv) hs (mem_ball_self hε)).trans ht.2
  have start : (0 : ℝ) ∈ S := by simp [S, E, x0, v0, hh.le]
  have all : S = univ := IsClopen.eq_univ ⟨closed, opened⟩ ⟨0, start⟩
  intro t
  have ht : t ∈ S := all.symm ▸ mem_univ t
  exact ⟨inside ht, ht.2⟩

end Arche.Lessons.Astra.AnaRates1.Trap
