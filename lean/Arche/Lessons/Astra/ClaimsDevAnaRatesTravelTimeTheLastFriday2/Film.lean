import Mathlib

open Set Filter Real Polynomial
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Film

def Follows (p : ℝ[X]) (x : ℝ → ℝ) : Prop := ∀ t, HasDerivAt x (p.eval (x t)) t

/-- The velocity times an integrating factor is constant, including at a possible zero. -/
theorem one_way {p : ℝ[X]} {x : ℝ → ℝ} (h : Follows p x) :
    (∀ t, x t = x 0) ∨ StrictMono x ∨ StrictAnti x := by
  let a := fun t => p.derivative.eval (x t)
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have ha : Continuous a := p.derivative.continuous.comp hc
  let g := fun t => ∫ s in (0:ℝ)..t, a s
  have dg (t) : HasDerivAt g (a t) t := intervalIntegral.integral_hasDerivAt_right
    (ha.intervalIntegrable _ _) ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  let w := fun t => p.eval (x t) * exp (-g t)
  have dw (t) : HasDerivAt w 0 t := by
    refine (((p.hasDerivAt (x t)).comp t (h t)).mul (dg t).neg.exp).congr_deriv ?_
    dsimp [a]
    ring
  have fixed (t) : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s => (dw s).differentiableAt) (fun s => (dw s).deriv) t 0
  rcases lt_trichotomy (w 0) 0 with hn|hz|hp
  · right; right
    apply strictAnti_of_deriv_neg
    intro t
    rw [(h t).deriv]
    exact neg_of_mul_neg_left ((fixed t).trans_lt hn) (exp_pos _).le
  · left
    refine fun t => is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => ?_) t 0
    rw [(h s).deriv]
    exact (mul_eq_zero.mp ((fixed s).trans hz)).resolve_right (exp_pos _).ne'
  · right; left
    apply strictMono_of_deriv_pos
    intro t
    rw [(h t).deriv]
    exact pos_of_mul_pos_left (hp.trans_eq (fixed t).symm) (exp_pos _).le

def Turns (x : ℝ → ℝ) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧
    ((x a < x b ∧ x c < x b) ∨ (x b < x a ∧ x b < x c))

theorem what_one_film_shows :
    (∀ (p : ℝ[X]) (x : ℝ → ℝ), Follows p x →
      ((∀ t, x t = x 0) ∨ StrictMono x ∨ StrictAnti x) ∧
      (¬ ∃ a b c, a < b ∧ b < c ∧ x a < 5 ∧ x b = 5 ∧ x c < 5) ∧
      ((∀ t ≥ 7, x t = x 7) → ∀ t, x t = x 7) ∧ ¬ Turns x) ∧
    (∃ x, Follows (X * (1 - X)) x ∧ Tendsto x atBot (𝓝 0) ∧ Tendsto x atTop (𝓝 1) ∧
      StrictMono x ∧ (∀ t, x t ∈ Ioo (0:ℝ) 1) ∧ Tendsto (deriv x) atTop (𝓝 0)) := by
  constructor
  · intro p x h
    have way := one_way h
    have no : ¬ Turns x := by
      rintro ⟨a,b,c,ab,bc,up|down⟩ <;> rcases way with e|e|e
      · exact up.1.ne ((e a).trans (e b).symm)
      · exact (e bc).not_ge up.2.le
      · exact (e ab).not_ge up.1.le
      · exact down.1.ne ((e b).trans (e a).symm)
      · exact (e ab).not_ge down.1.le
      · exact (e bc).not_ge down.2.le
    refine ⟨way,?_,?_,no⟩
    · rintro ⟨a,b,c,ab,bc,ha,hb,hc⟩
      exact no ⟨a,b,c,ab,bc,Or.inl ⟨ha.trans_eq hb.symm,hc.trans_eq hb.symm⟩⟩
    · intro rest t
      rcases way with e|e|e
      · exact (e t).trans (e 7).symm
      · exact ((e (show (7:ℝ) < 8 by norm_num)).ne' (rest 8 (by norm_num))).elim
      · exact ((e (show (7:ℝ) < 8 by norm_num)).ne (rest 8 (by norm_num))).elim
  · refine ⟨sigmoid,fun t => ?_,tendsto_sigmoid_atBot,tendsto_sigmoid_atTop,
      sigmoid_strictMono,fun t => ⟨sigmoid_pos t,sigmoid_lt_one t⟩,?_⟩
    · simpa using hasDerivAt_sigmoid t
    · rw [deriv_sigmoid]
      simpa using tendsto_sigmoid_atTop.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub
        tendsto_sigmoid_atTop)

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Film
