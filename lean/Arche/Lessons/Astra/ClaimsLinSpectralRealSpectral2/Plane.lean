import Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Plane
open Matrix Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation

theorem rational : ¬ ∃ (v : Fin 2 → ℚ) (a : ℚ), v ≠ 0 ∧ !![1, 1; 1, -1] *ᵥ v = a • v := by
  rintro ⟨v,a,hv,h⟩
  exact noRat a (square (v := v) hv h)

noncomputable def A (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 0 + 4*v 1,v 0 + v 1]
noncomputable def form (g : ℝ) (x y : Fin 2 → ℝ) := x 0 * y 0 + g * x 1 * y 1

theorem weighted (g : ℝ) (_hg : 0 < g) :
    ((∀ x y, form g (A x) y = form g x (A y)) ↔ g = 4) ∧
    A ![2,1] = (3:ℝ) • ![2,1] ∧ A ![2,-1] = (-1:ℝ) • ![2,-1] ∧
    form 4 ![2,1] ![2,-1] = 0 := by
  refine ⟨⟨fun h => ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [form,A] using h ![1,0] ![0,1]
  · rintro rfl x y
    simp [form,A]
    ring
  · ext i; fin_cases i <;> norm_num [A]
  · ext i; fin_cases i <;> norm_num [A]
  · norm_num [form]

noncomputable def Q (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 1, -v 0]

theorem signs :
    (∀ x y, form (-1) (Q x) y = form (-1) x (Q y)) ∧
    (¬ ∃ (x : Fin 2 → ℝ) (a : ℝ), x ≠ 0 ∧ Q x = a • x) ∧
    ∀ b : ℝ, ∃ x, form (-1) x x = 1 ∧ b < ‖x‖ ∧ b < form (-1) (Q x) x := by
  refine ⟨fun x y => ?_, ?_, fun b => ?_⟩
  · simp [form,Q]; ring
  · rintro ⟨x,a,hx,e⟩
    have p : x 1 = a * x 0 := congrFun e 0
    have q : -x 0 = a * x 1 := congrFun e 1
    have z : (1 + a^2)*x 0 = 0 := by rw [p] at q; linarith
    have h := (mul_eq_zero.mp z).resolve_left (by positivity)
    apply hx
    ext i; fin_cases i <;> simp [p,h]
  · let t := |b| + 1
    let s := Real.sqrt (1+t^2)
    have ht : 0 < t := by unfold t; positivity
    have hb : b < t := by unfold t; linarith [le_abs_self b]
    have hs : s^2 = 1+t^2 := Real.sq_sqrt (by positivity)
    have h1 : 1 ≤ s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg _]
    refine ⟨![s,t], ?_, ?_, ?_⟩
    · simp [form]; nlinarith
    · exact hb.trans_le ((le_abs_self t).trans (norm_le_pi_norm ![s,t] 1))
    · simp [form,Q]; nlinarith

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Plane
