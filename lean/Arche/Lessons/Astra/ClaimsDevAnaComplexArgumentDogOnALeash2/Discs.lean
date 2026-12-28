import Arche.Lessons.ComplexAnalysis.Rouche

open Metric Set Arche.Lessons.ComplexAnalysis.Argument
open Arche.Lessons.ComplexAnalysis.Rouche (rouche sumDisc boundary)
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Discs

lemma dominant {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hg : AnalyticOnNhd ℂ g (closedBall 0 r))
    (hu : ∀ z, f z = 0 ↔ z = 0)
    (hb : ∀ z ∈ sphere (0:ℂ) r, ‖g z‖ < ‖f z‖) :
    count (fun z => f z + g z) (ball 0 r) = analyticOrderNatAt f 0 ∧
    (zeros (fun z => f z + g z) (ball 0 r)).Finite ∧
    ∀ z ∈ sphere (0:ℂ) r, f z + g z ≠ 0 := by
  have hn (z) (hz : z ∈ sphere (0:ℂ) r) : f z + g z ≠ 0 := by
    simpa using boundary (hb z hz) 1
  have e : zeros (fun z => f z + g z) (ball 0 r) =
      zeros (fun z => f z + g z) (closedBall 0 r) := by
    ext z
    exact ⟨fun h => ⟨ball_subset_closedBall h.1,h.2⟩,fun h =>
      ⟨lt_of_le_of_ne (mem_closedBall.mp h.1) (fun he => hn z (mem_sphere.mpr he) h.2),h.2⟩⟩
  have co := rouche hr.le hf hg hb
  rw [sumDisc hr f hu] at co
  refine ⟨?_,e.symm ▸ finiteZeros hr.le (fun z hz => (hf z hz).add (hg z hz)) hn,hn⟩
  rw [co]
  unfold count
  rw [e]

theorem fixed (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h : ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ < 1) :
    count (fun z => f z - z) (ball 0 1) = 1 := by
  have h1 := (dominant zero_lt_one (f := fun z : ℂ => (-1)*z)
    (by intro z _; fun_prop) hf (by simp) (fun z hz => by
      simpa [norm_mul,show ‖z‖ = 1 by simpa using hz] using h z hz)).1
  rw [show (fun z : ℂ => -1*z + f z) = (fun z => f z - z) by ext1; ring] at h1
  rw [h1]
  change analyticOrderNatAt (fun z : ℂ => -1 * id z) 0 = 1
  rw [analyticOrderNatAt_fun_const_mul analyticAt_id (by norm_num : (-1:ℂ) ≠ 0)]
  simp [analyticOrderNatAt]

def poly (z : ℂ) := z^7 - 5*z^3 + 1

theorem ringCounts : count poly (ball 0 1) = 3 ∧
    count poly {z | 1 < ‖z‖ ∧ ‖z‖ < 2} = 4 := by
  classical
  have a := dominant zero_lt_one (f := fun z : ℂ => -5*z^3) (g := fun z => z^7+1)
    (by intro z _; fun_prop) (by intro z _; fun_prop) (by simp) (fun z hz => by
      refine (norm_add_le _ _).trans_lt ?_
      norm_num [norm_pow,norm_mul,show ‖z‖ = 1 by simpa using hz])
  have b := dominant (by norm_num : (0:ℝ) < 2) (f := fun z : ℂ => z^7)
    (g := fun z => -5*z^3+1) (by intro z _; fun_prop) (by intro z _; fun_prop)
    (by simp) (fun z hz => by
      refine (norm_add_le _ _).trans_lt ?_
      norm_num [norm_pow,norm_mul,show ‖z‖ = 2 by simpa using hz])
  have v : analyticOrderNatAt (fun z : ℂ => -5*z^3) 0 = 3 := by
    rw [analyticOrderNatAt_fun_const_mul (by fun_prop) (by norm_num : (-5:ℂ) ≠ 0)]
    change analyticOrderNatAt ((id : ℂ → ℂ)^3) 0 = 3
    simp [analyticOrderNatAt,analyticOrderAt_pow analyticAt_id]
  have w : analyticOrderNatAt (fun z : ℂ => z^7) 0 = 7 := by
    change analyticOrderNatAt ((id : ℂ → ℂ)^7) 0 = 7
    simp [analyticOrderNatAt,analyticOrderAt_pow analyticAt_id]
  rw [v,show (fun z : ℂ => -5*z^3+(z^7+1)) = poly by ext1; unfold poly; ring] at a
  rw [w,show (fun z : ℂ => z^7+(-5*z^3+1)) = poly by ext1; unfold poly; ring] at b
  refine ⟨a.1,?_⟩
  have e : zeros poly {z | 1 < ‖z‖ ∧ ‖z‖ < 2} =
      zeros poly (ball 0 2) \ zeros poly (ball 0 1) := by
    ext z
    have hn : ‖z‖ = 1 → poly z ≠ 0 := fun hz => by
      rw [show poly z = -5*z^3+(z^7+1) by unfold poly; ring]
      exact a.2.2 z (by simpa using hz)
    simp only [zeros,mem_ofPred_eq,Set.mem_sdiff,mem_ball,dist_zero_right]
    grind
  have sub : a.2.1.toFinset ⊆ b.2.1.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz ⊢
    exact ⟨ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz.1,hz.2⟩
  have h := Finset.sum_sdiff sub (f := fun z => analyticOrderNatAt poly z)
  have h1 := a.1
  have h2 := b.1
  unfold count at h1 h2 ⊢
  rw [dite_eq_left a.2.1] at h1
  rw [dite_eq_left b.2.1] at h2
  rw [e,dite_eq_left b.2.1.sdiff,Set.Finite.toFinset_sdiff b.2.1 a.2.1]
  omega
end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Discs
