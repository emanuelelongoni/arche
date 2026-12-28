import Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Shared

open Filter Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Polynomial

noncomputable def P {n : ℕ} (c : Fin n → ℝ) (t : ℝ) := t ^ n + ∑ k, c k * t ^ k.val

lemma shift {n : ℕ} (c : Fin n → ℝ) (t x : ℝ) (k : Fin n) :
    P (c + x • Pi.single k (1 : ℝ)) t = P c t + x * t ^ k.val := by
  simp [P, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, mul_ite, add_assoc]

theorem certificate {n : ℕ} (_hn : 1 ≤ n) (c : Fin n → ℝ) (r : ℝ)
    (h : P c r = 0) (hp : deriv (P c) r ≠ 0) :
    ∃ g : (Fin n → ℝ) → ℝ, g c = r ∧
      (∀ᶠ x in 𝓝 c, DifferentiableAt ℝ g x ∧ P x (g x) = 0) ∧
      ∀ k : Fin n, HasDerivAt (fun s : ℝ => g (c + s • Pi.single k (1 : ℝ)))
        (-(r ^ k.val) / deriv (P c) r) 0 := by
  have d : HasDerivAt (P c) (deriv (P c) r) r :=
    (differentiableAt_of_deriv_ne_zero hp).hasDerivAt
  obtain ⟨g, hg, near⟩ := Shared.root (fun z => P z.1 z.2) c r _ (by unfold P; fun_prop) h d hp
  refine ⟨g, hg, near, fun k => ?_⟩
  let line (s : ℝ) := c + s • Pi.single k (1 : ℝ)
  let u := g ∘ line
  have e : line 0 = c := by simp [line]
  have hu : u 0 = r := by simp [u, e, hg]
  have dl : DifferentiableAt ℝ line 0 := by unfold line; fun_prop
  have du : DifferentiableAt ℝ u 0 := (show DifferentiableAt ℝ g (line 0) by
    rw [e]; exact near.self_of_nhds.1).comp 0 dl
  have dp := (show HasDerivAt (P c) (deriv (P c) r) (u 0) by rw [hu]; exact d).comp 0 du.hasDerivAt
  have z := dp.add ((hasDerivAt_id' (0 : ℝ)).mul (du.hasDerivAt.pow k.val))
  have eq : (fun s => (P c ∘ u) s + s * u s ^ k.val) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have hl : Tendsto line (𝓝 0) (𝓝 c) := e ▸ dl.continuousAt.tendsto
    filter_upwards [hl.eventually near] with s hs
    simpa only [Function.comp_apply, u, line, shift] using hs.2
  have hz := z.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq eq)
  simp only [Pi.pow_apply, hu, zero_mul, add_zero, one_mul] at hz
  have hs : deriv u 0 = -(r ^ k.val) / deriv (P c) r := by
    rw [eq_div_iff hp]; linarith
  rw [← hs]
  exact du.hasDerivAt

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Polynomial
