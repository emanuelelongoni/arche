import Mathlib

namespace Arche.Lessons.Astra.ClaimsOneArgument1.Threshold

open Polynomial
noncomputable section

def poly (u : List ℕ) (t : ℝ) : ℝ := u.foldr (fun a r => (a:ℝ) + t*r) 0

private theorem encode (p : ℤ[X]) :
    ∃ u v : List ℕ, ∀ t : ℝ, poly u t - poly v t = aeval t p := by
  by_cases hp : p = 0
  · exact ⟨[], [], by simp [hp, poly]⟩
  obtain ⟨u,v,he⟩ := encode p.divX
  let a := p.coeff 0
  refine ⟨a.toNat :: u, (-a).toNat :: v, fun t => ?_⟩
  have ha : (a.toNat : ℝ) - ((-a).toNat : ℝ) = (a : ℝ) := by
    exact_mod_cast (show (a.toNat : ℤ) - (-a).toNat = a by omega)
  change (a.toNat : ℝ) + t * poly u t - (((-a).toNat : ℝ) + t * poly v t) = _
  conv => rhs; rw [← divX_mul_X_add p, map_add, map_mul, aeval_X, aeval_C]
  change _ = aeval t p.divX * t + (a : ℝ)
  linear_combination ha + t * he t
termination_by p.degree
decreasing_by exact degree_divX_lt hp

private theorem simple (x : ℝ) (hx : IsAlgebraic ℤ x) :
    ∃ p : ℤ[X], aeval x p = 0 ∧ 0 < aeval x p.derivative := by
  classical
  have ex : ∃ n : ℕ, ∃ p : ℤ[X], p.natDegree = n ∧ p ≠ 0 ∧ aeval x p = 0 := by
    obtain ⟨p,hp,he⟩ := hx
    exact ⟨_, p, rfl, hp, he⟩
  obtain ⟨p, hn, hp, he⟩ := Nat.find_spec ex
  have hd : p.natDegree ≠ 0 := by
    intro h
    have hc := eq_C_of_natDegree_eq_zero h
    rw [hc, aeval_C] at he
    have hz : p.coeff 0 = 0 := by
      change (p.coeff 0 : ℝ) = 0 at he
      exact_mod_cast he
    exact hp (hc.trans (by simp [hz]))
  have hne : aeval x p.derivative ≠ 0 := by
    intro h
    exact Nat.find_min ex ((natDegree_derivative_lt hd).trans_eq hn)
      ⟨p.derivative, rfl, derivative_ne_zero.mpr hd, h⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨-p, by simp [he], by simpa using h⟩
  · exact ⟨p, he, h⟩

theorem threshold (x : ℝ) (hx : IsAlgebraic ℤ x) :
    ∃ u v : List ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t-x| < δ →
      (poly u t < poly v t ↔ t < x) := by
  obtain ⟨p, hp, hd⟩ := simple x hx
  obtain ⟨u,v,he⟩ := encode p
  rw [← eval_map_algebraMap] at hp
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hp
  rw [← eval_map_algebraMap, ← derivative_map, hq] at hd
  have hqx : 0 < q.eval x := by simpa using hd
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (q.continuous.continuousAt.eventually (lt_mem_nhds hqx))
  refine ⟨u,v,δ,hδ,fun t ht => ?_⟩
  have htq : 0 < q.eval t := h (by rwa [Real.dist_eq])
  rw [← sub_neg, he, ← eval_map_algebraMap, hq, eval_mul, eval_sub, eval_X, eval_C]
  constructor
  · intro hh
    by_contra! hle
    exact hh.not_ge (mul_nonneg (sub_nonneg.mpr hle) htq.le)
  · intro hlt
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) htq

end
end Arche.Lessons.Astra.ClaimsOneArgument1.Threshold
