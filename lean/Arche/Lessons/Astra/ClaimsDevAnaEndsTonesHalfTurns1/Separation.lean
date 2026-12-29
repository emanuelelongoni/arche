import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Comparison

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Separation
open Set Filter Topology Comparison

/-- The two zeros need not be consecutive: where v vanishes its flux is nonzero. -/
theorem between {u U v V Q : ℝ → ℝ} {L : ℝ}
    (cq : ContinuousOn Q (Icc 0 1)) (gt : ∀ t ∈ Icc (0:ℝ) 1, L < Q t)
    (du : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (U t / (1/7+t)) (Icc 0 1) t)
    (dU : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt U (-Q t * u t) (Icc 0 1) t)
    (dv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt v (V t / (1/7+t)) (Icc 0 1) t)
    (dV : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt V (-L * v t) (Icc 0 1) t)
    (nu : ∃ t ∈ Icc (0:ℝ) 1, u t ≠ 0) (nv : ∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0)
    {x y : ℝ} (ax : 0 ≤ x) (xy : x < y) (yb : y ≤ 1)
    (vx : v x = 0) (vy : v y = 0) : ∃ z ∈ Ioo x y, u z = 0 := by
  let p (t : ℝ) := 1/7+t
  have cp : ContinuousOn p (Icc 0 1) := by unfold p; fun_prop
  have pp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < p t := by unfold p; linarith [ht.1]
  by_contra! un
  have sub : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ax yb
  let F (t : ℝ) := v t * V t - v t ^ 2 / u t * U t
  have ends (t : ℝ) (ht : t ∈ Icc x y) (vz : v t = 0) :
      Tendsto F (𝓝[Ioo x y] t) (𝓝 0) := by
    have H := sub ht
    have e := tip xy ht vz ((du t H).mono sub) ((dv t H).mono sub) (simple (L := 1) H cp cq pp du (fun t ht => by simpa using dU t ht) nu)
    have j := Ioo_subset_Icc_self.trans sub
    have lim := (((dv t H).continuousWithinAt.mono j).tendsto.mul
      ((dV t H).continuousWithinAt.mono j).tendsto).sub
      (e.mul ((dU t H).continuousWithinAt.mono j).tendsto)
    simpa only [vz,zero_mul,sub_zero] using lim
  obtain ⟨z,hz,zero⟩ := exists_deriv_eq_zero' xy
    (by rw [← nhdsWithin_Ioo_eq_nhdsGT xy]; exact ends x (left_mem_Icc.mpr xy.le) vx : Tendsto F (𝓝[>] x) (𝓝 0))
    (by rw [← nhdsWithin_Ioo_eq_nhdsLT xy]; exact ends y (right_mem_Icc.mpr xy.le) vy)
  have H := sub (Ioo_subset_Icc_self hz)
  have nb : Icc (0:ℝ) 1 ∈ 𝓝 z := Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2) sub
  have e := (((dv z H).hasDerivAt nb).mul ((dV z H).hasDerivAt nb)).sub
    (((((dv z H).hasDerivAt nb).pow 2).div ((du z H).hasDerivAt nb) (un z hz)).mul
      ((dU z H).hasDerivAt nb))
  have ppz := pp z H
  have nzu := un z hz
  have ident : deriv F z = (Q z-L) * v z ^ 2 + p z * (V z / p z - (v z / u z) * (U z / p z)) ^ 2 := by
    change deriv (v * V - v ^ 2 / u * U) z = _
    rw [e.deriv]
    simp only [Pi.pow_apply,Pi.div_apply]
    unfold p at ppz ⊢
    field_simp
    ring
  rw [ident] at zero
  by_cases vz : v z = 0
  · have sv := simple (L := L) (w := fun _ => 1) H cp continuousOn_const pp dv
      (fun r hr => by simpa using dV r hr) nv vz
    simp only [vz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,zero_mul,
      sub_zero,zero_add] at zero
    exact (mul_pos ppz (sq_pos_of_ne_zero sv)).ne' zero
  · exact (add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (gt z H)) (sq_pos_of_ne_zero vz))
      (mul_nonneg ppz.le (sq_nonneg _))).ne' zero

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Separation
