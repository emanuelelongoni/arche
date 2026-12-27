import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Even
open Real Set

theorem certificate (u v : ℝ → ℝ) (L : ℝ)
    (du : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (v x) (Icc 0 1) x)
    (dv : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt v (-L * u x) (Icc 0 1) x)
    (u0 : u 0 = 0) (v0 : v 0 = 1) :
    u 1 = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ L = n ^ 2 * π ^ 2 := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  by_cases h : L ≤ 0
  · constructor
    · intro endpt
      have D (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
        (du x hx).mul (dv x hx)
      have m : MonotoneOn (fun x => u x * v x) (Icc (0:ℝ) 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun x hx => (D x hx).continuousWithinAt)
          (f' := fun x => v x * v x + u x * (-L * u x))
          (fun x hx => (D x (interior_subset hx)).mono interior_subset)
          (fun x _ => by nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (u x)), sq_nonneg (v x)])
      have c : ∀ x ∈ Icc (0:ℝ) 1, (0:ℝ) = u x * v x := by
        intro x hx
        exact le_antisymm (by simpa [u0] using m z hx hx.1) (by simpa [endpt] using m hx o hx.2)
      have dc : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) (v 0 * v 0 + u 0 * (-L * u 0))
          (Icc 0 1) 0 := (D 0 z).congr_of_mem c z
      have e := dc.derivWithin (uniqueDiffOn_Icc zero_lt_one _ z)
      simp [u0,v0] at e
    · rintro ⟨n,hn,rfl⟩
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact (not_lt_of_ge h (by positivity)).elim
  let k := √L
  have kp : 0 < k := sqrt_pos.mpr (lt_of_not_ge h)
  have ks : k ^ 2 = L := sq_sqrt (lt_of_not_ge h).le
  let F := fun x => k * cos (k * (1-x)) * u x + sin (k * (1-x)) * v x
  have d (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt F 0 (Icc 0 1) x := by
    have t := (((hasDerivAt_id' x).const_sub 1).const_mul k).hasDerivWithinAt (s := Icc 0 1)
    convert (((t.cos.const_mul k).mul (du x hx)).add (t.sin.mul (dv x hx))) using 1
    rw [← ks]
    ring
  have dc : ContinuousOn F (Icc 0 1) := fun x hx => (d x hx).continuousWithinAt
  have d' : ∀ x ∈ interior (Icc (0:ℝ) 1), HasDerivWithinAt F ((fun _ => (0:ℝ)) x)
      (interior (Icc 0 1)) x := fun x hx => (d x (interior_subset hx)).mono interior_subset
  have e := le_antisymm
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) dc d' (fun _ _ => le_rfl) z o zero_le_one)
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) dc d' (fun _ _ => le_rfl) z o zero_le_one)
  simp [F,u0,v0] at e
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp (show sin k = 0 by simpa [hz] using e)
    have pn : 0 < (n:ℝ) := pos_of_mul_pos_left (hn.symm ▸ kp) pi_pos.le
    have pos : 0 < n := by exact_mod_cast pn
    refine ⟨n.toNat,by omega,?_⟩
    have co : (n.toNat : ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos.le
    rw [← ks,← hn,mul_pow,co]
  · rintro ⟨n,_,he⟩
    have eq : k = n * π := by
      nlinarith [show 0 ≤ (n:ℝ) * π by positivity,show k ^ 2 = (n * π) ^ 2 by rw [ks,he,mul_pow]]
    have sk : sin k = 0 := eq.symm ▸ sin_nat_mul_pi n
    exact (mul_eq_zero.mp (e.symm.trans sk)).resolve_left kp.ne'

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Even
