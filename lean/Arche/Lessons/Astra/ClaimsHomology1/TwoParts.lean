import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.TwoParts

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V)

abbrev Row (E : Type*) := EuclideanSpace ℝ E

noncomputable def diff : (V → ℝ) →ₗ[ℝ] Row E where
  toFun h := WithLp.toLp 2 (fun e => h (s e) - h (t e))
  map_add' h k := by ext e; simp; ring
  map_smul' c h := by ext e; simp [mul_sub]

def Round (r : Row E) : Prop :=
  ∀ v, (∑ e with s e = v, r e) = ∑ e with t e = v, r e

private theorem product (d r : Row E) :
    ⟪d, r⟫_ℝ = ∑ e, d e * r e := by
  simp [PiLp.inner_apply, mul_comm]

private theorem balance (h : V → ℝ) (r : Row E) :
    ⟪diff s t h, r⟫_ℝ =
      ∑ v, h v * ((∑ e with s e = v, r e) - ∑ e with t e = v, r e) := by
  rw [product]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := V))]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (h (s e) - h (t e)) * r e = _
  simp [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite]

private theorem perpendicular (r : Row E) :
    r ∈ (LinearMap.range (diff s t))ᗮ ↔ Round s t r := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h v
    let a : V → ℝ := fun w => if w = v then 1 else 0
    have e := h (diff s t a) ⟨a, rfl⟩
    rw [balance] at e
    simpa [a, ite_mul, sub_eq_zero] using e
  · rintro hr _ ⟨h, rfl⟩
    rw [balance]
    unfold Round at hr
    simp [hr]

theorem certificate (u : Row E) :
    (∃! p : Row E × Row E, (∃ h : V → ℝ, ∀ e, p.1 e = h (s e) - h (t e)) ∧
      Round s t p.2 ∧ u = p.1 + p.2) ∧
    ∀ d r : Row E, (∃ h : V → ℝ, ∀ e, d e = h (s e) - h (t e)) →
      Round s t r → ∑ e, d e * r e = 0 := by
  let K := LinearMap.range (diff s t)
  have mem (d : Row E) (hd : ∃ h : V → ℝ, ∀ e, d e = h (s e) - h (t e)) : d ∈ K := by
    obtain ⟨h, hh⟩ := hd
    exact ⟨h, by ext e; exact (hh e).symm⟩
  constructor
  · refine ⟨(K.starProjection u, u - K.starProjection u), ⟨?_,
      (perpendicular s t _).mp (K.sub_starProjection_mem_orthogonal _), by simp⟩, ?_⟩
    · obtain ⟨h, hh⟩ := K.starProjection_apply_mem u
      exact ⟨h, fun e => congrArg (fun x : Row E => x e) hh.symm⟩
    · rintro ⟨d,r⟩ ⟨hd, hr, hu⟩
      change u = d + r at hu
      have e := Submodule.eq_starProjection_of_mem_orthogonal' (mem d hd)
        ((perpendicular s t r).mpr hr) hu
      exact Prod.ext e.symm (show r = u - K.starProjection u by rw [e, hu, add_sub_cancel_left])
  · intro d r hd hr
    rw [← product]
    exact (K.mem_orthogonal r).mp ((perpendicular s t r).mpr hr) d (mem d hd)

end Arche.Lessons.Astra.ClaimsHomology1.TwoParts
