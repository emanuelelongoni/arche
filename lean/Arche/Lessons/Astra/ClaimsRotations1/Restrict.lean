import Arche.Lessons.Astra.ClaimsRotations1.Plane

namespace Arche.Lessons.Astra.ClaimsRotations1.Restrict

open Plane
open scoped ComplexConjugate
variable {G : Subgroup Motion}

/-- On the line of a shortest shift there are only integral multiples of it. -/
lemma onLine {v : ℂ} (hv : v ∈ shifts G) (hn : v ≠ 0)
    (least : ∀ w ∈ shifts G, w ≠ 0 → ‖v‖ ≤ ‖w‖)
    {t : ℝ} (ht : (t:ℂ) * v ∈ shifts G) : ∃ k : ℤ, t = k := by
  let k := ⌊t⌋
  have lower : (k : ℝ) ≤ t := Int.floor_le _
  have upper : t < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, ?_⟩
  by_contra h
  have pos : 0 < t - k := sub_pos.mpr (lt_of_le_of_ne lower (Ne.symm h))
  have mem : ((t - (k:ℝ) : ℝ) : ℂ) * v ∈ shifts G := by
    push_cast
    rw [sub_mul, ← zsmul_eq_mul]
    exact (shifts G).sub_mem ht ((shifts G).zsmul_mem hv k)
  have he := least _ mem (mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') hn)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pos.le] at he
  exact he.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (by linarith))

lemma trace (h : Tidy G) (ht : ∃ v ∈ shifts G, v ≠ 0) {g : Motion} (hg : g ∈ G) :
    ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ g.rot^2 - k * g.rot + 1 = 0 := by
  obtain ⟨v,hv,hn,least⟩ := shortest h ht
  have eq : ((2*g.rot.re : ℝ) : ℂ) = g.rot + g.rot⁻¹ := by
    rw [Complex.inv_eq_conj g.unit]
    apply Complex.ext <;> simp; ring
  have mem : ((2*g.rot.re : ℝ) : ℂ) * v ∈ shifts G := by
    rw [eq, add_mul]
    exact (shifts G).add_mem (rotates hg hv) (rotates (G.inv_mem hg) hv)
  obtain ⟨k,hk⟩ := onLine hv hn least mem
  have b := Complex.abs_re_le_norm g.rot
  rw [g.unit, abs_le] at b
  refine ⟨k, by exact_mod_cast (show (-2:ℝ) ≤ k by linarith),
    by exact_mod_cast (show (k:ℝ) ≤ 2 by linarith), ?_⟩
  rw [hk, Complex.ofReal_intCast] at eq
  rw [eq, add_mul, inv_mul_cancel₀ g.nz]
  ring

lemma powers (h : Tidy G) (ht : ∃ v ∈ shifts G, v ≠ 0) {g : Motion} (hg : g ∈ G) :
    g.rot^4 = 1 ∨ g.rot^6 = 1 := by
  obtain ⟨k,hk,hl,eq⟩ := trace h ht hg
  interval_cases k <;> norm_num at eq
  · have a : (g.rot+1)^2 = 0 := by linear_combination eq
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp a)]
    norm_num
  · right
    linear_combination (g.rot^3+1)*(g.rot-1)*eq
  · left
    linear_combination (g.rot^2-1)*eq
  · right
    linear_combination (g.rot^3-1)*(g.rot+1)*eq
  · have a : (g.rot-1)^2 = 0 := by linear_combination eq
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp a)]
    simp

lemma restriction (h : Tidy G) (ht : ∃ v ∈ shifts G, v ≠ 0) {g : Motion} (hg : g ∈ G) :
    orderOf g.rot = 1 ∨ orderOf g.rot = 2 ∨ orderOf g.rot = 3 ∨
    orderOf g.rot = 4 ∨ orderOf g.rot = 6 := by
  have a := powers h ht hg
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one] at a
  generalize orderOf g.rot = n at *
  have le : n ≤ 6 := a.elim (fun d => le_trans (Nat.le_of_dvd (by decide) d) (by decide))
    (fun d => Nat.le_of_dvd (by decide) d)
  interval_cases n <;> first | decide | exact absurd a (by decide)

end Arche.Lessons.Astra.ClaimsRotations1.Restrict
