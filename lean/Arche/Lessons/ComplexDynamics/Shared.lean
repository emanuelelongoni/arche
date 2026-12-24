import Arche.Lessons.ComplexDynamics.FatouJulia

/-! Lemmas on complex polynomials that several files of this folder use: a polynomial with a single
preimage of a point, and the disc of bounded orbits around a fixed point of this form. -/

open Set Metric Polynomial
open Arche.Lessons.ComplexDynamics.FatouJulia
namespace Arche.Lessons.ComplexDynamics.Shared

variable {P : ℂ[X]}

/-- If `c` is the only solution of `P z = e`, then `P z = e + α (z - c) ^ d` with `α ≠ 0`. -/
lemma only_root (hd : 2 ≤ P.natDegree) {c e : ℂ} (h : ∀ w, P.eval w = e → w = c) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ z, P.eval z = e + α*(z-c)^P.natDegree := by
  have dg : (P - C e).natDegree = P.natDegree := natDegree_sub_C
  have ne : P - C e ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at dg; omega
  have sp := IsAlgClosed.splits (P - C e)
  have roots : (P - C e).roots = Multiset.replicate P.natDegree c := by
    rw [Multiset.eq_replicate, ← sp.natDegree_eq_card_roots, dg]
    refine ⟨rfl, fun w hw => h w ?_⟩
    have := (mem_roots'.mp hw).2
    simpa [sub_eq_zero] using this
  refine ⟨(P - C e).leadingCoeff, leadingCoeff_ne_zero.mpr ne, fun z => ?_⟩
  have := sp.eval_eq_prod_roots z
  rw [roots, Multiset.map_replicate, Multiset.prod_replicate, eval_sub, eval_C] at this
  linear_combination this

/-- If `P z = c + α (z - c) ^ d`, then `P` halves the distance to `c` near `c`, so a disc around `c`
has bounded orbits. -/
lemma disc_of_power (hd : 2 ≤ P.natDegree) {c α : ℂ}
    (h : ∀ z, P.eval z = c + α*(z-c)^P.natDegree) : c ∈ interior (filled P) := by
  let ρ := min 1 (1/(2*(‖α‖+1)))
  have hρ : 0 < ρ := by positivity
  have half (z : ℂ) (hz : z ∈ ball c ρ) : ‖P.eval z - c‖ ≤ 1/2*‖z-c‖ := by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := hz.le.trans (min_le_left _ _)
    have h2 := hz.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
    rw [h, add_sub_cancel_left, norm_mul, norm_pow, hm, pow_add, pow_two]
    have h3 : ‖z-c‖^m ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    have h4 : ‖α‖*‖z-c‖ ≤ 1/2 := by nlinarith [norm_nonneg (z-c)]
    calc _ = (‖α‖*‖z-c‖)*‖z-c‖*‖z-c‖^m := by ring
      _ ≤ 1/2*‖z-c‖*1 := by gcongr
      _ = _ := mul_one _
  refine mem_interior.mpr ⟨ball c ρ, fun z hz => ?_, isOpen_ball, mem_ball_self hρ⟩
  have stay (n : ℕ) : iter P n z ∈ ball c ρ := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [iter_succ, mem_ball, dist_eq_norm]
      have := half _ ih
      rw [mem_ball, dist_eq_norm] at ih
      linarith [norm_nonneg (iter P n z - c)]
  refine ⟨‖c‖+ρ, fun n => ?_⟩
  have := stay n
  rw [mem_ball, dist_eq_norm] at this
  linarith [norm_sub_norm_le (iter P n z) c]

end Arche.Lessons.ComplexDynamics.Shared
