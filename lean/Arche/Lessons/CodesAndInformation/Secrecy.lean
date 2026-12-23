import Mathlib

namespace Arche.Lessons.CodesAndInformation.Secrecy
open Finset Real
noncomputable section
private lemma exists_pos_of_sum_pos {K : Type*} {p : K → ℝ} {s : Finset K}
    (h : 0 < ∑ k ∈ s, p k) : ∃ k ∈ s, 0 < p k := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

/-- prob.codes.secrecy.proof (a). Each message requires its own positive key. -/
theorem keyBound {K M C : Type*} [Fintype K] [Fintype M] [Nonempty M]
    [DecidableEq C] (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (total : ∑ k, p k = 1)
    (E : K → M → C) (inj : ∀ k, 0 < p k → Function.Injective (E k))
    (secret : ∀ c m n, (∑ k with E k m = c, p k) = ∑ k with E k n = c, p k) :
    Fintype.card M ≤ Fintype.card {k // 0 < p k} := by
  obtain ⟨k, _, hk⟩ := exists_pos_of_sum_pos (show 0 < ∑ k, p k by rw [total]; norm_num)
  let m₀ := Classical.arbitrary M
  let c := E k m₀
  have pos : 0 < ∑ j with E j m₀ = c, p j :=
    hk.trans_le (single_le_sum (fun i _ => hp i) (by simp [c]))
  have keys (m : M) : ∃ j : {i // 0 < p i}, E j.val m = c := by
    obtain ⟨j, hj, hjp⟩ := exists_pos_of_sum_pos (pos.trans_eq (secret c m₀ m))
    exact ⟨⟨j, hjp⟩, (mem_filter.mp hj).2⟩
  choose f hf using keys
  apply Fintype.card_le_of_injective f
  intro m n h
  apply inj _ (f m).property
  rw [hf m, h, hf n]

/-- prob.codes.secrecy.proof (b). Uniform left translations. -/
theorem uniformGroup (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (∀ m c : G, (∑ k : G with k * m = c, (1 : ℝ) / Fintype.card G) =
      1 / Fintype.card G) ∧ (∀ k : G, Function.Injective (fun m => k * m)) := by
  constructor
  · intro m c
    have unique : (univ.filter fun k : G => k * m = c) = {c * m⁻¹} := by
      ext k
      simp [eq_mul_inv_iff_mul_eq]
    rw [unique, sum_singleton]
  · exact fun _ _ _ h => mul_left_cancel h
end
end Arche.Lessons.CodesAndInformation.Secrecy
