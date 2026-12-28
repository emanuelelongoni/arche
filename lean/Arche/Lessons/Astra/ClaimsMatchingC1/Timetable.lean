import Arche.Lessons.Astra.ClaimsMatchingC1.Shared

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsMatchingC1.Timetable

theorem timetable {n h : ℕ} (a : Fin n → Fin n → ℕ)
    (row : ∀ i, ∑ j, a i j = h) (col : ∀ j, ∑ i, a i j = h) :
    ∃ p : Fin h → Equiv.Perm (Fin n), ∀ i j,
      a i j = ∑ k, if p k i = j then 1 else 0 := by
  induction h generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (a i k))).mp
      (row i) j (Finset.mem_univ _)
  | succ h ih =>
    obtain ⟨e, he⟩ := Shared.supported (fun i j => (a i j : ℝ)) (↑(h+1 : ℕ)) (by positivity)
      (fun i j => by positivity) (fun i => by exact_mod_cast row i)
      (fun j => by exact_mod_cast col j)
    let b := fun i j => a i j - if e i = j then 1 else 0
    have split (i j) : b i j + (if e i = j then 1 else 0) = a i j := by
      apply Nat.sub_add_cancel
      split
      · subst j
        exact_mod_cast (show 0 < a i (e i) from by exact_mod_cast he i)
      · exact Nat.zero_le _
    have br (i) : ∑ j, b i j = h := by
      have q := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => split i j)
      simpa [Finset.sum_add_distrib, row] using q
    have bc (j) : ∑ i, b i j = h := by
      have q := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => split i j)
      simpa [Finset.sum_add_distrib, col, e.apply_eq_iff_eq_symm_apply] using q
    obtain ⟨p,hp⟩ := ih b br bc
    refine ⟨Fin.cons e p, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simpa [← hp, add_comm] using (split i j).symm

end Arche.Lessons.Astra.ClaimsMatchingC1.Timetable
