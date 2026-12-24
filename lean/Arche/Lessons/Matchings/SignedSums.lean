import Mathlib
import Arche.Lessons.Matchings.Sperner

namespace Arche.Lessons.Matchings.SignedSums
open Finset
open scoped Classical symmDiff
variable {n : ℕ}

noncomputable def value (a : Fin n → ℝ) (s : Finset (Fin n)) :=
  ∑ i, if i ∈ s then a i else -a i

noncomputable def choices (a : Fin n → ℝ) (u : ℝ) :=
  univ.filter fun s => value a s ∈ Set.Ico u (u+2)

lemma reflect (a : Fin n → ℝ) (u : ℝ) :
    (choices a u).card = (choices (fun i => |a i|) u).card := by
  let N := univ.filter fun i => a i < 0
  have inv (s : Finset (Fin n)) : s ∆ N ∆ N = s := by
    ext i
    simp only [mem_symmDiff]
    tauto
  have eq (s : Finset (Fin n)) :
      value (fun i => |a i|) (s ∆ N) = value a s := by
    apply sum_congr rfl
    intro i _
    by_cases h : a i < 0
    · by_cases j : i ∈ s <;> simp [mem_symmDiff,N,j,h,abs_of_neg h]
    simp [mem_symmDiff,N,h,abs_of_nonneg (le_of_not_gt h)]
  apply card_bij' (fun s _ => s ∆ N) (fun s _ => s ∆ N)
  · intro s hs
    simpa [choices,eq] using (show value (fun i => |a i|) (s ∆ N) ∈ Set.Ico u (u+2) by
      rw [eq]; exact (mem_filter.mp hs).2)
  · intro s hs
    apply mem_filter.mpr
    rw [← eq,inv]
    exact ⟨mem_univ _,(mem_filter.mp hs).2⟩
  · exact fun s _ => inv s
  exact fun s _ => inv s

lemma difference (a : Fin n → ℝ) {s t : Finset (Fin n)} (h : s ⊆ t) :
    value a t - value a s = 2 * ∑ i ∈ t \ s, a i := by
  unfold value
  rw [← sum_sub_distrib,mul_sum,← sum_filter_of_ne (s := univ)
    (p := fun i => i ∈ t \ s) (by
      intro i _ ne
      by_cases j : i ∈ s
      · simp [j,h j] at ne
      by_cases l : i ∈ t
      · exact mem_sdiff.mpr ⟨l,j⟩
      simp [j,l] at ne)]
  simp only [filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro i hi
  obtain ⟨j,l⟩ := mem_sdiff.mp hi
  simp [j,l]
  ring

/-- comb.order.littlewood-offord.proof -/
theorem bound (a : Fin n → ℝ) (ha : ∀ i, 1 ≤ |a i|) (u : ℝ) :
    (choices a u).card ≤ n.choose (n/2) := by
  rw [reflect]
  apply (Sperner.random _ ?_).1
  intro s hs t ht sub
  by_contra ne
  have pos : 0 < (t \ s).card := card_pos.mpr
    (sdiff_nonempty.mpr (fun rev => ne (Subset.antisymm sub rev)))
  have lower : (1 : ℝ) ≤ ∑ i ∈ t \ s, |a i| := by
    refine le_trans ?_ (sum_le_sum (s := t \ s) (fun i _ => ha i))
    simpa using (show (1 : ℝ) ≤ ((t \ s).card : ℝ) by exact_mod_cast pos)
  have l := (mem_filter.mp hs).2.1
  have r := (mem_filter.mp ht).2.2
  linarith [difference (fun i => |a i|) sub]

/-- comb.order.littlewood-offord.proof, sharpness and closed endpoints. -/
theorem endpoints (n : ℕ) :
    (choices (fun _ : Fin n => 1) (-1)).card = n.choose (n/2) ∧
    ∀ s : Finset (Fin 1), value (fun _ => 1) s ∈ Set.Icc (-1) 1 := by
  constructor
  · apply le_antisymm (bound _ (by simp) _)
    rw [← (Sperner.sharp n).2]
    apply card_le_card
    intro s hs
    have d := difference (fun _ : Fin n => 1) (empty_subset s)
    have r : s.card = n/2 := (mem_powersetCard.mp hs).2
    have lo : (n : ℝ) ≤ 2 * (s.card : ℝ) + 1 := by exact_mod_cast (show n ≤ 2*s.card+1 by omega)
    have hi : 2 * (s.card : ℝ) ≤ n := by exact_mod_cast (show 2*s.card ≤ n by omega)
    have z : value (fun _ : Fin n => 1) ∅ = -(n : ℝ) := by simp [value]
    rw [z,sdiff_empty,sum_const,nsmul_eq_mul] at d
    exact mem_filter.mpr ⟨mem_univ _,by constructor <;> linarith⟩
  · intro s
    by_cases i : (0 : Fin 1) ∈ s <;> norm_num [value,Fin.sum_univ_one,i]

end Arche.Lessons.Matchings.SignedSums
