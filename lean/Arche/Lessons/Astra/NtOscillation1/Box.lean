import Mathlib
namespace Arche.Lessons.Astra.NtOscillation1.Box
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def box (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) :=
  Fintype.piFinset (fun _ : ι => Finset.Ico (0 : ℤ) M)

def pairs (M : ℕ) (n : ι → ℤ) :=
  ((box ι M ×ˢ box ι M).filter fun p => p.1 - p.2 = n).card

theorem count (M : ℕ) (n : ι → ℤ) :
    pairs M n = ∏ i, ((M:ℤ) - |n i|).toNat := by
  let s := fun i => Finset.Ico (max 0 (-n i)) (min (M:ℤ) (M - n i))
  have e : ∀ i, (s i).card = ((M:ℤ) - |n i|).toNat := by
    intro i
    unfold s
    rw [Int.card_Ico]
    rw [abs_eq_max_neg]; omega
  simp_rw [← e]
  rw [← Fintype.card_piFinset]
  unfold pairs
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, box, Fintype.mem_piFinset,
      Finset.mem_Ico, funext_iff, Pi.sub_apply] at h
    rw [Fintype.mem_piFinset]
    intro i
    simp only [s, Finset.mem_Ico]
    have := h.1.1 i
    have := h.1.2 i
    have := h.2 i
    omega
  · rintro ⟨x,y⟩ h ⟨z,w⟩ k (eq : y = w)
    subst w
    have a := (Finset.mem_filter.mp h).2
    have b := (Finset.mem_filter.mp k).2
    exact Prod.ext (sub_left_inj.mp (a.trans b.symm)) rfl
  · intro y hy
    refine ⟨(n+y,y),?_,rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, box, Fintype.mem_piFinset,
      Finset.mem_Ico, add_sub_cancel_right, and_true, Pi.add_apply]
    simp only [Fintype.mem_piFinset,s,Finset.mem_Ico] at hy
    constructor <;> intro i <;> specialize hy i <;> omega

theorem ratio (n : ι → ℤ) :
    Tendsto (fun M : ℕ => (pairs M n : ℝ) / (M : ℝ)^Fintype.card ι)
      atTop (𝓝 1) := by
  have e (i : ι) : Tendsto (fun M : ℕ => (((M:ℤ)-|n i|).toNat : ℝ) / M) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := (↑|n i| : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (|n i|.toNat + 1)] with M hM
    have hpos : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    rw [← Int.cast_natCast (R := ℝ) ((↑M - |n i| : ℤ).toNat), Int.toNat_of_nonneg (by omega)]
    push_cast
    field_simp
  simpa [count, Finset.prod_div_distrib] using tendsto_finsetProd
    (Finset.univ : Finset ι) (fun i _ => e i)

end
end Arche.Lessons.Astra.NtOscillation1.Box
