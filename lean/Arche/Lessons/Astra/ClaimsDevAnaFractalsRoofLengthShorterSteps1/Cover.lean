import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Growth

/-! Minimum number of closed strips in a fixed grid. The lower bound
uses length, so it remains valid at grid points and for overlapping covers. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Cover
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

open MeasureTheory
open Set (Icc)

def strip (n : ℕ) (k : ℤ) := Icc ((k:ℝ)/2^n) (((k:ℝ)+1)/2^n)
def sizes (n : ℕ) (Y : Set ℝ) :=
  {m : ℕ | ∃ s : Finset ℤ, s.card = m ∧ Y ⊆ ⋃ k ∈ s, strip n k}
def least (n : ℕ) (Y : Set ℝ) := sInf (sizes n Y)

lemma row_length (n : ℕ) (k : ℤ) : volume.real (strip n k) = 1/(2:ℝ)^n := by
  rw [strip,Real.volume_real_Icc,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]

lemma lower (n : ℕ) {a b : ℝ} (hab : a ≤ b) {m : ℕ} (hm : m ∈ sizes n (Icc a b)) :
    1 ≤ m ∧ (2:ℝ)^n*(b-a) ≤ m := by
  obtain ⟨s,rfl,h⟩ := hm
  constructor
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (h (Set.left_mem_Icc.mpr hab))
    obtain ⟨e,_⟩ := Set.mem_iUnion.mp hk
    exact Finset.card_pos.mpr ⟨k,e⟩
  have fin : volume (⋃ k ∈ s, strip n k) < ⊤ :=
    measure_biUnion_lt_top s.finite_toSet (fun _ _ => measure_Icc_lt_top)
  have l := (measureReal_mono h fin.ne).trans (measureReal_biUnion_finset_le s (strip n))
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)] at l
  simp only [row_length,sum_const,nsmul_eq_mul] at l
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  simpa [div_eq_mul_inv] using l

lemma upper (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∃ m ∈ sizes n (Icc a b), (m:ℝ) ≤ (2:ℝ)^n*(b-a)+2 := by
  let d : ℝ := 2^n
  have dp : 0 < d := by unfold d; positivity
  let l := ⌊a*d⌋
  let u := ⌊b*d⌋
  let s := Finset.Icc l u
  have lu : l ≤ u := Int.floor_mono (mul_le_mul_of_nonneg_right hab dp.le)
  refine ⟨s.card,⟨s,rfl,?_⟩,?_⟩
  · intro x hx
    refine Set.mem_iUnion₂_of_mem (i := ⌊x*d⌋) ?_ ?_
    · exact Finset.mem_Icc.mpr
        ⟨Int.floor_mono (mul_le_mul_of_nonneg_right hx.1 dp.le),
         Int.floor_mono (mul_le_mul_of_nonneg_right hx.2 dp.le)⟩
    exact ⟨(div_le_iff₀ dp).mpr (Int.floor_le _),
      (le_div_iff₀ dp).mpr (Int.lt_floor_add_one _).le⟩
  · have c : (s.card:ℝ) = (u:ℝ)+1-l := by
      exact_mod_cast Int.card_Icc_of_le l u (by omega)
    rw [c]
    change (⌊b*d⌋:ℝ)+1-⌊a*d⌋ ≤ d*(b-a)+2
    linarith [Int.floor_le (b*d), Int.lt_floor_add_one (a*d)]

theorem count (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    let q := least n (Icc a b)
    q ∈ sizes n (Icc a b) ∧ 1 ≤ q ∧
      (2:ℝ)^n*(b-a) ≤ q ∧ (q:ℝ) ≤ (2:ℝ)^n*(b-a)+2 := by
  obtain ⟨m,hm,h⟩ := upper n hab
  have k := Nat.sInf_mem (s := sizes n (Icc a b)) ⟨m,hm⟩
  obtain ⟨p,q⟩ := lower n hab k
  exact ⟨k,p,q,(Nat.cast_le.mpr (Nat.sInf_le hm)).trans h⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Cover

