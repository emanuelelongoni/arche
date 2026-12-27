import Arche.Lessons.MeasureTheory.BorelCantelli
open MeasureTheory Set Filter
open scoped ENNReal
open Arche.Lessons.MeasureTheory.BorelCantelli
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Hits

theorem infiniteSum :
    let P := (volume : Measure ℝ).restrict (Icc 0 1)
    (∀ n, events n ⊆ Icc (0:ℝ) 1) ∧
    (∀ n, P.real (events n) = 1 / (↑(n+1 : ℕ) : ℝ)) ∧
    (¬ Summable fun n => P.real (events n)) ∧ often events = {0} ∧
    ¬ ∃ B ⊆ often events, 0 < volume B := by
  intro P
  obtain ⟨_,s,d,e,_⟩ := nestedIntervals
  refine ⟨fun n => ?_,s,d,e,?_⟩
  · apply Icc_subset_Icc le_rfl
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  · rintro ⟨B,h,pos⟩
    exact pos.ne' (measure_mono_null h (by rw [e]; simp))

def sure (l : ℕ → ℝ) : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n) ∧ A n ⊆ Icc 0 1 ∧
    volume (A n) = ENNReal.ofReal (l (n+1))) → volume (often A) = 0

lemma yes {l : ℕ → ℝ} (h : Summable l) : sure l := by
  intro A ha
  apply finiteSum
  simp_rw [fun n => (ha n).2.2]
  exact Summable.tsum_ofReal_ne_top ((summable_nat_add_iff 1).mpr h)

lemma no {l : ℕ → ℝ} (h : ∀ k : ℕ, 1 ≤ k → 1 / (k:ℝ) ≤ l k ∧ l k ≤ 1) :
    ¬ sure l := by
  let start (k : ℕ) : ℝ :=
    let d := 2 ^ Nat.log 2 k
    min (((k-d : ℕ) : ℝ) / (2 * d)) (1 - l k)
  let A (n : ℕ) := Icc (start (n+1)) (start (n+1) + l (n+1))
  intro hs
  have z : volume (often A) = 0 := by
    apply hs
    intro n
    refine ⟨measurableSet_Icc, Icc_subset_Icc ?_ ?_, ?_⟩
    · exact le_min (by positivity) (sub_nonneg.mpr (h _ (Nat.succ_pos n)).2)
    · exact add_le_of_le_sub_right (min_le_right _ _)
    · unfold A
      rw [Real.volume_Icc,add_sub_cancel_left]
  have sub : Ico (0:ℝ) (1/2) ⊆ often A := by
    rintro x ⟨a,b⟩
    refine mem_iInter.mpr fun n => ?_
    let d : ℕ := 2 ^ (n+1)
    have hd : n+1 < d := Nat.lt_two_pow_self
    have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    let i := ⌊x * (2*d)⌋₊
    have il : (i:ℝ) ≤ x * (2*d) := Nat.floor_le (by positivity)
    have iu : x * (2*d) < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have id : i < d := by
      have : (i:ℝ) < d := by nlinarith
      exact_mod_cast this
    let k := d + i
    have lg : Nat.log 2 k = n+1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.le_add_right _ _
      · rw [pow_succ]
        change k < d * 2
        omega
    refine mem_iUnion.mpr ⟨k-1-n,?_⟩
    unfold A
    rw [show k-1-n+n+1 = k by omega]
    have e : start k = min ((i:ℝ)/(2*d)) (1-l k) := by
      simp only [start,lg, show k-2^(n+1) = i by change k-d=i; omega]
      rfl
    rw [e]
    constructor
    · exact (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).mpr il)
    · rw [← min_add_add_right]
      apply le_min _ (by linarith)
      have bound : 1 / (2*(d:ℝ)) ≤ l k := by
        apply le_trans _ (h k (by omega)).1
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < k by omega)
        · exact_mod_cast (show k ≤ 2*d by omega)
      apply le_trans _ (add_le_add_right bound _)
      rw [← add_div,le_div_iff₀ (by positivity)]
      exact iu.le
  have t := measure_mono_null sub z
  norm_num [Real.volume_Ico] at t

theorem finiteChoices :
    (¬ sure fun n => 1 / n) ∧ sure (fun n => 1 / (n:ℝ)^2) ∧
    sure (fun n => 1 / 2^n) ∧ ¬ sure (fun n => 1 / Real.sqrt n) := by
  refine ⟨no ?_, yes (Real.summable_one_div_nat_pow.mpr (by norm_num)), yes ?_, no ?_⟩
  · intro k hk
    have a : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨le_rfl, by simpa using one_div_le_one_div_of_le zero_lt_one a⟩
  · simpa [one_div] using summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  · intro k hk
    have a : (1:ℝ) ≤ k := by exact_mod_cast hk
    have b : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt a
    have c := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    exact ⟨one_div_le_one_div_of_le (by linarith) (by nlinarith),
      by simpa using one_div_le_one_div_of_le zero_lt_one b⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Hits
