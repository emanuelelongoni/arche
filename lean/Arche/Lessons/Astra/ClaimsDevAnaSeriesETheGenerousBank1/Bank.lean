import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesETheGenerousBank1.Bank

open Finset
noncomputable section

def coin (g : Fin 4 → ℝ) := ∏ i, (1+g i)

theorem improve (g h : Fin 4 → ℝ) (hg : ∀ i, 0 < g i)
    (i j : Fin 4) (lt : g i < g j) (move : g i < h i) (order : h i ≤ h j)
    (same : g i + g j = h i + h j) (rest : ∀ k, k ≠ i → k ≠ j → h k = g k) :
    coin g < coin h := by
  have ne : j ≠ i := fun eq => lt.ne (congrArg g eq.symm)
  let s := ((univ : Finset (Fin 4)).erase i).erase j
  have split (x : Fin 4 → ℝ) :
      coin x = (1+x i) * (1+x j) * ∏ k ∈ s, (1+x k) := by
    rw [coin, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _
      (mem_erase.mpr ⟨ne,mem_univ j⟩), ← mul_assoc]
  have eq : (∏ k ∈ s, (1+h k)) = ∏ k ∈ s, (1+g k) := by
    refine prod_congr rfl (fun k hk => ?_)
    rw [rest k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [split g, split h, eq]
  refine mul_lt_mul_of_pos_right ?_ (prod_pos fun k _ => by linarith [hg k])
  nlinarith [congrArg (fun x => g i * x) same, mul_pos (sub_pos.mpr move) (show 0 < h j - g i by linarith)]

theorem optimal (g : Fin 4 → ℝ) (hg : ∀ i, 0 < g i) (total : ∑ i, g i = 1) :
    coin g ≤ (5/4)^4 ∧ (coin g = (5/4)^4 ↔ ∀ i, g i = 1/4) := by
  let w := fun _ : Fin 4 => (1/4 : ℝ)
  let z := fun i => 1+g i
  have hw : ∀ i ∈ univ, 0 < w i := fun _ _ => by norm_num [w]
  have hs : ∑ i, w i = 1 := by norm_num [w]
  have hz : ∀ i ∈ univ, 0 ≤ z i := fun i _ => by dsimp [z]; linarith [hg i]
  have mean : ∑ i, w i * z i = 5/4 := by
    simp only [w,z,← Finset.mul_sum,Finset.sum_add_distrib,total]
    norm_num
  have le := Real.geom_mean_le_arith_mean_weighted univ w z (fun i h => (hw i h).le) hs hz
  have eq := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ w z hw hs hz
  rw [mean] at le eq
  have nn := prod_nonneg (s := univ) (f := fun i => z i ^ w i)
    fun i hi => Real.rpow_nonneg (hz i hi) _
  have prod4 : (∏ i, z i ^ w i)^4 = coin g := by
    rw [← Finset.prod_pow]
    exact prod_congr rfl fun i hi => by
      rw [← Real.rpow_mul_natCast (hz i hi)]
      norm_num [w,z]
  rw [← prod4]
  refine ⟨pow_le_pow_left₀ nn le 4, ?_⟩
  rw [pow_left_inj₀ nn (by norm_num : (0:ℝ) ≤ 5/4) (by decide : 4 ≠ (0:ℕ)), eq]
  simp only [mem_univ,forall_const,z]
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith


theorem certificate (t₁ t₂ t₃ : ℝ) (ha : 0 < t₁) (hb : t₁ < t₂)
    (hc : t₂ < t₃) (hd : t₃ < 1) :
    let g := ![t₁,t₂-t₁,t₃-t₂,1-t₃]
    coin g ≤ (5/4)^4 ∧ (coin g = (5/4)^4 ↔ ∀ i, g i = 1/4) ∧
    ∀ h : Fin 4 → ℝ, ∀ i j, g i < g j → g i < h i → h i ≤ h j →
      g i + g j = h i + h j → (∀ k, k ≠ i → k ≠ j → h k = g k) → coin g < coin h := by
  intro g
  have pos (i : Fin 4) : 0 < g i := by fin_cases i <;> simp [g] <;> linarith
  have total : ∑ i, g i = 1 := by simp [Fin.sum_univ_succ,g]
  obtain ⟨le,eq⟩ := optimal g pos total
  exact ⟨le,eq,fun h => improve g h pos⟩

end

end Arche.Lessons.Astra.ClaimsDevAnaSeriesETheGenerousBank1.Bank
