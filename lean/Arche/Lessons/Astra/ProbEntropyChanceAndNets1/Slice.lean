import Arche.Lessons.FiniteChance.Deviations

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Slice

open Finset Arche.Lessons.FiniteChance.Space
open Arche.Lessons.FiniteChance.Expectation (scale)
open Arche.Lessons.FiniteChance.Deviations (chebyshev)

noncomputable section

def family (n a : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard a

theorem mem_family {n a : ℕ} {S : Finset (Fin n)} : S ∈ family n a ↔ S.card = a := by
  simp [family, mem_powersetCard]

theorem family_card (n a : ℕ) : (family n a).card = n.choose a := by
  simp [family, card_powersetCard]

theorem family_nonempty {n a : ℕ} (h : a ≤ n) : (family n a).Nonempty :=
  Finset.card_pos.mp (by rw [family_card]; exact Nat.choose_pos h)

private theorem expectation_indicator {Ω : Type} [Fintype Ω] (L : Law Ω)
    (p : Ω → Prop) [DecidablePred p] :
    E L (fun x => if p x then 1 else 0) = P L p := by
  unfold P
  congr 1
  funext x
  by_cases h : p x <;> simp [h]

theorem uniform_event {α : Type} [DecidableEq α] (F : Finset α) [Nonempty ↥F]
    (p : α → Prop) [DecidablePred p] :
    P (uniform ↥F) (fun s => p s.val) = ((F.filter p).card : ℝ) / F.card := by
  rw [← expectation_indicator, uniformE]
  change (∑ i ∈ F.attach, if p i.val then (1 : ℝ) else 0) / _ = _
  rw [← sum_filter, filter_attach]
  simp

theorem containment {n a : ℕ} (aLe : a ≤ n)
    [Nonempty ↥(family n a)] (S : Finset (Fin n)) (hS : S.card ≤ a) :
    P (uniform ↥(family n a)) (fun B => S ⊆ B.val) =
      (a.choose S.card : ℝ) / n.choose S.card := by
  rw [uniform_event, family_card]
  have count := card_filter_powersetCard_subset S (univ : Finset (Fin n)) a
    (subset_univ S) hS
  simp only [card_univ, Fintype.card_fin] at count
  rw [show ((family n a).filter (S ⊆ ·)).card = _ from count]
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos aLe).ne')
    (by exact_mod_cast (Nat.choose_pos (hS.trans aLe)).ne')).2
  have h := (Nat.choose_mul (n := n) hS).symm
  exact_mod_cast (by simpa only [Nat.mul_comm] using h : _)

private def indicator {n a : ℕ} (i : Fin n) (B : ↥(family n a)) : ℝ :=
  if i ∈ B.val then 1 else 0

private theorem indicator_mean {n a : ℕ} (ha : 1 ≤ a) (aLe : a ≤ n)
    [Nonempty ↥(family n a)] (i : Fin n) :
    E (uniform ↥(family n a)) (indicator i) = (a : ℝ) / n := by
  unfold indicator
  rw [expectation_indicator]
  simpa using containment aLe ({i} : Finset (Fin n)) (by simpa)

private theorem pair_mean {n a : ℕ} (ha : 2 ≤ a) (aLe : a ≤ n)
    [Nonempty ↥(family n a)] {i j : Fin n} (hne : i ≠ j) :
    E (uniform ↥(family n a)) (fun B => indicator i B * indicator j B) =
      ((a : ℝ) * ((a : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have indicators : (fun B : ↥(family n a) => indicator i B * indicator j B) =
      (fun B => if ({i, j} : Finset (Fin n)) ⊆ B.val then 1 else 0) := by
    funext B
    by_cases hi : i ∈ B.val <;> by_cases hj : j ∈ B.val <;> simp [indicator, hi, hj, insert_subset_iff, singleton_subset_iff]
  rw [indicators, expectation_indicator]
  rw [containment aLe _ (by simpa [hne] using ha)]
  rw [card_pair_eq_two_iff.mpr hne]
  have aChoose := congrArg (fun x : ℕ => (x : ℝ)) (Nat.two_mul_choose_two a)
  have nChoose := congrArg (fun x : ℕ => (x : ℝ)) (Nat.two_mul_choose_two n)
  push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 1 ≤ n by omega)] at aChoose nChoose
  rw [← aChoose, ← nChoose]
  have hn : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (ha.trans aLe)).ne'
  field_simp

private theorem pair_le {n a : ℕ} (ha : 2 ≤ a) (aLe : a ≤ n) :
    ((a : ℝ) * ((a : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ ((a : ℝ) / n) ^ 2 := by
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have har : (0 : ℝ) ≤ a := by positivity
  have hle : (a : ℝ) ≤ n := by exact_mod_cast aLe
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (mul_nonneg har (by positivity : 0 ≤ (n : ℝ))) (sub_nonneg.mpr hle)
  nlinarith only [h]

private theorem intersections {n a : ℕ} (ha : 2 ≤ a) (aLe : a ≤ n)
    [Nonempty ↥(family n a)] (A : Finset (Fin n)) (hA : A.card = a) :
    let L := uniform ↥(family n a)
    let X := fun B : ↥(family n a) => ((A ∩ B.val).card : ℝ)
    E L X = (a : ℝ) ^ 2 / n ∧ variance L X ≤ n := by
  let L := uniform ↥(family n a)
  let Y := fun B : ↥(family n a) => ∑ i ∈ A, indicator i B
  have count (B : ↥(family n a)) : Y B = ((A ∩ B.val).card : ℝ) := by
    simp only [Y, indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
  change E L (fun B => ((A ∩ B.val).card : ℝ)) = _ ∧ _
  simp_rw [← count]
  change E L Y = _ ∧ variance L Y ≤ _
  have mean : E L Y = (a : ℝ) * ((a : ℝ) / n) := by
    rw [show Y = _ from rfl, sums]
    simp only [L, indicator_mean (by omega : 1 ≤ a) aLe, sum_const, nsmul_eq_mul, hA]
  constructor
  · rw [mean]
    ring
  · have square : E L (fun B => Y B ^ 2) =
        ∑ i ∈ A, ∑ j ∈ A, E L (fun B => indicator i B * indicator j B) := by
      simp only [Y, sq, sum_mul, mul_sum, ← sums]
      congr 1
      funext B
      exact sum_comm
    let p : ℝ := (a : ℝ) / n
    have row (i : Fin n) (hi : i ∈ A) :
        (∑ j ∈ A, E L (fun B => indicator i B * indicator j B)) ≤ a * p ^ 2 + p := by
      rw [← sum_erase_add _ _ hi]
      have diag : E L (fun B => indicator i B * indicator i B) = p := by
        convert indicator_mean (by omega : 1 ≤ a) aLe i using 1
        congr 1
        funext B
        by_cases hiB : i ∈ B.val <;> simp [indicator, hiB]
      rw [diag]
      gcongr
      calc
        (∑ j ∈ A.erase i, E L (fun B => indicator i B * indicator j B))
            ≤ ∑ _j ∈ A.erase i, p ^ 2 := by
              apply sum_le_sum
              intro j hj
              rw [pair_mean ha aLe (ne_of_mem_erase hj).symm]
              exact pair_le ha aLe
        _ ≤ a * p ^ 2 := by
          simp only [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (card_erase_le (s := A) (a := i)).trans_eq hA
    have upper := sum_le_sum (s := A) row
    rw [varIdentity, mean, square]
    have hpa : p ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).2
      simpa using (show (a : ℝ) ≤ n by exact_mod_cast aLe)
    simp only [sum_const, nsmul_eq_mul, hA] at upper
    change _ - ((a : ℝ) * p) ^ 2 ≤ _
    have haN : (a : ℝ) ≤ n := by exact_mod_cast aLe
    nlinarith only [upper, mul_le_mul_of_nonneg_left hpa (Nat.cast_nonneg a), haN]

theorem bad_row {n a b : ℕ} (ha : 2 ≤ a) (aLe : a ≤ n) {t : ℝ} (ht : 0 < t)
    (margin : (b : ℝ) + t ≤ 2 * a - (a : ℝ) ^ 2 / n)
    {A : Finset (Fin n)} (hA : A ∈ family n a) :
    (((family n a).filter fun B => (A ∪ B).card < b).card : ℝ) /
      (family n a).card ≤ (n : ℝ) / t ^ 2 := by
  let : Nonempty ↥(family n a) := ⟨⟨A, hA⟩⟩
  let L := uniform ↥(family n a)
  let X := fun B : ↥(family n a) => ((A ∩ B.val).card : ℝ)
  obtain ⟨mean, var⟩ := intersections ha aLe A (mem_family.mp hA)
  change E L X = _ at mean
  change variance L X ≤ _ at var
  rw [← uniform_event]
  calc
    P L (fun B => (A ∪ B.val).card < b) ≤ P L (fun B => t ≤ |X B - E L X|) := by
      apply eventMono
      intro B hB
      have count := congrArg (fun k : ℕ => (k : ℝ)) (card_union_add_card_inter A B.val)
      push_cast [mem_family.mp hA, mem_family.mp B.property] at count
      have small : ((A ∪ B.val).card : ℝ) < b := by exact_mod_cast hB
      rw [mean, le_abs]
      left
      change _ ≤ ((A ∩ B.val).card : ℝ) - _
      linarith
    _ ≤ variance L X / t ^ 2 := chebyshev L X ht
    _ ≤ (n : ℝ) / t ^ 2 := div_le_div_of_nonneg_right var (sq_nonneg t)

end

end Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Slice
