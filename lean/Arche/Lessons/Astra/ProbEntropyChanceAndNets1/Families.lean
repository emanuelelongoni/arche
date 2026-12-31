import Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Slice
import Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Layers

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Families

open Finset Slice Layers

def whole (n a b : ℕ) : Finset (Finset (Fin n)) := family n a ∪ large n b

def badPairs {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (F ×ˢ F).filter fun AB => AB.1 ∪ AB.2 ∉ F

def goodPairs {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (F ×ˢ F).filter fun AB => AB.1 ∪ AB.2 ∈ F

theorem pair_partition {n : ℕ} (F : Finset (Finset (Fin n))) :
    (goodPairs F).card + (badPairs F).card = F.card ^ 2 := by
  simpa [goodPairs, badPairs, card_product, pow_two] using
    (card_filter_add_card_filter_not (s := F ×ˢ F) fun AB => AB.1 ∪ AB.2 ∈ F)

noncomputable def share {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : ℝ :=
  ((F.filter (i ∈ ·)).card : ℝ) / F.card

theorem whole_nonempty {n a b : ℕ} (h : a ≤ n) : (whole n a b).Nonempty :=
  (family_nonempty h).mono subset_union_left

theorem whole_card {n a b : ℕ} (h : a < b) :
    (whole n a b).card = (family n a).card + (large n b).card := by
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro S hS hL
  exact h.not_ge ((mem_family.mp hS) ▸ (mem_large.mp hL))

theorem tail_share_le {n a b : ℕ} (aLe : a ≤ n) :
    ((large n b).card : ℝ) / (whole n a b).card ≤ ((large n b).card : ℝ) / n.choose a := by
  rw [← family_card]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
  · exact_mod_cast card_pos.mpr (family_nonempty aLe)
  · exact_mod_cast card_le_card (subset_union_left : family n a ⊆ whole n a b)

theorem slice_bad_bound {n a b : ℕ} (ha : 2 ≤ a) (aLe : a ≤ n) {t : ℝ} (ht : 0 < t)
    (margin : (b : ℝ) + t ≤ 2 * a - (a : ℝ) ^ 2 / n) :
    (((family n a ×ˢ family n a).filter (fun AB => (AB.1 ∪ AB.2).card < b)).card : ℝ) ≤
      ((family n a).card : ℝ) ^ 2 * ((n : ℝ) / t ^ 2) := by
  let S := family n a
  let B := (S ×ˢ S).filter fun AB => (AB.1 ∪ AB.2).card < b
  have count : B.card = ∑ A ∈ S, (S.filter fun C => (A ∪ C).card < b).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
    · apply sum_congr rfl
      intro A hA
      have row : B.filter (fun AB => AB.1 = A) = {A} ×ˢ S.filter (fun C => (A ∪ C).card < b) := by
        ext ⟨x, y⟩
        simp [B, and_assoc, and_comm]
        grind
      rw [row, card_product, card_singleton, one_mul]
    · intro AB h
      exact (mem_product.mp (mem_filter.mp h).1).1
  change (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 * _
  rw [count, Nat.cast_sum]
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (family_nonempty aLe)
  calc
    (∑ A ∈ S, ((S.filter fun C => (A ∪ C).card < b).card : ℝ))
        ≤ ∑ _A ∈ S, (S.card : ℝ) * ((n : ℝ) / t ^ 2) := by
      apply sum_le_sum
      intro A hA
      have h := (div_le_iff₀ pos).mp (bad_row ha aLe ht margin hA)
      simpa only [mul_comm] using h
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem bad_share_le {n a b : ℕ} (ha : 2 ≤ a) (aLe : a ≤ n) {t : ℝ} (ht : 0 < t)
    (margin : (b : ℝ) + t ≤ 2 * a - (a : ℝ) ^ 2 / n) :
    ((badPairs (whole n a b)).card : ℝ) / ((whole n a b).card : ℝ) ^ 2 ≤
      (n : ℝ) / t ^ 2 + 2 * ((large n b).card : ℝ) / (whole n a b).card := by
  let S := family n a
  let U := large n b
  let F := whole n a b
  let B := (S ×ˢ S).filter fun AB => (AB.1 ∪ AB.2).card < b
  have subset : badPairs F ⊆ B ∪ (U ×ˢ F) ∪ (F ×ˢ U) := by
    intro AB hAB
    obtain ⟨hF, hbad⟩ := mem_filter.mp hAB
    obtain ⟨hA, hB⟩ := mem_product.mp hF
    rcases mem_union.mp hA with hsA | huA
    · rcases mem_union.mp hB with hsB | huB
      · have below : (AB.1 ∪ AB.2).card < b :=
          lt_of_not_ge (fun h => hbad (mem_union_right _ (mem_large.mpr h)))
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hsA, hsB⟩, below⟩))
      · exact mem_union_right _ (mem_product.mpr ⟨hA, huB⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨huA, hB⟩))
  have card : (badPairs F).card ≤ B.card + U.card * F.card + F.card * U.card := by
    refine (card_le_card subset).trans ?_
    have first := card_union_le B (U ×ˢ F)
    have second := card_union_le (B ∪ (U ×ˢ F)) (F ×ˢ U)
    simp only [card_product] at first second
    omega
  have cardR : ((badPairs F).card : ℝ) ≤
      (B.card : ℝ) + (U.card : ℝ) * F.card + (F.card : ℝ) * U.card := by exact_mod_cast card
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr (whole_nonempty aLe)
  have size : (S.card : ℝ) ≤ F.card :=
    by exact_mod_cast card_le_card (subset_union_left : S ⊆ F)
  have inside := slice_bad_bound ha aLe ht margin
  change (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 * _ at inside
  have inside' := inside.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2) (by positivity))
  change ((badPairs F).card : ℝ) / (F.card : ℝ) ^ 2 ≤ (n : ℝ) / t ^ 2 + 2 * (U.card : ℝ) / F.card
  apply (div_le_iff₀ (sq_pos_of_pos pos)).2
  calc
    ((badPairs F).card : ℝ) ≤ (B.card : ℝ) + U.card * F.card + F.card * U.card := cardR
    _ ≤ (F.card : ℝ) ^ 2 * ((n : ℝ) / t ^ 2) + U.card * F.card + F.card * U.card := by gcongr
    _ = _ := by field_simp; ring

theorem shares_equal (n a b : ℕ) (i j : Fin n) : share (whole n a b) i = share (whole n a b) j := by
  let e := Equiv.swap i j
  let M := (Equiv.finsetCongr e).toEmbedding
  have mapped : ((whole n a b).filter (i ∈ ·)).map M = (whole n a b).filter (j ∈ ·) := by
    ext S
    change S ∈ (((whole n a b).filter (i ∈ ·)).map (Equiv.finsetCongr e).toEmbedding) ↔ _
    rw [mem_map_equiv, mem_filter, mem_filter]
    simp only [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, whole, mem_union, mem_family,
      mem_large, card_map, mem_map_equiv, Equiv.symm_symm]
    simp [e, Equiv.swap_apply_left]
  simp only [share]
  rw [← mapped, card_map]

theorem share_error {n a b : ℕ} (ha : 1 ≤ a) (aLe : a ≤ n) (hab : a < b) (i : Fin n) :
    |share (whole n a b) i - (a : ℝ) / n| ≤ ((large n b).card : ℝ) / (whole n a b).card := by
  let S := family n a
  let U := large n b
  let F := whole n a b
  let p := (a : ℝ) / n
  let : Nonempty ↥S := by obtain ⟨A, hA⟩ := family_nonempty aLe; exact ⟨⟨A, hA⟩⟩
  have incidence := containment aLe ({i} : Finset (Fin n)) (by simpa using ha)
  rw [uniform_event] at incidence
  have slice : ((S.filter (i ∈ ·)).card : ℝ) = p * S.card := by
    apply (div_eq_iff (by exact_mod_cast (card_pos.mpr (family_nonempty aLe)).ne')).mp
    simpa [S, p] using incidence
  have card : (F.card : ℝ) = (S.card : ℝ) + U.card := by exact_mod_cast whole_card (n := n) hab
  have counts : ((F.filter (i ∈ ·)).card : ℝ) =
      ((S.filter (i ∈ ·)).card : ℝ) + ((U.filter (i ∈ ·)).card : ℝ) := by
    change (((S ∪ U).filter (i ∈ ·)).card : ℝ) = _
    rw [filter_union, card_union_of_disjoint, Nat.cast_add]
    rw [disjoint_left]
    intro A hS hU
    exact hab.not_ge ((mem_family.mp (mem_filter.mp hS).1) ▸ (mem_large.mp (mem_filter.mp hU).1))
  have upper : ((U.filter (i ∈ ·)).card : ℝ) ≤ U.card := by exact_mod_cast card_filter_le U _
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr (whole_nonempty aLe)
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).2
    simpa using (show (a : ℝ) ≤ n by exact_mod_cast aLe)
  change |((F.filter (i ∈ ·)).card : ℝ) / F.card - p| ≤ (U.card : ℝ) / F.card
  rw [counts, slice, abs_le]
  have difference : (p * (S.card : ℝ) + ((U.filter (i ∈ ·)).card : ℝ)) / F.card - p =
      (((U.filter (i ∈ ·)).card : ℝ) - p * U.card) / F.card := by
    apply (eq_div_iff pos.ne').2
    rw [sub_mul, div_mul_cancel₀ _ pos.ne', card]
    ring
  rw [difference, ← neg_div]
  constructor <;> apply (div_le_div_iff_of_pos_right pos).2
  · have := mul_le_mul_of_nonneg_right p1 (Nat.cast_nonneg U.card)
    linarith [(Nat.cast_nonneg ((U.filter (i ∈ ·)).card) : (0 : ℝ) ≤ _)]
  · linarith [mul_nonneg p0 (Nat.cast_nonneg U.card)]

end Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Families
