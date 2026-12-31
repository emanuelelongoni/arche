import Mathlib

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets3.SmallMember

open Finset

variable {α : Type*} [DecidableEq α]

def traceCount (F : Finset (Finset α)) (T U : Finset α) : ℕ :=
  (F.filter fun S => S ∩ T = U).card

def layer (F : Finset (Finset α)) (T : Finset α) (j : ℕ) : ℕ :=
  (F.filter fun S => (S ∩ T).card = j).card

def occurrences (F : Finset (Finset α)) (i : α) : ℕ :=
  (F.filter fun S => i ∈ S).card

def UnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

theorem trace_bound (F : Finset (Finset α)) (T U : Finset α) (closed : UnionClosed F)
    (hT : T ∈ F) : traceCount F T U ≤ traceCount F T T := by
  apply card_le_card_of_injOn (fun S => S ∪ T)
  · intro S h
    change S ∈ F.filter (fun A => A ∩ T = U) at h
    change S ∪ T ∈ F.filter (fun A => A ∩ T = T)
    exact mem_filter.mpr ⟨closed S (mem_filter.mp h).1 T hT, union_inter_cancel_right⟩
  · intro S hS R hR equal
    change S ∈ F.filter (fun A => A ∩ T = U) at hS
    change R ∈ F.filter (fun A => A ∩ T = U) at hR
    have outside := congrArg (fun A : Finset α => A \ T) equal
    rw [union_sdiff_right, union_sdiff_right] at outside
    calc
      S = (S \ T) ∪ (S ∩ T) := (sdiff_union_inter _ _).symm
      _ = (R \ T) ∪ (R ∩ T) := by
        rw [outside, (mem_filter.mp hS).2, (mem_filter.mp hR).2]
      _ = R := sdiff_union_inter _ _

private theorem layer_empty (F : Finset (Finset α)) (T : Finset α) :
    layer F T 0 = traceCount F T ∅ := by
  simp [layer, traceCount]

private theorem layer_full (F : Finset (Finset α)) (T : Finset α) :
    layer F T T.card = traceCount F T T := by
  unfold layer traceCount
  congr 1
  ext S
  simp only [mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun h => eq_of_subset_of_card_le inter_subset_right h.ge, fun h => congrArg card h⟩

private theorem layer_zero_le_full (F : Finset (Finset α)) (T : Finset α)
    (closed : UnionClosed F) (hT : T ∈ F) : layer F T 0 ≤ layer F T T.card := by
  rw [layer_empty, layer_full]
  exact trace_bound F T ∅ closed hT

theorem layer_sum (F : Finset (Finset α)) (T : Finset α) (j : ℕ) :
    layer F T j = ∑ U ∈ T.powersetCard j, traceCount F T U := by
  unfold layer
  rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ T) (t := T.powersetCard j)]
  · apply sum_congr rfl
    intro U hU
    unfold traceCount
    congr 1
    ext S
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, h.2 ▸ (mem_powersetCard.mp hU).2⟩, h.2⟩
  · intro S h
    exact mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp h).2⟩

private theorem layer_one_le_full (F : Finset (Finset α)) (T : Finset α)
    (closed : UnionClosed F) (hT : T ∈ F) : layer F T 1 ≤ T.card * layer F T T.card := by
  rw [layer_sum, layer_full]
  calc
    (∑ U ∈ T.powersetCard 1, traceCount F T U) ≤ ∑ _U ∈ T.powersetCard 1, traceCount F T T :=
      sum_le_sum (fun U _ => trace_bound F T U closed hT)
    _ = _ := by simp [card_powersetCard]

private theorem layer_maps (F : Finset (Finset α)) (T : Finset α)
    (S : Finset α) (_h : S ∈ F) : (S ∩ T).card ∈ range (T.card + 1) :=
  mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_right))

theorem cardinal_by_layers (F : Finset (Finset α)) (T : Finset α) :
    F.card = ∑ j ∈ range (T.card + 1), layer F T j :=
  card_eq_sum_card_fiberwise (layer_maps F T)

private theorem pair_incidence (F : Finset (Finset α)) (T : Finset α) :
    (∑ i ∈ T, occurrences F i) = ∑ S ∈ F, (S ∩ T).card := by
  simp only [occurrences, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  congr 1
  ext i
  simp [and_comm]

theorem incidence_by_layers (F : Finset (Finset α)) (T : Finset α) :
    (∑ i ∈ T, occurrences F i) = ∑ j ∈ range (T.card + 1), j * layer F T j := by
  rw [pair_incidence]
  have sums := sum_fiberwise_of_maps_to' (layer_maps F T) (fun j => j)
  rw [← sums]
  simp [layer, mul_comm]

private theorem singleton_case (F : Finset (Finset α)) (T : Finset α)
    (closed : UnionClosed F) (hT : T ∈ F) (size : T.card = 1) :
    ∀ i ∈ T, F.card ≤ 2 * occurrences F i := by
  have count := cardinal_by_layers F T
  have inc := incidence_by_layers F T
  have lower := layer_zero_le_full F T closed hT
  rw [size] at count inc lower
  norm_num [sum_range_succ] at count inc
  obtain ⟨j, rfl⟩ := card_eq_one.mp size
  intro i hi
  simp only [mem_singleton] at hi
  subst i
  simp only [sum_singleton] at inc
  omega

private theorem pair_case (F : Finset (Finset α)) (T : Finset α)
    (closed : UnionClosed F) (hT : T ∈ F) (size : T.card = 2) :
    ∃ i ∈ T, F.card ≤ 2 * occurrences F i := by
  have count := cardinal_by_layers F T
  have inc := incidence_by_layers F T
  have lower := layer_zero_le_full F T closed hT
  rw [size] at count inc lower
  norm_num [sum_range_succ] at count inc
  by_contra! h
  have hpos : T.Nonempty := card_pos.mp (by omega)
  have tooSmall := sum_lt_sum_of_nonempty hpos h
  rw [← mul_sum, sum_const, nsmul_eq_mul, size] at tooSmall
  omega

private theorem triple_case (F : Finset (Finset α)) (T : Finset α)
    (closed : UnionClosed F) (hT : T ∈ F) (size : T.card = 3) :
    ∃ i ∈ T, 2 * F.card ≤ 5 * occurrences F i := by
  have count := cardinal_by_layers F T
  have inc := incidence_by_layers F T
  have lower0 := layer_zero_le_full F T closed hT
  have lower1 := layer_one_le_full F T closed hT
  rw [size] at count inc lower0 lower1
  norm_num [sum_range_succ] at count inc
  by_contra! h
  have hpos : T.Nonempty := card_pos.mp (by omega)
  have tooSmall := sum_lt_sum_of_nonempty hpos h
  rw [← mul_sum, sum_const, nsmul_eq_mul, size] at tooSmall
  omega

theorem solution (F : Finset (Finset α)) (T : Finset α) (closed : UnionClosed F) (hT : T ∈ F) :
    (T.card = 1 → ∀ i ∈ T, F.card ≤ 2 * occurrences F i) ∧
    (T.card = 2 → ∃ i ∈ T, F.card ≤ 2 * occurrences F i) ∧
    (T.card = 3 → ∃ i ∈ T, 2 * F.card ≤ 5 * occurrences F i) ∧
    (3 - Real.sqrt 5) / 2 < (2 / 5 : ℝ) := by
  refine ⟨singleton_case F T closed hT, pair_case F T closed hT, triple_case F T closed hT, ?_⟩
  have lower : (11 / 5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

end Arche.Lessons.Astra.ProbEntropyChanceAndNets3.SmallMember
