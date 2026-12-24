import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Thinly spread sets of positive integers (`fld.parameter.hilbert`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.ThinSets

open Finset

open Classical in
/-- The elements of `A` from `1` to `N`. -/
noncomputable def upTo (A : Set ℕ) (N : ℕ) : Finset ℕ := (Icc 1 N).filter fun a => a ∈ A

theorem mem_upTo {A : Set ℕ} {N a : ℕ} : a ∈ upTo A N ↔ (1 ≤ a ∧ a ≤ N) ∧ a ∈ A := by
  classical
  unfold upTo; rw [mem_filter, mem_Icc]

/-- The number of the elements of `A` from `1` to `N`. -/
noncomputable def count (A : Set ℕ) (N : ℕ) : ℕ := (upTo A N).card

/-- `A` has at most `C N^{1-δ}` elements up to `N`, for some `C` and some `δ > 0`. -/
def Thin (A : Set ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 1 ≤ N → (count A N : ℝ) ≤ C * (N : ℝ) ^ (1 - δ)

theorem count_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : count A N ≤ count B N := by
  exact card_le_card fun a ha => mem_upTo.2 ⟨(mem_upTo.1 ha).1, h (mem_upTo.1 ha).2⟩

theorem Thin.mono {A B : Set ℕ} (h : A ⊆ B) (hB : Thin B) : Thin A := by
  obtain ⟨C, δ, hδ, hC⟩ := hB
  exact ⟨C, δ, hδ, fun N hN => le_trans (by exact_mod_cast count_mono h N) (hC N hN)⟩

theorem Thin.union {A B : Set ℕ} (hA : Thin A) (hB : Thin B) : Thin (A ∪ B) := by
  classical
  obtain ⟨C, δ, hδ, hC⟩ := hA
  obtain ⟨C', δ', hδ', hC'⟩ := hB
  refine ⟨|C| + |C'|, min δ δ', lt_min hδ hδ', fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : count (A ∪ B) N ≤ count A N + count B N := by
    unfold count
    refine le_trans (card_le_card fun a ha => ?_) (card_union_le _ _)
    rcases mem_upTo.1 ha with ⟨h, h' | h'⟩
    · exact mem_union_left _ (mem_upTo.2 ⟨h, h'⟩)
    · exact mem_union_right _ (mem_upTo.2 ⟨h, h'⟩)
  have h2 : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN' (by linarith [min_le_left δ δ'])
  have h3 : (N : ℝ) ^ (1 - δ') ≤ (N : ℝ) ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN' (by linarith [min_le_right δ δ'])
  have p2 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by positivity
  have p3 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - δ') := by positivity
  calc (count (A ∪ B) N : ℝ) ≤ count A N + count B N := by exact_mod_cast h1
    _ ≤ |C| * (N : ℝ) ^ (1 - δ) + |C'| * (N : ℝ) ^ (1 - δ') := add_le_add
        ((hC N hN).trans (mul_le_mul_of_nonneg_right (le_abs_self C) p2))
        ((hC' N hN).trans (mul_le_mul_of_nonneg_right (le_abs_self C') p3))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

theorem thin_finite {A : Set ℕ} (hA : A.Finite) : Thin A := by
  classical
  refine ⟨hA.toFinset.card, 1, one_pos, fun N _ => ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one]
  exact_mod_cast card_le_card fun a ha => hA.mem_toFinset.2 (mem_upTo.1 ha).2

/-- A finite union of thinly spread sets is thinly spread. -/
theorem thin_iUnion {ι : Type*} (s : Finset ι) (A : ι → Set ℕ) (h : ∀ i ∈ s, Thin (A i)) :
    Thin (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using thin_finite Set.finite_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (by simp)).union (ih fun i hi => h i (by simp [hi]))

/-- Outside of a thinly spread set there are infinitely many positive integers. -/
theorem Thin.infinite_compl {A : Set ℕ} (hA : Thin A) : {a : ℕ | 0 < a ∧ a ∉ A}.Infinite := by
  classical
  intro hfin
  obtain ⟨C, δ, hδ, hC⟩ := hA.union (thin_finite hfin)
  -- the union contains all positive integers, so `N ≤ C N^{1-δ}`
  have h (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ^ δ ≤ C := by
    have h1 := hC N hN
    have h2 : count (A ∪ {a : ℕ | 0 < a ∧ a ∉ A}) N = N := by
      have : upTo (A ∪ {a : ℕ | 0 < a ∧ a ∉ A}) N = Icc 1 N := by
        ext a
        rw [mem_upTo, mem_Icc, and_iff_left_iff_imp]
        intro ha
        by_cases h : a ∈ A
        · exact Or.inl h
        · exact Or.inr ⟨ha.1, h⟩
      rw [count, this, Nat.card_Icc, Nat.add_sub_cancel]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [h2] at h1
    have h3 : (N : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add hN0]; simp
    exact le_of_mul_le_mul_right (h3.symm.trans_le h1) (Real.rpow_pos_of_pos hN0 _)
  have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hk⟩ := ((ht.eventually_gt_atTop C).and (Filter.eventually_ge_atTop 1)).exists
  exact absurd (h k hk) (not_le.2 hk1)

/-- If any `k + 1` elements of a set in `[l, l + w]` are spread over at least `g`, the set has at
most `k (w / g + 1)` elements. -/
theorem card_of_gaps {S : Finset ℕ} {k : ℕ} {l w g : ℝ} (hg : 0 < g) (hw : 0 ≤ w)
    (hS : ∀ a ∈ S, l ≤ a ∧ (a : ℝ) ≤ l + w)
    (hgap : ∀ T ⊆ S, T.card = k + 1 → ∃ a ∈ T, ∃ b ∈ T, g ≤ (b : ℝ) - a) :
    (S.card : ℝ) ≤ k * (w / g + 1) := by
  let f : ℕ → ℕ := fun a => ⌊((a : ℝ) - l) / g⌋₊
  have h1 : S.card ≤ k * (S.image f).card := by
    refine card_le_mul_card_image S k fun b _ => ?_
    by_contra hcon
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hcon))
    obtain ⟨a, ha, c, hc, hac⟩ := hgap T (hT.trans (filter_subset _ _)) hcard
    have ha' := mem_filter.1 (hT ha)
    have hc' := mem_filter.1 (hT hc)
    have h1 : (b : ℝ) ≤ ((a : ℝ) - l) / g := by
      rw [← ha'.2]; exact Nat.floor_le (div_nonneg (by linarith [(hS a ha'.1).1]) hg.le)
    have h2 : ((c : ℝ) - l) / g < b + 1 := by
      rw [← hc'.2]; exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hg] at h1
    rw [div_lt_iff₀ hg] at h2
    nlinarith
  have h2 : S.image f ⊆ range (⌊w / g⌋₊ + 1) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(hS a ha).2]) hg.le)
  have h3 := h1.trans (Nat.mul_le_mul_left k (card_le_card h2))
  rw [card_range] at h3
  calc (S.card : ℝ) ≤ k * (⌊w / g⌋₊ + 1) := by exact_mod_cast h3
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith [Nat.floor_le (div_nonneg hw hg.le)]) (by positivity)

/-- The last computation of Step 3. If the first and the last of any `k + 1` elements
`a₀ < ⋯ < a_k` with `a₀ ≥ T` differ by at least `c a₀^δ`, the set is thinly spread. -/
theorem thin_of_gaps {A : Set ℕ} {k T : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : ∀ S : Finset ℕ, (∀ a ∈ S, a ∈ A ∧ T ≤ a) → S.card = k + 1 →
      ∃ a ∈ S, ∃ b ∈ S, (∀ x ∈ S, a ≤ x) ∧ c * (a : ℝ) ^ δ ≤ (b : ℝ) - a) : Thin A := by
  classical
  let ε := 1 - δ
  have hε : 0 < ε := by simp only [ε]; linarith
  -- between `N/2` and `N`
  let B : ℝ := k * (2 ^ δ / c + 1)
  have hB : 0 ≤ B := by positivity
  have step (N : ℕ) (hN : 1 ≤ N) (hT : 2 * T ≤ N) :
      (count A N : ℝ) ≤ count A (N / 2) + B * (N : ℝ) ^ ε := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    let S := (Ioc (N / 2) N).filter fun a => a ∈ A
    have h1 : count A N ≤ count A (N / 2) + S.card := by
      unfold count
      refine le_trans (card_le_card fun a ha => ?_) (card_union_le _ _)
      rw [mem_upTo] at ha
      by_cases h : a ≤ N / 2
      · exact mem_union_left _ (mem_upTo.2 ⟨⟨ha.1.1, h⟩, ha.2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_Ioc.2 ⟨not_le.1 h, ha.1.2⟩, ha.2⟩)
    have hmem {a : ℕ} (ha : a ∈ S) : (N : ℝ) / 2 ≤ a ∧ (a : ℝ) ≤ N / 2 + N / 2 ∧ T ≤ a ∧ a ∈ A := by
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      obtain ⟨h3, h4⟩ := mem_Ioc.1 h1
      have h5 : N ≤ 2 * a := by omega
      have h5' : (N : ℝ) ≤ 2 * a := by exact_mod_cast h5
      have h4' : (a : ℝ) ≤ N := by exact_mod_cast h4
      exact ⟨by linarith, by linarith, by omega, h2⟩
    have hg : 0 < c * ((N : ℝ) / 2) ^ δ := by positivity
    have h2 := card_of_gaps (S := S) (k := k) hg (by positivity : (0 : ℝ) ≤ N / 2)
      (fun a ha => ⟨(hmem ha).1, (hmem ha).2.1⟩) fun U hU hcard => by
        obtain ⟨a, ha, b, hb, -, hab⟩ := hgap U
          (fun a ha => ⟨(hmem (hU ha)).2.2.2, (hmem (hU ha)).2.2.1⟩) hcard
        exact ⟨a, ha, b, hb, (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (hmem (hU ha)).1 hδ.le) hc.le).trans hab⟩
    have h3 : (N : ℝ) / 2 / (c * ((N : ℝ) / 2) ^ δ) ≤ 2 ^ δ / c * (N : ℝ) ^ ε := by
      have e1 : ((N : ℝ) / 2) ^ δ = (N : ℝ) ^ δ / 2 ^ δ := Real.div_rpow hN0.le (by norm_num) δ
      have e2 : (N : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ ε := by
        rw [← Real.rpow_add hN0]; simp [ε]
      have p1 : (0 : ℝ) < (N : ℝ) ^ δ := by positivity
      have p2 : (0 : ℝ) < (2 : ℝ) ^ δ := by positivity
      have e3 : (N : ℝ) / 2 / (c * ((N : ℝ) / 2) ^ δ) = 2 ^ δ / c * (N : ℝ) ^ ε / 2 := by
        rw [e1]
        nth_rewrite 1 [e2]
        field_simp
      rw [e3]
      have : 0 ≤ 2 ^ δ / c * (N : ℝ) ^ ε := by positivity
      linarith
    have h4 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    have h5 : (S.card : ℝ) ≤ B * (N : ℝ) ^ ε := by
      refine h2.trans ?_
      rw [show B * (N : ℝ) ^ ε = k * (2 ^ δ / c * (N : ℝ) ^ ε + (N : ℝ) ^ ε) by simp only [B]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (count A N : ℝ) ≤ count A (N / 2) + S.card := by exact_mod_cast h1
      _ ≤ _ := by linarith
  -- the sum over `N/2, N/4, …`
  let r : ℝ := (1 / 2 : ℝ) ^ ε
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hr0 : 0 < r := by positivity
  let K : ℝ := 2 * T + B / (1 - r)
  have hK : 0 ≤ K := add_nonneg (by positivity) (div_nonneg hB (by linarith))
  have hKB : r * K + B ≤ K := by
    have : B / (1 - r) * (1 - r) = B := div_mul_cancel₀ _ (by linarith)
    have h2 : (0 : ℝ) ≤ 2 * T * (1 - r) := mul_nonneg (by positivity) (by linarith)
    have : K * (1 - r) = 2 * T * (1 - r) + B := by simp only [K]; rw [add_mul, this]
    linarith
  refine ⟨K, δ, hδ, fun N hN => ?_⟩
  change _ ≤ K * (N : ℝ) ^ ε
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h4 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    by_cases hT : 2 * T ≤ N
    · have hhalf : (count A (N / 2) : ℝ) ≤ K * (r * (N : ℝ) ^ ε) := by
        rcases Nat.eq_zero_or_pos (N / 2) with h0 | h0
        · rw [h0]; have : count A 0 = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => by
            have := (mem_upTo.1 ha).1; omega)
          rw [this]; push_cast; positivity
        · refine (ih (N / 2) (by omega) h0).trans (mul_le_mul_of_nonneg_left ?_ hK)
          rw [← Real.mul_rpow (by norm_num) hN0.le]
          refine Real.rpow_le_rpow (by positivity) ?_ hε.le
          have : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
          linarith
      calc (count A N : ℝ) ≤ _ := step N hN hT
        _ ≤ (r * K + B) * (N : ℝ) ^ ε := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hKB (by positivity)
    · have h1 : count A N ≤ N := by
        have := card_le_card (fun a ha => mem_Icc.2 (mem_upTo.1 ha).1 : upTo A N ⊆ Icc 1 N)
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      have h2 : (count A N : ℝ) ≤ 2 * T := by exact_mod_cast h1.trans (by omega)
      have h3 : (2 * T : ℝ) ≤ K := by
        simp only [K]; linarith [div_nonneg hB (by linarith : (0 : ℝ) ≤ 1 - r)]
      nlinarith

end Arche.Lessons.MissingAlgebra.Parameters.ThinSets
