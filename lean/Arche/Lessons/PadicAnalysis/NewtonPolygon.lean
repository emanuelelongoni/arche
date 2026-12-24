import Arche.Lessons.PadicAnalysis.NewtonShape
import Arche.Lessons.PadicAnalysis.Shared

open Finset Polynomial
namespace Arche.Lessons.PadicAnalysis.NewtonPolygon
open NewtonShape

variable {K : Type*} [NormedField K]

open Classical in
/-- `v x = -log |x|`, with `v 0 = ∞`. -/
noncomputable def value (x : K) : WithTop ℝ := if x = 0 then ⊤ else ((-Real.log ‖x‖ : ℝ) : WithTop ℝ)

/-- The Newton polygon of `f`: the largest convex function on `[0, deg f]` with `φ i ≤ v (a i)`. -/
def IsPolygon (f : K[X]) (φ : ℝ → ℝ) : Prop :=
  Largest f.natDegree (fun i => value (f.coeff i)) φ

lemma value_of_ne {x : K} (h : x ≠ 0) : value x = ((-Real.log ‖x‖ : ℝ) : WithTop ℝ) := by
  simp [value, h]

lemma le_value {x : K} {r : ℝ} (h : ‖x‖ ≤ Real.exp (-r)) : (r : WithTop ℝ) ≤ value x := by
  by_cases z : x = 0
  · simp [value, z]
  rw [value_of_ne z, WithTop.coe_le_coe, le_neg]
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr z)).mpr h

lemma eq_value {x : K} {r : ℝ} (h : ‖x‖ = Real.exp (-r)) : value x = r := by
  have z : x ≠ 0 := norm_pos_iff.mp (h ▸ Real.exp_pos _)
  rw [value_of_ne z, h, Real.log_exp, neg_neg]

/-- The roots, listed so that the values `v (α 0) ≤ v (α 1) ≤ ⋯` increase. -/
lemma ordered (s : Multiset K) : ∃ α : ℕ → K, s = (range s.card).val.map α ∧
    ∀ i j, i ≤ j → j < s.card → -Real.log ‖α i‖ ≤ -Real.log ‖α j‖ := by
  let g : Fin s.toList.length → K := s.toList.get
  let σ := Tuple.sort fun i => -Real.log ‖g i‖
  have len : s.toList.length = s.card := s.length_toList
  refine ⟨fun k => if h : k < s.toList.length then g (σ ⟨k, h⟩) else 0, ?_, fun i j ij hj => ?_⟩
  · have e : s = (univ : Finset (Fin s.toList.length)).val.map fun i => g (σ i) := by
      conv_lhs => rw [← s.coe_toList, ← List.ofFn_get s.toList]
      rw [← Fin.univ_val_map, show (fun i => g (σ i)) = g ∘ σ from rfl, ← Multiset.map_map]
      congr 1
      exact (congrArg Finset.val (map_univ_equiv σ)).symm
    conv_lhs => rw [e]
    have : range s.toList.length = (univ : Finset (Fin s.toList.length)).map Fin.valEmbedding := by
      ext i
      simp
    rw [← len, this, map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [-Multiset.length_toList]
  · rw [← len] at hj
    simp only [hj, ij.trans_lt hj, dite_true]
    exact Tuple.monotone_sort (fun i => -Real.log ‖g i‖) (show (⟨i, _⟩ : Fin _) ≤ ⟨j, _⟩ from ij)

/-- Among the sums of `k` of the numbers `w 0 ≤ w 1 ≤ ⋯` the first one is the least. It is smaller
than all others if `w (k-1) < w k`. -/
lemma least_sum {w : ℕ → ℝ} {n k : ℕ} (hw : ∀ i j, i ≤ j → j < n → w i ≤ w j) {t : Finset ℕ}
    (ht : t ⊆ range n) (hk : #t = k) : ∑ i ∈ range k, w i ≤ ∑ i ∈ t, w i ∧
      (t ≠ range k → w (k-1) < w k → ∑ i ∈ range k, w i < ∑ i ∈ t, w i) := by
  have card : #(t \ range k) = #(range k \ t) := card_sdiff_comm (by simp [hk])
  have diff := sum_sdiff_sub_sum_sdiff (s₁ := range k) (s₂ := t) (f := w)
  by_cases e : t = range k
  · simp [e]
  have ne : (t \ range k).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => e (eq_of_subset_of_card_le h (by simp [hk]))
  obtain ⟨q, hq⟩ := ne
  have kn : k < n := by
    have a := mem_sdiff.mp hq
    have b := mem_range.mp (ht a.1)
    have c := mt mem_range.mpr a.2
    omega
  have up : #(t \ range k) • w k ≤ ∑ i ∈ t \ range k, w i := card_nsmul_le_sum _ _ _ fun i hi => by
    have a := mem_sdiff.mp hi
    exact hw _ _ (not_lt.mp (mt mem_range.mpr a.2)) (mem_range.mp (ht a.1))
  have low : ∑ i ∈ range k \ t, w i ≤ #(range k \ t) • w (k-1) := sum_le_card_nsmul _ _ _ fun i hi => by
    have a := mem_range.mp (mem_sdiff.mp hi).1
    exact hw _ _ (by omega) (by omega)
  have pos : (0:ℝ) < #(t \ range k) := by exact_mod_cast card_pos.mpr ⟨q, hq⟩
  rw [← card] at low
  simp only [nsmul_eq_mul] at up low
  constructor
  · have := mul_le_mul_of_nonneg_left (hw (k-1) k (by omega) kn) pos.le
    linarith
  · intro _ lt
    have := mul_lt_mul_of_pos_left lt pos
    linarith

lemma norm_prod {α : ℕ → K} (t : Finset ℕ) (h : ∀ i ∈ t, α i ≠ 0) :
    ‖∏ i ∈ t, α i‖ = Real.exp (-∑ i ∈ t, -Real.log ‖α i‖) := by
  rw [_root_.norm_prod, sum_neg_distrib, neg_neg, Real.exp_sum]
  exact prod_congr rfl fun i hi => (Real.exp_log (norm_pos_iff.mpr (h i hi))).symm

variable [IsUltrametricDist K]

/-- Step 1. The sum of all products of `k` different roots has at least the value `s_k`, with
equality when all `k` products are one, or when `v (α k) < v (α (k+1))`. -/
lemma esymm_size {α : ℕ → K} {n k : ℕ} (hk : k ≤ n) (nz : ∀ i < n, α i ≠ 0)
    (mono : ∀ i j, i ≤ j → j < n → -Real.log ‖α i‖ ≤ -Real.log ‖α j‖) :
    ‖((range n).val.map α).esymm k‖ ≤ Real.exp (-∑ i ∈ range k, -Real.log ‖α i‖) ∧
    (k = 0 ∨ k = n ∨ -Real.log ‖α (k-1)‖ < -Real.log ‖α k‖ →
      ‖((range n).val.map α).esymm k‖ = Real.exp (-∑ i ∈ range k, -Real.log ‖α i‖)) := by
  rw [esymm_map_val]
  have size (t : Finset ℕ) (ht : t ∈ powersetCard k (range n)) :
      ‖∏ i ∈ t, α i‖ = Real.exp (-∑ i ∈ t, -Real.log ‖α i‖) :=
    norm_prod t fun i hi => nz i (mem_range.mp ((mem_powersetCard.mp ht).1 hi))
  constructor
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun t ht => ?_
    rw [size t ht, Real.exp_le_exp, neg_le_neg_iff]
    exact (least_sum mono (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2).1
  intro cases
  have first : range k ∈ powersetCard k (range n) :=
    mem_powersetCard.mpr ⟨range_mono hk, card_range k⟩
  have rest : ‖∑ t ∈ (powersetCard k (range n)).erase (range k), ∏ i ∈ t, α i‖ <
      ‖∏ i ∈ range k, α i‖ := by
    refine sum_induction _ (fun x => ‖x‖ < ‖∏ i ∈ range k, α i‖) (fun a b ha hb =>
      (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)) ?_ fun t ht => ?_
    · rw [norm_zero, size _ first]
      exact Real.exp_pos _
    · obtain ⟨ne, ht⟩ := mem_erase.mp ht
      obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
      rw [size t ht, size _ first, Real.exp_lt_exp, neg_lt_neg_iff]
      refine (least_sum mono sub card).2 ne ?_
      rcases cases with rfl | rfl | lt
      · exact (ne (by simpa using card)).elim
      · exact (ne (eq_of_subset_of_card_le sub (by simp [card]))).elim
      · exact lt
  rw [← add_sum_erase _ _ first, add_comm, (Padic.Ultrametric.laws K).1 _ _ rest.ne,
    max_eq_right rest.le, size _ first]

/-- Step 1, for the coefficients: `v (a (n-k)) ≥ v (a n) + s_k`, with equality as above. -/
lemma coeff_value {f : K[X]} (hs : f.Splits) {α : ℕ → K} {n : ℕ} (hn : f.natDegree = n)
    (hα : f.roots = (range n).val.map α) (nz : ∀ i < n, α i ≠ 0) (lead : f.leadingCoeff ≠ 0)
    (mono : ∀ i j, i ≤ j → j < n → -Real.log ‖α i‖ ≤ -Real.log ‖α j‖) {k : ℕ} (hk : k ≤ n) :
    ((-Real.log ‖f.leadingCoeff‖ + ∑ i ∈ range k, -Real.log ‖α i‖ : ℝ) : WithTop ℝ) ≤
      value (f.coeff (n-k)) ∧
    (k = 0 ∨ k = n ∨ -Real.log ‖α (k-1)‖ < -Real.log ‖α k‖ →
      value (f.coeff (n-k)) =
        ((-Real.log ‖f.leadingCoeff‖ + ∑ i ∈ range k, -Real.log ‖α i‖ : ℝ) : WithTop ℝ)) := by
  have size : ‖f.coeff (n-k)‖ = ‖f.leadingCoeff‖ * ‖((range n).val.map α).esymm k‖ := by
    rw [coeff_eq_esymm_roots_of_card hs.natDegree_eq_card_roots.symm (by omega), hn, hα,
      Nat.sub_sub_self hk]
    simp
  have split : Real.exp (-(-Real.log ‖f.leadingCoeff‖ + ∑ i ∈ range k, -Real.log ‖α i‖)) =
      ‖f.leadingCoeff‖ * Real.exp (-∑ i ∈ range k, -Real.log ‖α i‖) := by
    rw [neg_add, neg_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr lead)]
  obtain ⟨a, b⟩ := esymm_size hk nz mono
  constructor
  · apply le_value
    rw [size, split]
    gcongr
  · intro h
    apply eq_value
    rw [size, split, b h]

/-- The theorem of nt.padic-analysis.newton-polygon.proof: the polygon exists; it is linear between consecutive
integers; and for each `μ` the number of roots with the value `μ`, with multiplicity, is the length
`w - u` of the interval `[u,w]` on which the slope is `-μ`. The last clause says that a segment of
`[0, deg f]` has the slope `-μ` exactly when it lies in `[u,w]`. -/
theorem newton (f : K[X]) (hs : f.Splits) (h0 : f.coeff 0 ≠ 0) :
    (∃ φ, IsPolygon f φ) ∧ ∀ φ, IsPolygon f φ →
      (∀ i : ℕ, i < f.natDegree → ∃ μ, Slope φ μ i (i+1)) ∧
      ∀ μ : ℝ, ∃ u w : ℕ, u ≤ w ∧ w ≤ f.natDegree ∧
        w - u = (f.roots.filter fun α => value α = μ).card ∧
        ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ f.natDegree →
          (Slope φ (-μ) s t ↔ (u:ℝ) ≤ s ∧ t ≤ w) := by
  classical
  have f0 : f ≠ 0 := fun h => h0 (by simp [h])
  have lead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr f0
  obtain ⟨α, hα, mono⟩ := ordered f.roots
  rw [← hs.natDegree_eq_card_roots] at hα mono
  set n := f.natDegree with hn
  have nz (i : ℕ) (hi : i < n) : α i ≠ 0 := by
    intro z
    have : (0:K) ∈ f.roots := by
      rw [hα, Multiset.mem_map]
      exact ⟨i, mem_range.mpr hi, z⟩
    exact h0 (by rw [coeff_zero_eq_eval_zero]; exact (mem_roots'.mp this).2)
  -- the slopes from the left to the right
  let m (i : ℕ) : ℝ := -(-Real.log ‖α (n-1-i)‖)
  let c := -Real.log ‖f.leadingCoeff‖ + ∑ i ∈ range n, -Real.log ‖α i‖
  have hm : Monotone m := fun i j ij => by
    rcases Nat.eq_zero_or_pos n with z | z
    · simp [m, z]
    · exact neg_le_neg (mono _ _ (by omega) (by omega))
  have corners (k : ℕ) (hk : k ≤ n) :
      corner c m (n-k) = -Real.log ‖f.leadingCoeff‖ + ∑ i ∈ range k, -Real.log ‖α i‖ := by
    have refl (j : ℕ) (hj : j ≤ n) : ∑ i ∈ range n, -Real.log ‖α i‖ =
        ∑ i ∈ range (n-j), -Real.log ‖α i‖ - ∑ i ∈ range j, m i := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ih (by omega), show n - j = n - (j+1) + 1 by omega, sum_range_succ, sum_range_succ,
          show n - (j+1) = n - 1 - j by omega]
        ring
    have := refl (n-k) (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk] at this
    simp only [corner, c]
    linarith
  have poly : Largest n (fun i => value (f.coeff i)) (psi n c m) := by
    have key {k : ℕ} (hk : k ≤ n) := coeff_value hs hn.symm hα nz lead mono hk
    refine largest hm _ (fun j hj => ?_) ?_ ?_ fun j hj lt => ?_
    · have := (key (Nat.sub_le n j)).1
      rwa [← corners _ (Nat.sub_le n j), Nat.sub_sub_self hj] at this
    · have := (key le_rfl).2 (.inr (.inl rfl))
      rwa [← corners _ le_rfl, Nat.sub_self] at this
    · have := (key (Nat.zero_le n)).2 (.inl rfl)
      rwa [← corners _ (Nat.zero_le n), Nat.sub_zero] at this
    · have le : n - (j+1) ≤ n := Nat.sub_le _ _
      have := (key le).2 (.inr (.inr ?_))
      · rwa [← corners _ le, Nat.sub_sub_self hj.le] at this
      · have := neg_lt_neg_iff.mp lt
        rwa [show n - 1 - (j+1) = n - (j+1) - 1 by omega, show n - 1 - j = n - (j+1) by omega] at this
  refine ⟨⟨_, poly⟩, fun φ hφ => ?_⟩
  have eq := Largest.eqOn hφ poly
  have slopes {μ s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ n) :
      Slope φ μ s t ↔ Slope (psi n c m) μ s t := by
    refine forall₂_congr fun r hr => ?_
    rw [eq ⟨hs.trans hr.1, hr.2.trans ht⟩, eq ⟨hs, st.trans ht⟩]
  constructor
  · intro i hi
    refine ⟨m i, (slopes (Nat.cast_nonneg i) (by linarith) (by exact_mod_cast hi)).mpr ?_⟩
    intro r hr
    rw [psi_eq hi.le hr.1 hr.2, psi_nat hi.le]
  · intro μ
    obtain ⟨u, w, uw, wn, a, b⟩ := run hm n (-μ)
    refine ⟨u, w, uw, wn, ?_, fun s t hs st ht => ?_⟩
    · rw [← run_card wn a b, hα, Multiset.filter_map, Multiset.card_map]
      change _ = #{i ∈ range n | value (α i) = μ}
      refine card_nbij' (fun i => n-1-i) (fun i => n-1-i) (fun i hi => ?_) (fun i hi => ?_)
        (fun i hi => ?_) (fun i hi => ?_) <;>
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi ⊢
      · refine ⟨by omega, ?_⟩
        rw [value_of_ne (nz _ (by omega)), neg_injective hi.2]
      · refine ⟨by omega, ?_⟩
        have := hi.2
        rw [value_of_ne (nz _ hi.1), WithTop.coe_inj] at this
        simp only [m, show n - 1 - (n - 1 - i) = i by omega, this]
      · omega
      · omega
    · rw [slopes hs st.le ht]
      exact run_iff wn a b hs st ht

end Arche.Lessons.PadicAnalysis.NewtonPolygon
