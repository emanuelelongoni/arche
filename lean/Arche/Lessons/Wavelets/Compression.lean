import Arche.Lessons.Wavelets.Coefficients

/-! Few coefficients for functions with jumps: `ana.wavelets.compression`. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Arche.Lessons.Wavelets.Compression
open Scaling Haar Coefficients

/-- The `n` greatest of finitely many numbers: every number that is left out has `n` others
that are at least as large. -/
lemma greatest {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ℝ) (n : ℕ) :
    ∃ S : Finset κ, S.card ≤ n ∧ ∀ k ∉ S, S.card = n ∧ ∀ l ∈ S, a k ≤ a l := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨S, c, h⟩ := ih
    rcases Sᶜ.eq_empty_or_nonempty with e | ne
    · refine ⟨S, by omega, fun k hk => ?_⟩
      have : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      rw [e] at this; simp at this
    · obtain ⟨m, hm, mx⟩ := Finset.exists_max_image Sᶜ a ne
      have hm' := Finset.mem_compl.mp hm
      refine ⟨insert m S, by rw [Finset.card_insert_of_notMem hm']; omega, fun k hk => ?_⟩
      rw [Finset.mem_insert, not_or] at hk
      refine ⟨by rw [Finset.card_insert_of_notMem hm', (h m hm').1], fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact mx k (Finset.mem_compl.mpr hk.2)
      · exact (h k hk.2).2 l hl

/-- If the sum of the numbers is at most `s`, the squares of those left out have a sum of at most
`s²/(n+1)`. -/
lemma left_out {κ : Type*} [Fintype κ] [DecidableEq κ] {a : κ → ℝ} (ha : ∀ k, 0 ≤ a k) {s : ℝ}
    (hs : ∑ k, a k ≤ s) {n : ℕ} {S : Finset κ}
    (h : ∀ k ∉ S, S.card = n ∧ ∀ l ∈ S, a k ≤ a l) :
    ∑ k, (if k ∈ S then 0 else (a k)^2) ≤ s/(n+1) * s := by
  have s0 : 0 ≤ s := (Finset.sum_nonneg fun k _ => ha k).trans hs
  have b (k : κ) (hk : k ∉ S) : a k ≤ s/(n+1) := by
    obtain ⟨c, g⟩ := h k hk
    rw [le_div_iff₀ (by positivity)]
    calc a k * (n+1) = ∑ _l ∈ insert k S, a k := by
          rw [Finset.sum_const, Finset.card_insert_of_notMem hk, c, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ l ∈ insert k S, a l := Finset.sum_le_sum fun l hl => by
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact le_rfl
          · exact g l hl
      _ ≤ ∑ l, a l := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => ha l
      _ ≤ s := hs
  calc _ ≤ ∑ k, s/(n+1) * a k := Finset.sum_le_sum fun k _ => by
        split_ifs with q
        · exact mul_nonneg (by positivity) (ha k)
        · rw [sq]; exact mul_le_mul_of_nonneg_right (b k q) (ha k)
    _ ≤ s/(n+1) * s := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- `∑ 2^{-i/2} = 1/(1-2^{-1/2}) < 4`. -/
lemma geometric (m : ℕ) : ∑ i ∈ Finset.range m, q^i ≤ 4 := by
  have h := geom_sum_mul_neg q m
  have p : 0 ≤ q^m := pow_nonneg q_pos.le m
  have z : 0 ≤ ∑ i ∈ Finset.range m, q^i := Finset.sum_nonneg fun _ _ => pow_nonneg q_pos.le _
  nlinarith [q_lt]

/-- The number `n_j` of coefficients that are kept on the level `J+i`. -/
def keep (J i : ℕ) : ℕ := ⌊(2:ℝ)^J * q^i⌋₊

lemma keep_zero {J i : ℕ} (h : 2*J+1 ≤ i) : keep J i = 0 := by
  refine Nat.floor_eq_zero.mpr ?_
  have q1 : q ≤ 1 := by linarith [q_lt]
  calc (2:ℝ)^J * q^i ≤ 2^J * q^(2*J+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q_pos.le q1 h) (by positivity)
    _ = q := by
        rw [pow_succ, pow_mul, q_sq, ← mul_assoc, ← mul_pow]; norm_num
    _ < 1 := by linarith [q_lt]

/-- Step 3, part (c). -/
theorem few {f : ℝ → ℂ} (hf : MemLp f 2 unit) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : eVariationOn f (Set.Icc 0 1) = ENNReal.ofReal V) (J : ℕ) :
    ∃ Λ : Finset Index, Λ.card ≤ 5 * 2^J ∧ ‖cls unit f - part f Λ‖ ≤ V * (2:ℝ)^(-(J:ℤ)) := by
  classical
  have lev (j : ℕ) : ∑ k : Fin (2^j), ‖coef f j k‖ ≤ V/2 * q^j := by
    rw [← q_pow, Fin.sum_univ_eq_sum_range fun k => ‖coef f j k‖]
    exact level hf hV0 hV j
  -- the greatest coefficients of each level
  choose S cS hS using fun j : ℕ => greatest (fun k : Fin (2^j) => ‖coef f j k‖) (keep J (j-J))
  let T : Finset (Σ j : ℕ, Fin (2^j)) :=
    (Finset.range (J+(2*J+1))).sigma fun j => if j < J then Finset.univ else S j
  have mT (j : ℕ) (k : Fin (2^j)) : (⟨j, k⟩ : Σ j : ℕ, Fin (2^j)) ∈ T ↔ j < J ∨ k ∈ S j := by
    rw [Finset.mem_sigma, Finset.mem_range]
    by_cases h : j < J
    · simp [h]; omega
    · simp only [h, ite_false, false_or]
      refine ⟨fun t => t.2, fun t => ⟨?_, t⟩⟩
      by_contra u
      have := cS j
      rw [keep_zero (by omega)] at this
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp this)] at t
      simp at t
  refine ⟨Finset.insertNone T, ?_, ?_⟩
  · -- the number of functions
    rw [Finset.card_insertNone, Finset.card_sigma, Finset.sum_range_add]
    have a : ∑ j ∈ Finset.range J, (if j < J then (Finset.univ : Finset (Fin (2^j))) else S j).card =
        2^J - 1 := by
      have g : ∑ j ∈ Finset.range J, 2^j = 2^J - 1 := by simpa using Nat.geomSum_eq (le_refl 2) J
      rw [← g]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Finset.mem_range.mp hj)]; simp
    have b : ((∑ i ∈ Finset.range (2*J+1),
        (if J+i < J then (Finset.univ : Finset (Fin (2^(J+i)))) else S (J+i)).card : ℕ) : ℝ) ≤
        2^J * 4 := by
      push_cast
      calc _ ≤ ∑ i ∈ Finset.range (2*J+1), (2:ℝ)^J * q^i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [ite_eq_right (by omega)]
            have c := cS (J+i)
            rw [Nat.add_sub_cancel_left] at c
            refine le_trans (Nat.cast_le.mpr c) (Nat.floor_le ?_)
            exact mul_nonneg (by positivity) (pow_nonneg q_pos.le _)
        _ ≤ _ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geometric _) (by positivity)
    have b : (∑ i ∈ Finset.range (2*J+1),
        (if J+i < J then (Finset.univ : Finset (Fin (2^(J+i)))) else S (J+i)).card) ≤ 2^J * 4 := by
      exact_mod_cast b
    have := Nat.one_le_two_pow (n := J)
    rw [a]; omega
  · -- the squares that are left out on one level
    set K := V^2/4 * ((2:ℝ)^(-(J:ℤ)))^2 with hK
    let R : ℕ → ℝ := fun j => ∑ k : Fin (2^j),
      if (⟨j, k⟩ : Σ j : ℕ, Fin (2^j)) ∈ T then 0 else ‖coef f j k‖^2
    have R0 {j : ℕ} (h : j < J) : R j = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [ite_eq_left ((mT j k).mpr (.inl h))]
    have R1 (i : ℕ) : R (J+i) ≤ K * q^i := by
      have e : R (J+i) = ∑ k, if k ∈ S (J+i) then 0 else ‖coef f (J+i) k‖^2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have : (⟨J+i, k⟩ : Σ j : ℕ, Fin (2^j)) ∈ T ↔ k ∈ S (J+i) := by
          rw [mT]; simp
        simp only [this]
      have l := left_out (a := fun k : Fin (2^(J+i)) => ‖coef f (J+i) k‖) (fun k => norm_nonneg _) (lev (J+i)) (hS (J+i))
      rw [Nat.add_sub_cancel_left] at l
      rw [e]
      refine l.trans ?_
      have qi : 0 < q^i := pow_pos q_pos i
      have n1 : (2:ℝ)^J * q^i ≤ keep J i + 1 := (Nat.lt_floor_add_one _).le
      have sq : q^J * q^J = (2:ℝ)^(-(J:ℤ)) := by
        rw [← pow_add, ← two_mul, pow_mul, q_sq, zpow_neg, zpow_natCast, one_div, inv_pow]
      have h2 : (2:ℝ)^(-(J:ℤ)) * 2^J = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc V/2 * q^(J+i) * (V/2 * q^(J+i)) = K * q^i * (2^J * q^i) := by
            rw [hK, pow_add]
            linear_combination (V^2/4 * (q^i)^2) * sq - (V^2/4 * (q^i)^2 * (2:ℝ)^(-(J:ℤ))) * h2
        _ ≤ K * q^i * (keep J i + 1) := mul_le_mul_of_nonneg_left n1 (by positivity)
    have res := residual (f := f) (Finset.insertNone T)
    -- every finite sum of squares is bounded
    have bound : ‖cls unit f - part f (Finset.insertNone T)‖^2 ≤ 4*K := by
      rw [← res.tsum_eq]
      refine res.summable.tsum_le_of_sum_le fun s => ?_
      let m := s.sup fun i => i.elim 0 fun p => p.1
      have sub : s ⊆ Finset.insertNone
          ((Finset.range (J+(m+1))).sigma fun j => (Finset.univ : Finset (Fin (2^j)))) := by
        intro i hi
        rcases i with _ | ⟨j, k⟩
        · simp
        · have : j ≤ m := Finset.le_sup (f := fun i : Index => i.elim 0 fun p => p.1) hi
          simp; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => ?_).trans ?_
      · split_ifs
        · exact le_rfl
        · positivity
      rw [Finset.sum_insertNone, Finset.sum_sigma, ite_eq_left (Finset.none_mem_insertNone), zero_add]
      have e (j : ℕ) : ∑ k : Fin (2^j), (if (some ⟨j, k⟩ : Index) ∈ Finset.insertNone T then 0
          else ‖⟪cls unit (haar (some ⟨j, k⟩)), cls unit f⟫_ℂ‖^2) = R j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [coef_inner hf, Finset.some_mem_insertNone]
      simp only [e]
      rw [Finset.sum_range_add, Finset.sum_eq_zero fun j hj => R0 (Finset.mem_range.mp hj), zero_add]
      calc _ ≤ ∑ i ∈ Finset.range (m+1), K * q^i := Finset.sum_le_sum fun i _ => R1 i
        _ ≤ 4*K := by
          rw [← Finset.mul_sum, mul_comm 4]
          exact mul_le_mul_of_nonneg_left (geometric _) (by positivity)
    refine le_of_sq_le_sq (bound.trans_eq ?_) (by positivity)
    rw [hK]; ring

/-- `ana.wavelets.compression.proof`, parts (a), (b) and (c). -/
theorem certificate {f : ℝ → ℂ} (hf : MemLp f 2 unit) :
    (∀ C α : ℝ, 0 ≤ C → 0 < α → α ≤ 1 →
      (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ‖f x - f y‖ ≤ C * |x-y|^α) →
      ∀ j k : ℕ, k < 2^j →
        ‖coef f j k‖ ≤ C/2 * (2:ℝ)^(-(α*(j+1))) * (2:ℝ)^(-((j:ℝ)/2))) ∧
    ∀ V : ℝ, 0 ≤ V → eVariationOn f (Set.Icc 0 1) = ENNReal.ofReal V →
      (∀ j : ℕ, ∑ k ∈ Finset.range (2^j), ‖coef f j k‖ ≤ V/2 * (2:ℝ)^(-((j:ℝ)/2))) ∧
      ∀ J : ℕ, ∃ Λ : Finset Index, Λ.card ≤ 5 * 2^J ∧
        ‖cls unit f - part f Λ‖ ≤ V * (2:ℝ)^(-(J:ℤ)) :=
  ⟨fun _ _ _ _ _ h _ _ hk => smooth hf h hk, fun _ hV0 hV => ⟨level hf hV0 hV, few hf hV0 hV⟩⟩

end Arche.Lessons.Wavelets.Compression
