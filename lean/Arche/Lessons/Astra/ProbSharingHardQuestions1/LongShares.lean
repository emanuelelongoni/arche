import Arche.Lessons.Astra.ProbSharingHardQuestions1.Staircase

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.LongShares

open Finset Gain Staircase
open Arche.Lessons.FiniteChance Entropy
open scoped Classical
noncomputable section

/-- Some access rule requires this entropy ratio for some share in every method. -/
def Needs (n : ℕ) (rate : ℝ) : Prop :=
  ∃ Γ : Rule (Fin n),
    ∀ {Ω β : Type} [Fintype Ω] [Fintype β] {α : Fin n → Type} [∀ i, Fintype (α i)]
      (M : Method Γ α Ω β), ∃ i : Fin n, rate * H M.law M.secret ≤ H M.law (M.share i)

private lemma decreasing_list {P : Type} [DecidableEq P] (s : Finset (Finset P)) :
    ∃ L : List (Finset P), L.toFinset = s ∧ L.Nodup ∧ List.Pairwise (fun a b ↦ b.card ≤ a.card) L := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases ne : s.Nonempty
  · obtain ⟨A, hA, largest⟩ := exists_max_image s Finset.card ne
    obtain ⟨L, ls, nd, sorted⟩ := ih (s.erase A) (erase_ssubset hA)
    refine ⟨A :: L, ?_, ?_, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
    · rw [List.toFinset_cons, ls, insert_erase hA]
    · apply List.nodup_cons.mpr
      exact ⟨fun h ↦ notMem_erase A s (by simpa [ls] using List.mem_toFinset.mpr h), nd⟩
    · intro B hB
      have h : B ∈ s.erase A := by simpa [ls] using List.mem_toFinset.mpr hB
      exact largest B (mem_erase.mp h).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨[], by simp, by simp, by simp⟩

private lemma sum_bound {P Ω β : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [Fintype β]
    {α : P → Type} [∀ i, Fintype (α i)] {Γ : Rule P} (M : Method Γ α Ω β) (A : Finset P) :
    f M A ≤ ∑ i ∈ A, f M {i} := by
  obtain ⟨zero, _, sub, _⟩ := Gain.certificate M
  induction A using Finset.induction_on with
  | empty => simp [zero]
  | insert i A hi ih =>
    have disj : A ∩ {i} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hi)
    have le' := sub A {i}
    rw [disj, zero, add_zero, show A ∪ {i} = insert i A by simp] at le'
    rw [sum_insert hi]
    linarith

private lemma exponential (k n : ℕ) (hk : 1 ≤ k) (hn : k + 2^k - 1 ≤ n) :
    Needs n (((2 : ℝ)^k - 1) / k) := by
  let m := 2^k - 1
  have pm : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have mpos : 0 < m := by have := Nat.lt_two_pow_self (n := k); omega
  have km : k + m ≤ n := by omega
  let a : Fin k ↪ Fin n := ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
    fun _ _ h ↦ Fin.ext (congrArg (fun z : Fin n ↦ z.val) h)⟩
  let b (i : Fin m) : Fin n := ⟨k+i.val, by have := i.isLt; omega⟩
  have binj : Function.Injective b := by
    intro i j h
    apply Fin.ext
    have e : k + i.val = k + j.val := congrArg Fin.val h
    omega
  let A := univ.map a
  have Acard : A.card = k := by simp [A]
  have Ane : A.Nonempty := card_pos.mp (by omega)
  have boutside (i : Fin m) : b i ∉ A := by
    intro h
    obtain ⟨j, _, eq⟩ := mem_map.mp h
    have e : j.val = k + i.val := congrArg Fin.val eq
    have := j.isLt
    omega
  obtain ⟨L, ls, nd, sorted⟩ := decreasing_list A.powerset
  have len : L.length = m+1 := by
    rw [← List.toFinset_card_of_nodup nd, ls, card_powerset, Acard]
    omega
  let part (i : Fin (m+1)) := L.get (Fin.cast len.symm i)
  have partSub (i : Fin (m+1)) : part i ⊆ A := by
    have e : part i ∈ L.toFinset := List.mem_toFinset.mpr (List.get_mem L _)
    rw [ls] at e
    exact mem_powerset.mp e
  have partAnti (i j : Fin (m+1)) (h : i < j) : (part j).card ≤ (part i).card :=
    (List.pairwise_iff_get.mp sorted) _ _ h
  have partInj : Function.Injective part := fun _ _ eq ↦ Fin.cast_injective _ (nd.get_inj_iff.mp eq)
  have zeroPart : part 0 = A := by
    have mA : A ∈ L := List.mem_toFinset.mp (ls.symm ▸ mem_powerset.mpr (Subset.rfl : A ⊆ A))
    obtain ⟨j, eq⟩ := List.get_of_mem mA
    let i := Fin.cast len j
    have hi : part i = A := by simpa [part, i] using eq
    by_cases h : i = 0
    · exact h ▸ hi
    · have hA := partAnti 0 i (Fin.pos_iff_ne_zero.mpr h)
      rw [hi] at hA
      exact eq_of_subset_of_card_le (partSub 0) hA
  let U (i : Fin (m+1)) := part i ∪ newcomers b i.val
  have Uzero : U 0 = A := by simp [U, zeroPart, newcomers]
  have Upos (i : Fin (m+1)) : (U i).Nonempty := by
    by_cases h : i = 0
    · simpa [h, Uzero] using Ane
    · have ip : 0 < i.val := Fin.pos_iff_ne_zero.mpr h
      exact ⟨b ⟨0, mpos⟩, mem_union_right _ (mem_image.mpr
        ⟨⟨0, mpos⟩, mem_filter.mpr ⟨mem_univ _, ip⟩, rfl⟩)⟩
  let Γ : Rule (Fin n) :=
    ⟨fun B ↦ ∃ i, U i ⊆ B,
      fun ⟨i, h⟩ ↦ (Upos i).ne_empty (subset_empty.mp h),
      ⟨0, subset_univ _⟩,
      fun sub ⟨i, h⟩ ↦ ⟨i, h.trans sub⟩⟩
  have allowedA : Γ.allowed A := ⟨0, Uzero.subset⟩
  have before (i : Fin m) : ¬ Γ.allowed (part i.succ ∪ newcomers b i.val) := by
    rintro ⟨j, subset⟩
    by_cases ge : i.val + 1 ≤ j.val
    · have member : b i ∈ U j := mem_union_right _ (mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩)
      rcases mem_union.mp (subset member) with h | h
      · exact boutside i (partSub _ h)
      · obtain ⟨l, hl, eq⟩ := mem_image.mp h
        have e := binj eq
        have lt := (mem_filter.mp hl).2
        rw [e] at lt
        exact (lt_irrefl _ lt)
    · have lt : j < i.succ := by exact Nat.lt_of_not_ge ge
      have inc : part j ⊆ part i.succ := by
        intro x hx
        have inA := partSub j hx
        rcases mem_union.mp (subset (mem_union_left _ hx)) with h | h
        · exact h
        · obtain ⟨l, _, rfl⟩ := mem_image.mp h
          exact (boutside l inA).elim
      exact lt.ne (partInj (eq_of_subset_of_card_le inc (partAnti _ _ lt)))
  refine ⟨Γ, fun M ↦ ?_⟩
  have low := (Staircase.certificate M A b (fun i ↦ part i.succ) allowedA binj boutside
    (fun i ↦ partSub i.succ) (fun i ↦ ⟨i.succ, Subset.rfl⟩) before).1
  have sum := sum_bound M A
  have factor : (m : ℝ) = 2^k - 1 := by unfold m; rw [Nat.cast_sub pm]; push_cast; rfl
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  let rate : ℝ := ((2 : ℝ)^k - 1) / k
  have rate' : rate * k = m := by
    unfold rate
    rw [div_mul_cancel₀ _ kpos.ne', factor]
  obtain ⟨i, _, high⟩ : ∃ i ∈ A, rate ≤ f M {i} := by
    by_contra! contra
    have hsum := sum_lt_sum_of_nonempty Ane contra
    simp only [sum_const, nsmul_eq_mul, Acard] at hsum
    rw [mul_comm (k : ℝ), rate'] at hsum
    linarith
  refine ⟨i, ?_⟩
  have sameH : H M.law (view M.share {i}) = H M.law (M.share i) := by
    apply same
    intro u v
    simpa using view_eq M.share {i} u v
  unfold f at high
  rw [sameH] at high
  exact (le_div_iff₀ (secret_pos M)).mp high

private lemma ratio_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / (4 * Real.logb 2 x) ≤ y / (4 * Real.logb 2 y) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := xp.trans_le hxy
  have lx : 1 ≤ Real.log x := (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) hx)
  have ly : 1 ≤ Real.log y := lx.trans (Real.log_le_log xp hxy)
  have tangent := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne'] at tangent
  have bound := mul_le_mul_of_nonneg_left tangent xp.le
  have bound' : x * (Real.log y - Real.log x) ≤ y - x := by
    convert bound using 1
    field_simp
  have compare : x * Real.log y ≤ y * Real.log x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr lx)]
  rw [Real.logb, Real.logb, div_le_div_iff₀ (by positivity) (by positivity)]
  have scale := mul_le_mul_of_nonneg_right compare (show 0 ≤ 4 / Real.log 2 by positivity)
  convert scale using 1 <;> ring

private lemma logarithmic (n : ℕ) (hn : 2 ≤ n) : Needs n ((n : ℝ) / (4 * Real.logb 2 n)) := by
  let ok (k : ℕ) := k + 2^k - 1 ≤ n
  let k := Nat.findGreatest ok n
  have test : ok 1 := by unfold ok; norm_num; exact hn
  have hk : 1 ≤ k := Nat.le_findGreatest (by omega) test
  have hk' : ok k := Nat.findGreatest_spec (by omega) test
  have maximal : ¬ ok (k + 1) := by
    intro h
    have hp := Nat.lt_two_pow_self (n := k+1)
    have le' : k+1 ≤ n := by unfold ok at h; omega
    have := Nat.le_findGreatest le' h
    omega
  let N := 2^(k+1) + k - 1
  have NP : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
  have nN : n ≤ N := by unfold ok at maximal; unfold N; omega
  have high : (n : ℝ) / (4 * Real.logb 2 n) ≤ ((2 : ℝ)^k - 1) / k := by
    by_cases small : k = 1
    · have n4 : n ≤ 4 := by simpa [N, small] using nN
      have l1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      rw [small, Nat.cast_one, pow_one, div_one]
      have n4' : (n : ℝ) ≤ 4 := by exact_mod_cast n4
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · have k2 : 2 ≤ k := by omega
      have n3 : 3 ≤ n := by
        unfold ok at hk'
        have := Nat.lt_two_pow_self (n := k)
        omega
      have rN : (N : ℝ) = 2^(k+1) + k - 1 := by
        unfold N
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      have kp : (0 : ℝ) < k := by exact_mod_cast hk
      have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hN : (2 : ℝ)^(k+1) ≤ N := by rw [rN]; linarith
      have logN : (k : ℝ) + 1 ≤ Real.logb 2 N := by
        have powpos : 0 < (2 : ℝ)^(k+1) := by positivity
        have le' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) powpos hN
        simpa [Real.logb_pow] using le'
      calc
        (n : ℝ) / (4 * Real.logb 2 n) ≤ (N : ℝ) / (4 * Real.logb 2 N) :=
          ratio_mono (by exact_mod_cast n3) (by exact_mod_cast nN)
        _ ≤ (N : ℝ) / (4 * ((k : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
        _ ≤ ((2 : ℝ)^k - 1) / k := by
          rw [div_le_div_iff₀ (by positivity) kp, rN, pow_succ]
          have hp : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
            exact_mod_cast (Nat.lt_two_pow_self (n := k))
          nlinarith [mul_nonneg (show 0 ≤ 2 * (k : ℝ) + 4 by positivity)
            (sub_nonneg.mpr hp), sq_nonneg (k : ℝ)]
  obtain ⟨Γ, hΓ⟩ := exponential k n hk hk'
  refine ⟨Γ, fun M ↦ ?_⟩
  obtain ⟨i, hi⟩ := hΓ M
  exact ⟨i, (mul_le_mul_of_nonneg_right high (secret_pos M).le).trans hi⟩

/-- prob.sharing.long-shares.proof. Both lower bounds, with the rule chosen before the method. -/
theorem certificate :
    (∀ k n : ℕ, 1 ≤ k → k + 2^k - 1 ≤ n → Needs n (((2 : ℝ)^k - 1) / k)) ∧
    (∀ n : ℕ, 2 ≤ n → Needs n ((n : ℝ) / (4 * Real.logb 2 n))) :=
  ⟨exponential, logarithmic⟩

end
end Arche.Lessons.Astra.ProbSharingHardQuestions1.LongShares
