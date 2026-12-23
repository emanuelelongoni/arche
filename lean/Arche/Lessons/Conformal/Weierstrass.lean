import Mathlib
import Arche.Lessons.Conformal.Products
import Arche.Lessons.Conformal.WeierstrassFactors

open Filter Set Metric Topology
noncomputable section
namespace Arche.Lessons.Conformal.Weierstrass
open WeierstrassFactors

variable {I : Set ℕ} {a : ℕ → ℂ}

open Classical in
/-- `E_n(z/a_n) - 1` if `n` is an index of the sequence and `a_n ≠ 0`, and `0` otherwise. -/
def term (I : Set ℕ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  if n ∈ I ∧ a n ≠ 0 then E n (z / a n) - 1 else 0

lemma termDiff (n : ℕ) : Differentiable ℂ (term I a n) := by
  unfold term
  split_ifs
  · exact ((diff n).comp (differentiable_id.div_const _)).sub_const 1
  · exact differentiable_const 0

/-- For `|z| ≤ R` and `|a_n| ≥ 2R` the factor differs from `1` by at most `2⁻ⁿ⁻¹`. -/
lemma small {R : ℝ} {n : ℕ} (far : n ∈ I → 2*R ≤ ‖a n‖) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖term I a n z‖ ≤ (1/2 : ℝ) ^ (n+1) := by
  unfold term
  split_ifs with h
  · have half : ‖z / a n‖ ≤ 1/2 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h.2)]
      linarith [far h.1]
    rw [norm_sub_rev]
    exact (bound n (half.trans (by norm_num))).trans (pow_le_pow_left₀ (norm_nonneg _) half _)
  · rw [norm_zero]; positivity

lemma major (escape : ∀ R : ℝ, ∀ᶠ n in atTop, n ∈ I → R ≤ ‖a n‖) :
    Products.Major (term I a) univ := by
  intro c r _ _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (escape (2*(‖c‖+r)))
  have early (n : ℕ) : ∃ B : ℝ, ∀ z ∈ closedBall c r, ‖term I a n z‖ ≤ B :=
    (isCompact_closedBall c r).exists_bound_of_continuousOn (termDiff n).continuous.continuousOn
  choose B hB using early
  refine ⟨fun n => if n < N then B n else (1/2 : ℝ) ^ (n+1), ?_, ?_⟩
  · refine (summable_nat_add_iff N).1 ?_
    have g : Summable fun n : ℕ => (1/2 : ℝ) ^ (n+(N+1)) := (summable_nat_add_iff (N+1)).2
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine g.congr fun n => ?_
    simp [add_assoc]
  · intro n z hz
    dsimp only
    split_ifs with h
    · exact hB n z hz
    · refine small (hN n (not_lt.mp h)) ?_
      have := norm_le_norm_add_norm_sub' z c
      rw [← dist_eq_norm] at this
      linarith [mem_closedBall.mp hz]

open Classical in
lemma termOrder (n : ℕ) (z : ℂ) :
    analyticOrderAt (fun w => 1 + term I a n w) z =
      if n ∈ I ∧ a n ≠ 0 ∧ a n = z then 1 else 0 := by
  unfold term
  by_cases h : n ∈ I ∧ a n ≠ 0
  · simp only [h, true_and, ite_true, add_sub_cancel, ne_eq, not_false_eq_true, and_self]
    exact order n h.2 z
  · have h' : ¬ (n ∈ I ∧ a n ≠ 0 ∧ a n = z) := fun k => h ⟨k.1, k.2.1⟩
    simp only [ite_eq_right h, ite_eq_right h', add_zero]
    exact analyticOrderAt_eq_zero.mpr (.inr one_ne_zero)

lemma fibre (escape : ∀ R : ℝ, ∀ᶠ n in atTop, n ∈ I → R ≤ ‖a n‖) (z : ℂ) :
    {n | n ∈ I ∧ a n = z}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (escape (‖z‖+1))
  refine (finite_lt_nat N).subset ?_
  rintro n ⟨hn, rfl⟩
  by_contra h
  linarith [hN n (not_lt.mp h) hn]

/-- Step 2 for a sequence with index set `I ⊆ ℕ`. -/
lemma prescribed (escape : ∀ R : ℝ, ∀ᶠ n in atTop, n ∈ I → R ≤ ‖a n‖) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, analyticOrderAt F z = {n | n ∈ I ∧ a n = z}.encard := by
  classical
  obtain ⟨G, dG, -, zeros, orders⟩ := Products.products isOpen_univ
    (fun n => (termDiff (I := I) (a := a) n).differentiableOn) (major escape)
  have one (n : ℕ) : 1 + term I a n 0 ≠ 0 := by
    unfold term
    split_ifs
    · simp [E, expo]
    · simp
  have aG (z : ℂ) : AnalyticAt ℂ G z := dG.analyticAt univ_mem
  -- the order of the product at each point of the plane
  have oG (z : ℂ) : analyticOrderAt G z = {n | n ∈ I ∧ a n ≠ 0 ∧ a n = z}.encard := by
    have fin : {n | n ∈ I ∧ a n ≠ 0 ∧ a n = z}.Finite :=
      (fibre escape z).subset fun n h => ⟨h.1, h.2.2⟩
    by_cases h : G z = 0
    · have S := orders isConnected_univ (fun n => ⟨0, mem_univ _, one n⟩) z (mem_univ z) h
      simp only [termOrder] at S
      refine S.unique ?_
      have T : HasSum (fun n => if n ∈ I ∧ a n ≠ 0 ∧ a n = z then (1 : ℕ∞) else 0)
          (∑ n ∈ fin.toFinset, if n ∈ I ∧ a n ≠ 0 ∧ a n = z then (1 : ℕ∞) else 0) :=
        hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right fun k => hn (fin.mem_toFinset.mpr k))
      convert T using 1
      have ones : ∀ n ∈ fin.toFinset,
          (if n ∈ I ∧ a n ≠ 0 ∧ a n = z then (1 : ℕ∞) else 0) = 1 :=
        fun n hn => ite_eq_left (fin.mem_toFinset.mp hn)
      rw [Finset.sum_congr rfl ones, fin.encard_eq_coe_toFinset_card]
      simp
    · rw [analyticOrderAt_eq_zero.mpr (.inr h), eq_comm, encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro n (hn : n ∈ I ∧ a n ≠ 0 ∧ a n = z)
      refine h ((zeros z (mem_univ z)).mpr ⟨n, ?_⟩)
      by_contra ne
      have := termOrder (I := I) (a := a) n z
      rw [ite_eq_left hn] at this
      have none : analyticOrderAt (fun w => 1 + term I a n w) z = 0 :=
        analyticOrderAt_eq_zero.mpr (.inr ne)
      exact zero_ne_one (none.symm.trans this)
  -- `m` is the number of the `a_n` that are `0`
  have fin0 := fibre escape 0
  let m := fin0.toFinset.card
  refine ⟨fun z => z ^ m * G z, (differentiable_pow m).mul
    (differentiableOn_univ.mp dG), fun z => ?_⟩
  have aP : AnalyticAt ℂ (fun w : ℂ => w ^ m) z := (differentiable_pow m).analyticAt z
  have split := analyticOrderAt_mul aP (aG z)
  change analyticOrderAt (fun w => w ^ m * G w) z = _ at split
  rw [split, oG]
  by_cases h : z = 0
  · subst h
    have e : {n | n ∈ I ∧ a n ≠ 0 ∧ a n = 0} = ∅ := by
      ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; tauto
    have p : analyticOrderAt (fun w : ℂ => w ^ m) 0 = m :=
      (AnalyticAt.analyticOrderAt_eq_natCast aP).mpr
        ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => by simp⟩
    rw [e, encard_empty, add_zero, p, fin0.encard_eq_coe_toFinset_card]
  · have p : analyticOrderAt (fun w : ℂ => w ^ m) z = 0 :=
      analyticOrderAt_eq_zero.mpr (.inr (pow_ne_zero m h))
    rw [p, zero_add]
    congr 1
    ext n
    simp only [mem_ofPred_eq]
    exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, k.2 ▸ h, k.2⟩⟩

lemma zeroIff {F : ℂ → ℂ} (d : Differentiable ℂ F) {A : Set ℕ} {z : ℂ}
    (h : analyticOrderAt F z = A.encard) : F z = 0 ↔ A.Nonempty := by
  rw [← encard_ne_zero, ← h, (d.analyticAt z).analyticOrderAt_ne_zero]

/-- ana.conformal.weierstrass.proof. The first part is about a finite sequence `a_0, …, a_{N-1}`,
the second about an infinite sequence with `|a_n| → ∞`. Numbers may be repeated and may be `0`.
The zeros of the entire function `F` are exactly the `a_n`, and its order at each point `z` of the
plane is the number of the indices `n` with `a_n = z`, which is finite. -/
theorem weierstrass :
    (∀ (N : ℕ) (a : Fin N → ℂ), ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ z, F z = 0 ↔ ∃ n, a n = z) ∧
      ∀ z, analyticOrderAt F z = {n | a n = z}.encard) ∧
    (∀ a : ℕ → ℂ, Tendsto (fun n => ‖a n‖) atTop atTop → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ z, F z = 0 ↔ ∃ n, a n = z) ∧
      ∀ z, {n | a n = z}.Finite ∧ analyticOrderAt F z = {n | a n = z}.encard) := by
  constructor
  · intro N a
    let b : ℕ → ℂ := fun n => if h : n < N then a ⟨n, h⟩ else 0
    have eb (n : Fin N) : b n = a n := by simp [b]
    have esc : ∀ R : ℝ, ∀ᶠ n in atTop, n ∈ {n | n < N} → R ≤ ‖b n‖ := fun R => by
      filter_upwards [eventually_ge_atTop N] with n hn h
      exact absurd h (not_lt.mpr hn)
    obtain ⟨F, dF, oF⟩ := prescribed esc
    have e (z : ℂ) : {n | n ∈ {n | n < N} ∧ b n = z} = Fin.val '' {n | a n = z} := by
      ext n
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨⟨n, h⟩, (eb ⟨n, h⟩).symm, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.2, (eb k).trans hk⟩
    refine ⟨F, dF, fun z => ?_, fun z => ?_⟩
    · rw [zeroIff dF (oF z), e, image_nonempty]
      rfl
    · rw [oF, e, Fin.val_injective.encard_image]
  · intro a lim
    have esc : ∀ R : ℝ, ∀ᶠ n in atTop, n ∈ (univ : Set ℕ) → R ≤ ‖a n‖ := fun R =>
      (lim.eventually_ge_atTop R).mono fun _ h _ => h
    obtain ⟨F, dF, oF⟩ := prescribed esc
    have e (z : ℂ) : {n | n ∈ (univ : Set ℕ) ∧ a n = z} = {n | a n = z} := by simp
    refine ⟨F, dF, fun z => ?_, fun z => ⟨e z ▸ fibre esc z, e z ▸ oF z⟩⟩
    rw [zeroIff dF (oF z), e]
    rfl

end Arche.Lessons.Conformal.Weierstrass
