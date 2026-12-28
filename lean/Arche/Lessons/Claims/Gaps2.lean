import Mathlib

/-!
Certificates for claims of the inquiry "Higher or lower" (`library/inquiries/line-gaps`).
-/

namespace Arche.Lessons.Claims.Gaps2

open Set MeasureTheory Filter
open Nat.Partrec (Code)

/-! ### Endless wishes with the factor 5 -/

noncomputable def digitsNum (f : ℕ → Bool) : ℝ := 1 / 4 + 2 / 5 * Cardinal.cantorFunction (1 / 5) f

lemma digitsNum_mem (f : ℕ → Bool) : digitsNum f ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hs : Summable (Cardinal.cantorFunctionAux (1 / 5) f) :=
    Cardinal.summable_cantor_function f (by norm_num) (by norm_num)
  have h0 : 0 ≤ Cardinal.cantorFunction (1 / 5) f :=
    tsum_nonneg fun n => Cardinal.cantorFunctionAux_nonneg (by norm_num)
  have h1 : Cardinal.cantorFunction (1 / 5) f ≤ ∑' n : ℕ, (1 / 5 : ℝ) ^ n := by
    refine hs.tsum_le_tsum (fun n => ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    unfold Cardinal.cantorFunctionAux
    cases f n <;> simp
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
  unfold digitsNum
  constructor
  · linarith
  · norm_num at h1 ⊢; linarith

lemma digitsNum_step (f : ℕ → Bool) :
    ∃ m : ℤ, 5 * digitsNum f = m + digitsNum (fun n => f (n + 1)) := by
  have h := Cardinal.cantorFunction_succ (c := 1 / 5) f (by norm_num) (by norm_num)
  refine ⟨cond (f 0) 3 1, ?_⟩
  unfold digitsNum
  rw [h]
  cases f 0 <;> simp <;> ring

lemma digitsNum_iter (f : ℕ → Bool) (n : ℕ) :
    ∃ (m : ℤ) (g : ℕ → Bool), 5 ^ n * digitsNum f = m + digitsNum g := by
  induction n with
  | zero => exact ⟨0, f, by simp⟩
  | succ n ih =>
    obtain ⟨m, g, h⟩ := ih
    obtain ⟨m', h'⟩ := digitsNum_step g
    refine ⟨5 * m + m', fun n => g (n + 1), ?_⟩
    rw [pow_succ', mul_assoc, h, mul_add, h']
    push_cast; ring

lemma far_of_mem {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) (m k : ℤ) :
    1 / 4 ≤ |(m : ℝ) + y - k| := by
  obtain ⟨h1, h2⟩ := hy
  rw [le_abs]
  rcases le_or_gt k m with h | h
  · left
    have : (k : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · right
    have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith

noncomputable def g (y : ℝ) : ℝ := if Int.fract y ∈ Icc (1 / 4 : ℝ) (3 / 4) then 1 else 0

noncomputable def phi : ℕ → ℝ → ℝ
  | 0, _ => 1
  | N + 1, y => g y * phi N (5 * y)

lemma g_meas : Measurable g :=
  Measurable.ite (measurable_fract measurableSet_Icc) measurable_const measurable_const

lemma phi_meas (N : ℕ) : Measurable (phi N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih => exact g_meas.mul (ih.comp (measurable_const_mul 5))

lemma phi_bound (N : ℕ) (y : ℝ) : ‖phi N y‖ ≤ 1 := by
  induction N generalizing y with
  | zero => simp [phi]
  | succ N ih =>
    simp only [phi, norm_mul]
    have h : ‖g y‖ ≤ 1 := by unfold g; split <;> simp
    exact (mul_le_mul h (ih _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma phi_int (N : ℕ) (a b : ℝ) : IntervalIntegrable (phi N) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (phi_meas N).aestronglyMeasurable (ae_of_all _ fun y => phi_bound N y)

lemma g_add (y : ℝ) (k : ℤ) : g (y + k) = g y := by
  unfold g; rw [Int.fract_add_intCast]

lemma phi_add (N : ℕ) (y : ℝ) (k : ℤ) : phi N (y + k) = phi N y := by
  induction N generalizing y k with
  | zero => rfl
  | succ N ih =>
    have h : 5 * (y + k) = 5 * y + ((5 * k : ℤ) : ℝ) := by push_cast; ring
    simp only [phi, g_add, h, ih]

lemma phi_per (N : ℕ) : Function.Periodic (phi N) 1 := fun y => by
  simpa using phi_add N y 1

lemma phi_period (N : ℕ) (t : ℝ) : ∫ y in t..t + 1, phi N y = ∫ y in (0:ℝ)..1, phi N y := by
  simpa using (phi_per N).intervalIntegral_add_eq t 0

lemma phi_out (N : ℕ) (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1) (h : y ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    phi (N + 1) y = 0 := by
  have : Int.fract y = y := Int.fract_eq_self.2 ⟨h0, h1⟩
  show g y * _ = 0
  unfold g
  rw [this, ite_eq_right h, zero_mul]

lemma phi_middle (N : ℕ) :
    ∫ y in (0:ℝ)..1, phi (N + 1) y = ∫ y in (1/4:ℝ)..(3/4), phi (N + 1) y := by
  have z1 : ∫ y in (0:ℝ)..(1/4), phi (N + 1) y = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [(Set.countable_singleton (1/4 : ℝ)).ae_notMem volume] with y hy h
    rw [uIoc_of_le (by norm_num)] at h
    have : y < 1/4 := lt_of_le_of_ne h.2 (by simpa using hy)
    exact phi_out N y h.1.le (by linarith) (fun hh => by linarith [hh.1])
  have z2 : ∫ y in (3/4:ℝ)..1, phi (N + 1) y = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with y hy h
    rw [uIoc_of_le (by norm_num)] at h
    have : y < 1 := lt_of_le_of_ne h.2 (by simpa using hy)
    exact phi_out N y (by linarith [h.1]) this (fun hh => by linarith [hh.2, h.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (phi_int _ 0 (1/4)) (phi_int _ (1/4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (phi_int _ (1/4) (3/4)) (phi_int _ (3/4) 1),
    z1, z2]
  simp

lemma phi_scale (N : ℕ) : ∫ y in (0:ℝ)..1, phi N (5 * y) = ∫ y in (0:ℝ)..1, phi N y := by
  rw [intervalIntegral.integral_comp_mul_left (phi N) (by norm_num : (5:ℝ) ≠ 0)]
  have h := (phi_per N).intervalIntegral_add_zsmul_eq 5 0 (fun _ _ => phi_int N _ _)
  norm_num at h ⊢
  rw [h]; ring

lemma phi_value (N : ℕ) : ∫ y in (0:ℝ)..1, phi (N + 1) y = 1 / 2 * (3 / 5) ^ N := by
  induction N with
  | zero =>
    rw [phi_middle]
    have : ∫ y in (1/4:ℝ)..(3/4), phi 1 y = ∫ _ in (1/4:ℝ)..(3/4), (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      have : Int.fract y = y := Int.fract_eq_self.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      show g y * 1 = 1
      unfold g
      rw [‹Int.fract y = y›, ite_eq_left hy, mul_one]
    rw [this]; norm_num
  | succ N ih =>
    rw [phi_middle]
    have h1 : ∫ y in (1/4:ℝ)..(3/4), phi (N + 2) y
        = ∫ y in (1/4:ℝ)..(3/4), phi (N + 1) (5 * y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      have : Int.fract y = y := Int.fract_eq_self.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hg : g y = 1 := by
        unfold g
        rw [this, ite_eq_left hy]
      show g y * phi (N + 1) (5 * y) = _
      rw [hg, one_mul]
    rw [h1, intervalIntegral.integral_comp_mul_left (phi (N+1)) (by norm_num : (5:ℝ) ≠ 0)]
    have e1 : ∫ y in (5/4:ℝ)..(9/4), phi (N+1) y = ∫ y in (0:ℝ)..1, phi (N+1) y := by
      have := phi_period (N+1) (5/4); norm_num at this ⊢; exact this
    have e2 : ∫ y in (9/4:ℝ)..(13/4), phi (N+1) y = ∫ y in (0:ℝ)..1, phi (N+1) y := by
      have := phi_period (N+1) (9/4); norm_num at this ⊢; exact this
    have e3 : ∫ y in (13/4:ℝ)..(15/4), phi (N+1) y = ∫ y in (1/4:ℝ)..(3/4), phi (N+1) y := by
      have h := intervalIntegral.integral_comp_add_right (a := (1/4:ℝ)) (b := 3/4) (phi (N+1)) 3
      have hp : (fun x => phi (N+1) (x + 3)) = phi (N+1) := by
        funext x; simpa using phi_add (N+1) x 3
      rw [hp] at h
      norm_num at h ⊢; exact h.symm
    have s : ∫ y in (5 * (1/4):ℝ)..(5 * (3/4)), phi (N+1) y
        = 3 * ∫ y in (0:ℝ)..1, phi (N+1) y := by
      have a1 : (5 * (1/4):ℝ) = 5/4 := by norm_num
      have a2 : (5 * (3/4):ℝ) = 15/4 := by norm_num
      rw [a1, a2,
        ← intervalIntegral.integral_add_adjacent_intervals (phi_int _ (5/4) (9/4))
          (phi_int _ (9/4) (15/4)),
        ← intervalIntegral.integral_add_adjacent_intervals (phi_int _ (9/4) (13/4))
          (phi_int _ (13/4) (15/4)), e1, e2, e3, ← phi_middle]
      ring
    rw [s, ih, smul_eq_mul, pow_succ]; ring

lemma far_iff (y : ℝ) : (∀ k : ℤ, 1 / 4 ≤ |y - k|) ↔ Int.fract y ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  constructor
  · intro h
    have h0 := h ⌊y⌋
    have h1 := h (⌊y⌋ + 1)
    have a := Int.fract_nonneg y
    have b := Int.fract_lt_one y
    have e : y - (⌊y⌋ : ℝ) = Int.fract y := Int.self_sub_floor y
    rw [e, abs_of_nonneg a] at h0
    push_cast at h1
    rw [← sub_sub, e, abs_of_nonpos (by linarith)] at h1
    exact ⟨h0, by linarith⟩
  · intro h k
    have := far_of_mem h ⌊y⌋ k
    rwa [Int.floor_add_fract] at this

lemma phi_indicator (N : ℕ) (y : ℝ) :
    phi N y = {z : ℝ | ∀ n < N, ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * z - k|}.indicator 1 y := by
  induction N generalizing y with
  | zero => simp [phi]
  | succ N ih =>
    have key : (∀ n < N + 1, ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * y - k|) ↔
        Int.fract y ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          ∀ n < N, ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * (5 * y) - k| := by
      rw [← far_iff]
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun n hn k => ?_⟩
        have := h (n + 1) (by omega) k
        rwa [pow_succ, mul_assoc] at this
      · rintro ⟨h0, h1⟩ n hn k
        cases n with
        | zero => simpa using h0 k
        | succ n =>
          rw [pow_succ, mul_assoc]
          exact h1 n (by omega) k
    show g y * phi N (5 * y) = _
    rw [ih]
    unfold g
    by_cases a : Int.fract y ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · rw [ite_eq_left a, one_mul]
      by_cases b : (5 * y) ∈ {z : ℝ | ∀ n < N, ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * z - k|}
      · rw [indicator_of_mem b]
        exact (indicator_of_mem (show y ∈ {z : ℝ | ∀ n < N + 1, ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * z - k|}
          from key.2 ⟨a, b⟩) (1 : ℝ → ℝ)).symm
      · rw [indicator_of_notMem b]
        exact (indicator_of_notMem (fun h => b (key.1 h).2) _).symm
    · rw [ite_eq_right a, zero_mul]
      exact (indicator_of_notMem (fun h => a (key.1 h).1) _).symm

/-- wishes-many-and-rare -/
theorem wishes_many_and_rare :
    ¬ {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * x - k|}.Countable ∧
    ∀ N : ℕ, 1 ≤ N →
      volume {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * x - k|}
        = ENNReal.ofReal (1 / 2 * (3 / 5) ^ (N - 1)) := by
  constructor
  · intro hc
    have hmaps : ∀ f, digitsNum f ∈
        {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * x - k|} := by
      intro f
      have h := digitsNum_mem f
      refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, fun n _ k => ?_⟩
      obtain ⟨m, f', e⟩ := digitsNum_iter f n
      rw [e]; exact far_of_mem (digitsNum_mem f') m k
    have inj : Function.Injective digitsNum := by
      intro f f' h
      unfold digitsNum at h
      exact Cardinal.cantorFunction_injective (c := 1/5) (by norm_num) (by norm_num) (by linarith)
    have := hc.to_subtype
    have : Countable (ℕ → Bool) :=
      Function.Injective.countable (f := fun f => (⟨digitsNum f, hmaps f⟩ : _))
        (fun a b h => inj (congrArg Subtype.val h))
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := he (fun n => !(e n n))
    have := congrFun hn n
    cases h : e n n <;> simp [h] at this
  · intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← phi_value M, ← phi_scale (M+1)]
    set S := {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ M + 1 → ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * x - k|} with hS
    set T := {z : ℝ | ∀ n < M + 1, ∀ k : ℤ, 1 / 4 ≤ |5 ^ n * z - k|} with hT
    have hTm : MeasurableSet T := by
      have : T = phi (M+1) ⁻¹' {1} := by
        ext y
        rw [mem_preimage, mem_singleton_iff, phi_indicator, ← hT]
        by_cases h : y ∈ T <;> simp [h]
      rw [this]; exact phi_meas _ (measurableSet_singleton _)
    have hpre : MeasurableSet ((fun x : ℝ => 5 * x) ⁻¹' T) := measurable_const_mul 5 hTm
    have hST : S = (fun x : ℝ => 5 * x) ⁻¹' T ∩ Icc (0:ℝ) 1 := by
      ext x
      rw [hS, hT]
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨fun n hn k => ?_, hx⟩
        have := h (n+1) (by omega) (by omega) k
        rwa [pow_succ, mul_assoc] at this
      · rintro ⟨h, hx⟩
        refine ⟨hx, fun n h1 h2 k => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        rw [pow_succ, mul_assoc]
        exact h j (by omega) k
    have hfun : (fun y => phi (M+1) (5 * y)) = ((fun x : ℝ => 5 * x) ⁻¹' T).indicator 1 := by
      funext y
      rw [phi_indicator, ← hT]
      rfl
    have hfin : volume ((fun x : ℝ => 5 * x) ⁻¹' T ∩ Ioc (0:ℝ) 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), hfun,
      integral_indicator_one hpre, measureReal_def, Measure.restrict_apply hpre,
      ENNReal.ofReal_toReal hfin, hST]
    rw [← Measure.restrict_apply hpre, ← Measure.restrict_apply hpre,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-! ### All at once -/

/-- all-at-once -/
theorem all_at_once {a b : ℝ} (_hab : a ≤ b) (A : ℕ → Set ℝ) (hc : ∀ n, IsClosed (A n))
    (hs : ∀ n, A n ⊆ Icc a b) (hf : ∀ n, ∃ x, ∀ i ≤ n, x ∈ A i) :
    ∃ x, ∀ n, x ∈ A n := by
  set B : ℕ → Set ℝ := fun n => ⋂ i ∈ Iic n, A i with hB
  have hBc : ∀ n, IsClosed (B n) := fun n => isClosed_biInter fun i _ => hc i
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
    (fun n => by
      intro x hx
      simp only [hB, mem_iInter, mem_Iic] at hx ⊢
      exact fun i hi => hx i (by omega))
    (fun n => by
      obtain ⟨x, hx⟩ := hf n
      exact ⟨x, by simpa [hB] using hx⟩)
    (isCompact_Icc.of_isClosed_subset (hBc 0) (fun x hx => by
      simp only [hB, mem_iInter, mem_Iic] at hx
      exact hs 0 (hx 0 le_rfl)))
    hBc
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun n => ?_⟩
  have := mem_iInter.1 hx n
  simp only [hB, mem_iInter, mem_Iic] at this
  exact this n le_rfl

/-! ### The line described by order -/

/-- line-by-order -/
theorem line_by_order {α : Type*} [LinearOrder α] [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    (promise : ∀ L U : Set α, L.Nonempty → U.Nonempty → (∀ l ∈ L, ∀ u ∈ U, l ≤ u) →
      ∃ c, (∀ l ∈ L, l ≤ c) ∧ ∀ u ∈ U, c ≤ u)
    (list : ∃ D : Set α, D.Countable ∧ ∀ x y : α, x < y → ∃ d ∈ D, x < d ∧ d < y) :
    Nonempty (α ≃o ℝ) := by
  obtain ⟨D, hD, hd⟩ := list
  have := hD.to_subtype
  have below : ∀ x : α, ∃ d ∈ D, d < x := fun x => by
    obtain ⟨y, hy⟩ := exists_lt x
    obtain ⟨z, hz⟩ := exists_lt y
    obtain ⟨d, hd1, _, h3⟩ := hd z y hz
    exact ⟨d, hd1, h3.trans hy⟩
  have above : ∀ x : α, ∃ d ∈ D, x < d := fun x => by
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨z, hz⟩ := exists_gt y
    obtain ⟨d, hd1, h2, _⟩ := hd y z hz
    exact ⟨d, hd1, hy.trans h2⟩
  have : DenselyOrdered D := ⟨fun a b h => by
    obtain ⟨d, hd1, h2, h3⟩ := hd a b h
    exact ⟨⟨d, hd1⟩, h2, h3⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨d, hd1, h⟩ := below a
    exact ⟨⟨d, hd1⟩, h⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨d, hd1, h⟩ := above a
    exact ⟨⟨d, hd1⟩, h⟩⟩
  have : Nonempty D := by
    obtain ⟨d, hd1, _⟩ := below (Classical.arbitrary α)
    exact ⟨⟨d, hd1⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense D ℚ
  let S : α → Set ℝ := fun x => (fun d : D => ((e d : ℚ) : ℝ)) '' {d : D | (d : α) ≤ x}
  have ne : ∀ x, (S x).Nonempty := fun x => by
    obtain ⟨d, hd1, h⟩ := below x
    exact ⟨_, ⟨d, hd1⟩, h.le, rfl⟩
  have bd : ∀ x, BddAbove (S x) := fun x => by
    obtain ⟨d, hd1, h⟩ := above x
    refine ⟨((e ⟨d, hd1⟩ : ℚ) : ℝ), ?_⟩
    rintro _ ⟨d', hd', rfl⟩
    have : d' ≤ ⟨d, hd1⟩ := hd'.trans h.le
    exact Rat.cast_le.2 (e.monotone this)
  let f : α → ℝ := fun x => sSup (S x)
  have mono : StrictMono f := by
    intro x y hxy
    obtain ⟨d1, m1, h1, h1'⟩ := hd x y hxy
    obtain ⟨d2, m2, h2, h2'⟩ := hd d1 y h1'
    have a : f x ≤ ((e ⟨d1, m1⟩ : ℚ) : ℝ) := by
      refine csSup_le (ne x) ?_
      rintro _ ⟨d, hd', rfl⟩
      have : d ≤ ⟨d1, m1⟩ := hd'.trans h1.le
      exact Rat.cast_le.2 (e.monotone this)
    have b : ((e ⟨d2, m2⟩ : ℚ) : ℝ) ≤ f y :=
      le_csSup (bd y) ⟨⟨d2, m2⟩, h2'.le, rfl⟩
    have c : (⟨d1, m1⟩ : D) < ⟨d2, m2⟩ := h2
    exact lt_of_le_of_lt a (lt_of_lt_of_le (Rat.cast_lt.2 (e.strictMono c)) b)
  have surj : Function.Surjective f := by
    intro c
    let L : Set α := Subtype.val '' {d : D | ((e d : ℚ) : ℝ) ≤ c}
    let U : Set α := Subtype.val '' {d : D | c ≤ ((e d : ℚ) : ℝ)}
    have hL : L.Nonempty := by
      obtain ⟨q, hq⟩ := exists_rat_lt c
      exact ⟨_, e.symm q, by simpa using hq.le, rfl⟩
    have hU : U.Nonempty := by
      obtain ⟨q, hq⟩ := exists_rat_gt c
      exact ⟨_, e.symm q, by simpa using hq.le, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := promise L U hL hU (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have : ((e a : ℚ) : ℝ) ≤ (e b : ℚ) := le_trans ha hb
      exact e.le_iff_le.1 (Rat.cast_le.1 this))
    refine ⟨m, le_antisymm ?_ ?_⟩
    · by_contra h
      rw [not_le] at h
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
      have h1 : m ≤ (e.symm p : α) := hm2 _ ⟨e.symm p, by simpa using hp1.le, rfl⟩
      have : f m ≤ p := by
        refine csSup_le (ne m) ?_
        rintro _ ⟨d, hd', rfl⟩
        have : d ≤ e.symm p := hd'.trans h1
        have := e.monotone this
        rw [e.apply_symm_apply] at this
        exact Rat.cast_le.2 this
      linarith
    · by_contra h
      rw [not_le] at h
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
      have h1 : (e.symm q : α) ≤ m := hm1 _ ⟨e.symm q, by simpa using hq2.le, rfl⟩
      have : (q : ℝ) ≤ f m := le_csSup (bd m) ⟨e.symm q, h1, by simp⟩
      linarith
  exact ⟨StrictMono.orderIsoOfSurjective f mono surj⟩

/-! ### The hole that is seen -/

/-- hole-seen -/
theorem hole_seen : ¬ ∃ f : ℝ → {x : ℝ // x ≠ 0}, Function.Bijective f ∧ Monotone f := by
  rintro ⟨f, ⟨_, hs⟩, hm⟩
  set L := {x : ℝ | (f x).1 < 0} with hL
  have ne : L.Nonempty := by
    obtain ⟨x, hx⟩ := hs ⟨-1, by norm_num⟩
    exact ⟨x, by simp [hL, hx]⟩
  have lt_of : ∀ x y, (f x).1 < (f y).1 → x < y := fun x y h => by
    by_contra hc
    exact absurd (show (f y).1 ≤ (f x).1 from hm (not_lt.1 hc)) (not_le.2 h)
  obtain ⟨p, hp⟩ := hs ⟨1, by norm_num⟩
  have bd : BddAbove L := ⟨p, fun x hx => (lt_of x p (by
    rw [hp]; exact lt_trans (show (f x).1 < 0 from hx) one_pos)).le⟩
  set c := sSup L with hc
  rcases lt_or_gt_of_ne (f c).2 with h | h
  · obtain ⟨y, hy⟩ := hs ⟨(f c).1 / 2, by intro hh; exact (f c).2 (by linarith)⟩
    have h1 : c < y := lt_of c y (by rw [hy]; show (f c).1 < (f c).1 / 2; linarith)
    have h2 : y ∈ L := by
      show (f y).1 < 0
      rw [hy]; show (f c).1 / 2 < 0; linarith
    exact absurd (le_csSup bd h2) (not_le.2 h1)
  · obtain ⟨y, hy⟩ := hs ⟨(f c).1 / 2, by intro hh; exact (f c).2 (by linarith)⟩
    have h1 : y < c := lt_of y c (by rw [hy]; show (f c).1 / 2 < (f c).1; linarith)
    have h2 : c ≤ y := csSup_le ne fun x hx => (lt_of x y (by
      rw [hy]; exact lt_trans (show (f x).1 < 0 from hx) (show 0 < (f c).1 / 2 by linarith))).le
    exact absurd h2 (not_le.2 h1)

/-! ### Programs that print fractions

A program prints a fraction as three natural numbers `(p, m, d)`, meaning `(p - m) / d`. -/

noncomputable def val (t : ℕ × ℕ × ℕ) : ℝ := ((t.1 : ℝ) - t.2.1) / t.2.2

def halts (n i : ℕ) : Bool := (Code.evaln n (Denumerable.ofNat Code i) 0).isSome

def pow2 (n : ℕ) : ℕ := Nat.rec 1 (fun _ r => 2 * r) n

lemma pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ← ih]; rfl

lemma pow2_primrec : Primrec pow2 :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)).of_eq
    fun _ => rfl

def num (n : ℕ) : ℕ :=
  ((List.range n).map fun i => cond (halts n i) (pow2 (n - (i + 1))) 0).foldr (· + ·) 0

lemma halts_primrec : Primrec₂ halts := by
  have h : Primrec fun a : ℕ × ℕ => Code.evaln a.1 (Denumerable.ofNat Code a.2) 0 :=
    Code.primrec_evaln.comp
      ((Primrec.fst.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair (Primrec.const 0))
  exact Primrec.option_isSome.comp h

lemma num_primrec : Primrec num := by
  have h : Primrec₂ fun n i => cond (halts n i) (pow2 (n - (i + 1))) 0 :=
    Primrec.cond halts_primrec
      (pow2_primrec.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.succ.comp Primrec.snd)))
      (Primrec.const 0)
  have hl : Primrec fun n =>
      (List.range n).map fun i => cond (halts n i) (pow2 (n - (i + 1))) 0 :=
    Primrec.list_map Primrec.list_range h
  exact Primrec.list_foldr hl (Primrec.const 0)
    ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)

noncomputable def a (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, if halts n (k - 1) then 1 / 2 ^ k else 0

lemma a_range (n : ℕ) :
    a n = ∑ i ∈ Finset.range n, if halts n i then (1:ℝ) / 2 ^ (i+1) else 0 := by
  induction n with
  | zero => simp [a]
  | succ m _ =>
    unfold a
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by simp)
    intro i _
    rw [add_comm 1 i, Nat.add_sub_cancel]

lemma foldr_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).foldr (· + ·) 0 = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_eq_foldr]; rfl

lemma num_eq (n : ℕ) : (num n : ℝ) / 2 ^ n = a n := by
  rw [a_range, num, foldr_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  cases h : halts n i
  · simp
  · simp only [Bool.cond_true, ite_true, pow2_eq]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1; omega

lemma halts_mono {n m i : ℕ} (h : n ≤ m) (hh : halts n i = true) : halts m i = true := by
  unfold halts at *
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hh
  exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono h hx⟩

lemma term_mono {n m : ℕ} (h : n ≤ m) (i : ℕ) :
    (if halts n i then (1:ℝ) / 2 ^ (i+1) else 0) ≤ if halts m i then (1:ℝ) / 2 ^ (i+1) else 0 := by
  cases hh : halts n i
  · simp only [Bool.false_eq_true, ite_false]; split <;> positivity
  · rw [halts_mono h hh]

lemma a_mono : Monotone a := by
  intro n m h
  rw [a_range, a_range]
  refine le_trans (Finset.sum_le_sum fun i _ => term_mono h i) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => by split <;> positivity

lemma geom (n : ℕ) : ∑ i ∈ Finset.range n, (1:ℝ) / 2 ^ (i+1) = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

lemma a_lt_one (n : ℕ) : a n < 1 := by
  have h : a n ≤ ∑ i ∈ Finset.range n, (1:ℝ) / 2 ^ (i+1) := by
    rw [a_range]
    exact Finset.sum_le_sum fun i _ => by
      split
      · exact le_rfl
      · positivity
  have : (0:ℝ) < 1 / 2 ^ n := by positivity
  rw [geom] at h; linarith

lemma a_jump {n m i : ℕ} (h : n ≤ m) (hi : i < n) (hn : halts n i = false)
    (hm : halts m i = true) : a n + 1 / 2 ^ (i+1) ≤ a m := by
  rw [a_range, a_range]
  have e : (1:ℝ) / 2 ^ (i+1)
      = ∑ j ∈ Finset.range n, if j = i then (1:ℝ) / 2 ^ (i+1) else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range n) i, ite_eq_left (Finset.mem_range.2 hi)]
  rw [e, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum (g := fun j => if halts m j then (1:ℝ) / 2 ^ (j+1) else 0)
    fun j _ => ?_) ?_
  · by_cases hj : j = i
    · subst hj; simp [hn, hm]
    · simp only [ite_eq_right hj, add_zero]; exact term_mono h j
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun j _ _ => by split <;> positivity

def test (t : ℕ × ℕ × ℕ) (k n : ℕ) : Prop :=
  t.2.2 = 0 ∨ t.1 * pow2 (n + k + 1) ≤
    (num n * pow2 (k + 1) + pow2 n) * t.2.2 + t.2.1 * pow2 (n + k + 1)

instance (t k n) : Decidable (test t k n) := by unfold test; infer_instance

lemma test_iff (t : ℕ × ℕ × ℕ) (k n : ℕ) : test t k n ↔ val t ≤ a n + 1 / 2 ^ (k+1) := by
  obtain ⟨p, m, d⟩ := t
  unfold test val
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp only [true_or, true_iff, Nat.cast_zero, div_zero]
    have : (0:ℝ) ≤ a n := by rw [← num_eq]; positivity
    positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [hd.ne', false_or, pow2_eq]
  rw [← @Nat.cast_le ℝ, ← num_eq, div_le_iff₀ hd']
  push_cast
  have P : (0:ℝ) < 2 ^ (n + k + 1) := by positivity
  have key : ((num n : ℝ) / 2 ^ n + 1 / 2 ^ (k + 1)) * d * 2 ^ (n+k+1)
      = ((num n : ℝ) * 2 ^ (k+1) + 2 ^ n) * d := by
    rw [show n + k + 1 = n + (k+1) by omega, pow_add]; field_simp; ring
  rw [← mul_le_mul_iff_left₀ P (b := (p:ℝ) - m), key, sub_mul]
  exact (sub_le_iff_le_add).symm

lemma test_computable {f : ℕ → ℕ × ℕ × ℕ} (hf : Computable f) (k : ℕ → ℕ) (hk : Primrec k) :
    Computable₂ fun x n => decide (k x ≤ n ∧ test (f x) (k x) n) := by
  have H : Primrec fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
      decide (y.2.1 ≤ y.2.2 ∧ test y.1 y.2.1 y.2.2) := by
    have t1 : Primrec fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
    have t2 : Primrec fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have t3 : Primrec fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ => y.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have kk : Primrec fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.1 := Primrec.fst.comp Primrec.snd
    have nn : Primrec fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ => y.2.2 := Primrec.snd.comp Primrec.snd
    have P := pow2_primrec.comp (Primrec.succ.comp (Primrec.nat_add.comp nn kk))
    have lhs := Primrec.nat_mul.comp t1 P
    have rhs := Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (num_primrec.comp nn) (pow2_primrec.comp (Primrec.succ.comp kk)))
          (pow2_primrec.comp nn)) t3)
      (Primrec.nat_mul.comp t2 P)
    have : PrimrecPred fun y : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
        y.2.1 ≤ y.2.2 ∧ test y.1 y.2.1 y.2.2 :=
      (Primrec.nat_le.comp kk nn).and
        ((Primrec.eq.comp t3 (Primrec.const 0)).or (Primrec.nat_le.comp lhs rhs))
    exact this.decide
  exact H.to_comp.comp ((hf.comp Computable.fst).pair
    ((hk.to_comp.comp Computable.fst).pair Computable.snd))

/-- unfinished-sum -/
theorem unfinished_sum :
    ∃ A : ℕ → ℕ, Computable A ∧
      (∀ n, (A n : ℝ) / 2 ^ n = ∑ k ∈ Finset.Icc 1 n,
        if (Code.evaln n (Denumerable.ofNat Code (k - 1)) 0).isSome then (1:ℝ) / 2 ^ k else 0) ∧
      Monotone (fun n => (A n : ℝ) / 2 ^ n) ∧ (∀ n, (A n : ℝ) / 2 ^ n < 1) ∧
      (∃ c, IsLUB (range fun n => (A n : ℝ) / 2 ^ n) c) ∧
      ∀ c, IsLUB (range fun n => (A n : ℝ) / 2 ^ n) c →
        ¬ ∃ q : ℕ → ℕ × ℕ × ℕ, Computable q ∧ ∀ n, |val (q n) - c| ≤ 1 / 2 ^ n := by
  have ea : (fun n => (num n : ℝ) / 2 ^ n) = a := funext num_eq
  have bd : BddAbove (range a) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (a_lt_one n).le⟩
  refine ⟨num, num_primrec.to_comp, num_eq, ?_, ?_, ?_, ?_⟩
  · rw [ea]; exact a_mono
  · intro n; rw [num_eq]; exact a_lt_one n
  · rw [ea]; exact ⟨_, isLUB_csSup (range_nonempty a) bd⟩
  rw [ea]
  rintro c hc ⟨q, hq, happ⟩
  refine ComputablePred.halting_problem 0 ?_
  set k : ℕ → ℕ := fun i => i + 1 with hk
  set t : ℕ → ℕ × ℕ × ℕ := fun i => q (i + 3) with ht
  have htc : Computable t :=
    hq.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3)).to_comp
  have ex : ∀ i, ∃ n, k i ≤ n ∧ test (t i) (k i) n := by
    intro i
    have h1 := abs_le.1 (happ (i+3))
    have h2 : (1:ℝ) / 2 ^ (i+3) < 1 / 2 ^ (k i + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by simp [hk]))
    have h3 : val (t i) - 1 / 2 ^ (k i + 1) < c := by
      simp only [ht]; linarith [h1.2]
    obtain ⟨_, ⟨n, rfl⟩, hn, _⟩ := hc.exists_between h3
    refine ⟨max n (k i), le_max_right _ _, (test_iff _ _ _).2 ?_⟩
    have := a_mono (le_max_left n (k i))
    linarith
  have hfind : Computable fun i => Nat.find (ex i) := by
    have h := test_computable htc k Primrec.succ
    have h2 : Partrec fun i => Nat.rfind fun n => Part.some (decide (k i ≤ n ∧ test (t i) (k i) n)) :=
      Partrec.rfind h.partrec₂
    refine h2.of_eq fun i => ?_
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩)
    · exact Part.mem_some_iff.2 (decide_eq_true (Nat.find_spec (ex i))).symm
    · exact Part.mem_some_iff.2 (decide_eq_false (Nat.find_min (ex i) hm)).symm
  have dec : ∀ i, halts (Nat.find (ex i)) i = true ↔
      (Code.eval (Denumerable.ofNat Code i) 0).Dom := by
    intro i
    obtain ⟨hn1, hn2⟩ := Nat.find_spec (ex i)
    set n := Nat.find (ex i)
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩
    · intro h
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
      obtain ⟨m, hm⟩ := Code.evaln_complete.1 hx
      by_contra hf
      rw [Bool.not_eq_true] at hf
      have hm' : halts (max m n) i = true :=
        halts_mono (le_max_left m n) (Option.isSome_iff_exists.2 ⟨x, hm⟩)
      have h1 := a_jump (le_max_right m n) (show i < n by simp only [hk] at hn1; omega) hf hm'
      have h2 : a (max m n) ≤ c := hc.1 ⟨_, rfl⟩
      have h3 := (test_iff _ _ _).1 hn2
      have h4 := (abs_le.1 (happ (i+3))).1
      simp only [ht] at h3
      simp only [hk] at h3
      have e1 : (1:ℝ) / 2 ^ (i+1+1) = (1 / 2 ^ (i+1)) / 2 := by rw [pow_succ]; field_simp
      have e2 : (1:ℝ) / 2 ^ (i+3) = (1 / 2 ^ (i+1)) / 4 := by
        rw [show i + 3 = i+1+2 by omega, pow_add]; field_simp; norm_num
      have P : (0:ℝ) < 1 / 2 ^ (i+1) := by positivity
      rw [e1] at h3; rw [e2] at h4
      linarith
  have hdec : Computable fun c : Code => halts (Nat.find (ex (Encodable.encode c))) (Encodable.encode c) :=
    halts_primrec.to_comp.comp (hfind.comp Computable.encode) Computable.encode
  refine ComputablePred.computable_iff.2 ⟨_, hdec, ?_⟩
  funext c
  apply propext
  rw [dec, Denumerable.ofNat_encode]

/-- both-sides -/
theorem both_sides (p q : ℕ → ℕ × ℕ × ℕ) (hp : Computable p) (hq : Computable q)
    (up : Monotone fun n => val (p n)) (down : Antitone fun n => val (q n))
    (le : ∀ n, val (p n) ≤ val (q n))
    (close : Tendsto (fun n => val (q n) - val (p n)) atTop (nhds 0)) :
    (∃! x : ℝ, ∀ n, val (p n) ≤ x ∧ x ≤ val (q n)) ∧
      ∀ x : ℝ, (∀ n, val (p n) ≤ x ∧ x ≤ val (q n)) →
        ∃ r : ℕ → ℕ × ℕ × ℕ, Computable r ∧ ∀ n, |val (r n) - x| ≤ 1 / 2 ^ n := by
  have cross : ∀ n m, val (p n) ≤ val (q m) := fun n m =>
    (up (le_max_left n m)).trans ((le _).trans (down (le_max_right n m)))
  have bd : BddAbove (range fun n => val (p n)) :=
    ⟨val (q 0), by rintro _ ⟨n, rfl⟩; exact cross n 0⟩
  have ex : ∃ x : ℝ, ∀ n, val (p n) ≤ x ∧ x ≤ val (q n) :=
    ⟨_, fun n => ⟨le_ciSup bd n, ciSup_le fun m => cross m n⟩⟩
  have uniq : ∀ x y : ℝ, (∀ n, val (p n) ≤ x ∧ x ≤ val (q n)) →
      (∀ n, val (p n) ≤ y ∧ y ≤ val (q n)) → x = y := by
    intro x y hx hy
    have h : |x - y| ≤ 0 := ge_of_tendsto' close fun n => by
      rw [abs_le]
      constructor <;> linarith [(hx n).1, (hx n).2, (hy n).1, (hy n).2]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := ex
    exact ⟨x, hx, fun y hy => uniq y x hy hx⟩
  let norm : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => if t.2.2 = 0 then (0, 0, 1) else t
  have vn : ∀ t, val (norm t) = val t := by
    intro t
    simp only [norm]
    split
    · rename_i h; simp [val, h]
    · rfl
  have pos : ∀ t, 0 < (norm t).2.2 := by
    intro t
    simp only [norm]
    split
    · exact Nat.one_pos
    · omega
  let T : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℕ → Prop := fun s t n =>
    pow2 n * (t.1 * s.2.2 + s.2.1 * t.2.2) ≤
      pow2 n * (s.1 * t.2.2 + t.2.1 * s.2.2) + s.2.2 * t.2.2
  have T_iff : ∀ s t n, 0 < s.2.2 → 0 < t.2.2 → (T s t n ↔ val t - val s ≤ 1 / 2 ^ n) := by
    intro s t n hs ht
    have hs' : (0:ℝ) < s.2.2 := by exact_mod_cast hs
    have ht' : (0:ℝ) < t.2.2 := by exact_mod_cast ht
    simp only [T, pow2_eq]
    rw [← @Nat.cast_le ℝ]
    unfold val
    rw [div_sub_div _ _ ht'.ne' hs'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    constructor <;> intro h <;> linarith
  have found : ∀ n, ∃ m, T (norm (p m)) (norm (q m)) n := by
    intro n
    have h : (0:ℝ) < 1 / 2 ^ n := by positivity
    obtain ⟨m, hm⟩ := (close.eventually (Iio_mem_nhds h)).exists
    refine ⟨m, (T_iff _ _ _ (pos _) (pos _)).2 ?_⟩
    rw [vn, vn]; exact le_of_lt hm
  have hnorm : Primrec norm :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const (0, 0, 1)) Primrec.id
  have TP : Primrec fun y : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => decide (T y.1.1 y.1.2 y.2) := by
    have s : Primrec fun y : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
    have t : Primrec fun y : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
    have s1 := Primrec.fst.comp s
    have s2 := Primrec.fst.comp (Primrec.snd.comp s)
    have s3 := Primrec.snd.comp (Primrec.snd.comp s)
    have t1 := Primrec.fst.comp t
    have t2 := Primrec.fst.comp (Primrec.snd.comp t)
    have t3 := Primrec.snd.comp (Primrec.snd.comp t)
    have P := pow2_primrec.comp (Primrec.snd (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (β := ℕ))
    have : PrimrecPred fun y : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ => T y.1.1 y.1.2 y.2 :=
      Primrec.nat_le.comp
        (Primrec.nat_mul.comp P (Primrec.nat_add.comp (Primrec.nat_mul.comp t1 s3)
          (Primrec.nat_mul.comp s2 t3)))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp P (Primrec.nat_add.comp (Primrec.nat_mul.comp s1 t3)
            (Primrec.nat_mul.comp t2 s3)))
          (Primrec.nat_mul.comp s3 t3))
    exact this.decide
  have test_comp : Computable₂ fun n m => decide (T (norm (p m)) (norm (q m)) n) :=
    TP.to_comp.comp (((hnorm.to_comp.comp (hp.comp Computable.snd)).pair
      (hnorm.to_comp.comp (hq.comp Computable.snd))).pair Computable.fst)
  have hfind : Computable fun n => Nat.find (found n) := by
    have h2 : Partrec fun n => Nat.rfind fun m => Part.some (decide (T (norm (p m)) (norm (q m)) n)) :=
      Partrec.rfind test_comp.partrec₂
    refine h2.of_eq fun n => ?_
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩)
    · exact Part.mem_some_iff.2 (decide_eq_true (Nat.find_spec (found n))).symm
    · exact Part.mem_some_iff.2 (decide_eq_false (Nat.find_min (found n) hm)).symm
  refine ⟨fun n => p (Nat.find (found n)), hp.comp hfind, fun n => ?_⟩
  have h := (T_iff _ _ _ (pos _) (pos _)).1 (Nat.find_spec (found n))
  rw [vn, vn] at h
  have h1 := hx (Nat.find (found n))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-! ### Locally bounded -/

/-- locally-tame -/
theorem locally_tame :
    (∀ (a b : ℝ) (f : ℝ → ℝ),
      (∀ x ∈ Icc a b, ∃ δ > 0, ∃ M, ∀ t ∈ Icc a b, |t - x| < δ → |f t| ≤ M) →
      ∃ M, ∀ t ∈ Icc a b, |f t| ≤ M) ∧
    (∀ r : ℚ, r ∈ Icc (0:ℚ) 2 → ∃ δ : ℚ, 0 < δ ∧ ∃ M : ℚ, ∀ t ∈ Icc (0:ℚ) 2,
      |t - r| < δ → |1 / (t ^ 2 - 2)| ≤ M) ∧
    ∀ M : ℚ, ∃ t ∈ Icc (0:ℚ) 2, M < |1 / (t ^ 2 - 2)| := by
  have irr : ∀ r : ℚ, r ^ 2 - 2 ≠ 0 := by
    intro r h
    have h1 : (r:ℝ) ^ 2 = 2 := by exact_mod_cast (sub_eq_zero.1 h)
    have h2 : Real.sqrt 2 = |(r:ℝ)| := by rw [← h1, Real.sqrt_sq_eq_abs]
    exact irrational_sqrt_two ⟨|r|, by rw [h2]; push_cast; rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b f h
    have key : ∃ M, ∀ t ∈ Icc a b, t ∈ Icc a b → |f t| ≤ M := by
      refine (isCompact_Icc (a := a) (b := b)).induction_on
        (p := fun s => ∃ M, ∀ t ∈ s, t ∈ Icc a b → |f t| ≤ M) ⟨0, by simp⟩ ?_ ?_ ?_
      · rintro s t hst ⟨M, hM⟩
        exact ⟨M, fun x hx => hM x (hst hx)⟩
      · rintro s t ⟨M, hM⟩ ⟨N, hN⟩
        refine ⟨max M N, fun x hx hx' => ?_⟩
        rcases hx with hx | hx
        · exact (hM x hx hx').trans (le_max_left _ _)
        · exact (hN x hx hx').trans (le_max_right _ _)
      · intro x hx
        obtain ⟨δ, hδ, M, hM⟩ := h x hx
        refine ⟨Metric.ball x δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ), M, ?_⟩
        intro t ht ht'
        exact hM t ht' (by rwa [Metric.mem_ball, Real.dist_eq] at ht)
    obtain ⟨M, hM⟩ := key
    exact ⟨M, fun t ht => hM t ht ht⟩
  · intro r _
    have h0 : (0:ℚ) < |r ^ 2 - 2| := abs_pos.2 (irr r)
    set e := |r ^ 2 - 2| with he
    set C := 2 * |r| + 1 with hC
    have Cpos : 0 < C := by positivity
    refine ⟨min 1 (e / (2 * C)), lt_min one_pos (by positivity), 2 / e, fun t _ ht => ?_⟩
    have h1 : |t - r| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have h2 : |t - r| < e / (2 * C) := lt_of_lt_of_le ht (min_le_right _ _)
    have h3 : |t + r| ≤ C := by
      have : t + r = (t - r) + 2 * r := by ring
      rw [this, hC]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]; linarith
    have h4 : |t ^ 2 - r ^ 2| ≤ e / 2 := by
      rw [show t ^ 2 - r ^ 2 = (t - r) * (t + r) by ring, abs_mul]
      refine (mul_le_mul h2.le h3 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h5 : e / 2 ≤ |t ^ 2 - 2| := by
      have := abs_sub_abs_le_abs_sub (r ^ 2 - 2) (t ^ 2 - 2)
      rw [show (r ^ 2 - 2) - (t ^ 2 - 2) = -(t ^ 2 - r ^ 2) by ring, abs_neg, ← he] at this
      linarith
    rw [abs_div, abs_one, div_le_div_iff₀ (abs_pos.2 (irr t)) h0]
    linarith
  · intro M
    set K : ℚ := max M 1 with hK
    have K1 : 1 ≤ K := le_max_right _ _
    have Kp : (0:ℝ) < K := by exact_mod_cast lt_of_lt_of_le one_pos K1
    have s0 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have s1 : (1:ℝ) < Real.sqrt 2 := by nlinarith
    have s3 : Real.sqrt 2 < 3/2 := by nlinarith
    have hlt : max 1 (Real.sqrt 2 - 1 / (4 * K)) < Real.sqrt 2 :=
      max_lt s1 (by have : (0:ℝ) < 1 / (4 * K) := by positivity
                    linarith)
    obtain ⟨t, h1, h2⟩ := exists_rat_btwn hlt
    have h3 : (1:ℝ) < t := lt_of_le_of_lt (le_max_left _ _) h1
    have h4 : Real.sqrt 2 - 1 / (4 * K) < t := lt_of_le_of_lt (le_max_right _ _) h1
    have ht : t ∈ Icc (0:ℚ) 2 := by
      constructor
      · exact_mod_cast (show (0:ℝ) ≤ t by linarith)
      · exact_mod_cast (show (t:ℝ) ≤ 2 by linarith)
    refine ⟨t, ht, lt_of_le_of_lt (le_max_left M 1) ?_⟩
    rw [← hK]
    have neg : (t:ℝ) ^ 2 - 2 < 0 := by nlinarith
    have small : 2 - (t:ℝ) ^ 2 < 1 / K := by
      have e : 2 - (t:ℝ) ^ 2 = (Real.sqrt 2 - t) * (Real.sqrt 2 + t) := by nlinarith
      have a1 : Real.sqrt 2 - t < 1 / (4 * K) := by linarith
      have a2 : Real.sqrt 2 + t < 4 := by linarith
      rw [e]
      have := mul_lt_mul'' a1 a2 (by linarith) (by linarith)
      refine lt_of_lt_of_eq this ?_
      field_simp
    have goal : (K:ℝ) < |1 / ((t:ℝ) ^ 2 - 2)| := by
      rw [abs_div, abs_one, abs_of_neg neg, lt_div_iff₀ (by linarith)]
      have := mul_lt_mul_of_pos_left small Kp
      rw [mul_one_div_cancel Kp.ne'] at this
      linarith
    exact_mod_cast goal

/-! ### Doubling -/

/-- doubling -/
theorem doubling :
    (∀ x d : ℝ, (∀ n : ℕ, ∀ k : ℤ, d ≤ |2 ^ n * x - k|) → d ≤ 1 / 3) ∧
    ∀ n : ℕ, ∀ k : ℤ, (1 / 3 : ℝ) ≤ |(2:ℝ) ^ n * (1 / 3) - (k:ℝ)| := by
  constructor
  · intro x d h
    by_contra hd
    rw [not_le] at hd
    have a := Int.fract_nonneg x
    have b := Int.fract_lt_one x
    have e : x - (⌊x⌋ : ℝ) = Int.fract x := Int.self_sub_floor x
    have h0 := h 0 ⌊x⌋
    have h1 := h 0 (⌊x⌋ + 1)
    have h2 := h 1 (2 * ⌊x⌋ + 1)
    rw [pow_zero, one_mul, e, abs_of_nonneg a] at h0
    push_cast at h1
    rw [pow_zero, one_mul, ← sub_sub, e, abs_of_nonpos (by linarith)] at h1
    have h3 : |2 ^ 1 * x - ((2 * ⌊x⌋ + 1 : ℤ) : ℝ)| < 1 / 3 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    exact absurd (lt_of_lt_of_le hd h2) (not_lt.2 h3.le)
  · intro n k
    have h3 : ¬ (3:ℤ) ∣ 2 ^ n := fun h => by
      have := Int.Prime.dvd_pow' (p := 3) (by norm_num) h
      omega
    have hne : (2:ℤ) ^ n - 3 * k ≠ 0 := fun h => h3 ⟨k, by omega⟩
    have h1 : (1:ℝ) ≤ |(((2:ℤ) ^ n - 3 * k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have e : (2:ℝ) ^ n * (1 / 3) - k = (((2:ℤ) ^ n - 3 * k : ℤ) : ℝ) / 3 := by
      push_cast; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith

/-! ### Peaks -/

def peaksOf (f : ℝ → ℝ) : Set ℝ :=
  {x | ∃ d > 0, ∀ t, 0 < |t - x| → |t - x| < d → f t < f x}

open Classical in
noncomputable def thomae (x : ℝ) : ℝ :=
  if h : ∃ r : ℚ, (r : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

lemma thomae_rat (r : ℚ) : thomae r = 1 / (r.den : ℝ) := by
  have h : ∃ s : ℚ, (s : ℝ) = (r : ℝ) := ⟨r, rfl⟩
  unfold thomae
  rw [dite_eq_left h, Rat.cast_injective h.choose_spec]

lemma peaks_countable (f : ℝ → ℝ) : (peaksOf f).Countable := by
  have h : ∀ x : peaksOf f, ∃ q : ℚ × ℚ, (q.1:ℝ) < x.1 ∧ x.1 < q.2 ∧
      ∀ t : ℝ, (q.1:ℝ) < t → t < q.2 → t ≠ x.1 → f t < f x.1 := by
    rintro ⟨x, d, hd, hf⟩
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x - d/2 < x by linarith)
    obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show x < x + d/2 by linarith)
    refine ⟨(r, s), r2, s1, fun t h1 h2 hne => hf t (abs_pos.2 (sub_ne_zero.2 hne)) ?_⟩
    simp only at h1 h2
    rw [abs_lt]; constructor <;> linarith
  choose q h1 h2 h3 using h
  have inj : Function.Injective q := by
    intro x y e
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have a := h3 x y.1 (by rw [e]; exact h1 y) (by rw [e]; exact h2 y) hne'.symm
    have b := h3 y x.1 (by rw [← e]; exact h1 x) (by rw [← e]; exact h2 x) hne'
    linarith
  exact Set.countable_coe_iff.1 inj.countable

/-- peaks -/
theorem peaks :
    (∀ f : ℝ → ℝ, (peaksOf f).Countable) ∧
    (∀ r : ℚ, thomae r = 1 / (r.den : ℝ)) ∧
    (∀ x : ℝ, (∀ r : ℚ, (r:ℝ) ≠ x) → thomae x = 0) ∧
    peaksOf thomae = range (Rat.cast : ℚ → ℝ) := by
  have irr : ∀ x : ℝ, (∀ r : ℚ, (r:ℝ) ≠ x) → thomae x = 0 := by
    intro x h
    unfold thomae
    rw [dite_eq_right]
    rintro ⟨r, hr⟩
    exact h r hr
  have nonneg : ∀ x, 0 ≤ thomae x := by
    intro x
    unfold thomae
    split <;> positivity
  refine ⟨peaks_countable, thomae_rat, irr, ?_⟩
  ext x
  constructor
  · rintro ⟨d, hd, hf⟩
    by_contra hx
    have h0 : thomae x = 0 := irr x fun r hr => hx ⟨r, hr⟩
    have e : |x + d/2 - x| = d/2 := by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    have := hf (x + d/2) (by rw [e]; linarith) (by rw [e]; linarith)
    rw [h0] at this
    exact absurd this (not_lt.2 (nonneg _))
  · rintro ⟨r, rfl⟩
    have rd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
    refine ⟨1 / (r.den:ℝ) ^ 2, by positivity, fun t h0 h1 => ?_⟩
    rw [thomae_rat]
    by_cases ht : ∃ s : ℚ, (s:ℝ) = t
    · obtain ⟨s, rfl⟩ := ht
      rw [thomae_rat]
      have sd : (0:ℝ) < s.den := by exact_mod_cast s.den_pos
      apply one_div_lt_one_div_of_lt rd
      rw [Nat.cast_lt]
      by_contra hc
      rw [not_lt] at hc
      have hne : s.num * r.den - r.num * s.den ≠ 0 := by
        intro h
        have : s = r := Rat.eq_iff_mul_eq_mul.2 (by omega)
        rw [this, sub_self, abs_zero] at h0
        exact lt_irrefl _ h0
      have one : (1:ℝ) ≤ |((s.num * r.den - r.num * s.den : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      have e : (s:ℝ) - r = ((s.num * r.den - r.num * s.den : ℤ) : ℝ) / (s.den * r.den) := by
        rw [Rat.cast_def s, Rat.cast_def r, div_sub_div _ _ sd.ne' rd.ne']
        push_cast; ring
      rw [e, abs_div, abs_of_pos (mul_pos sd rd)] at h1
      have le : (s.den:ℝ) * r.den ≤ (r.den:ℝ)^2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) rd.le
      have : 1 / (r.den:ℝ)^2 ≤ |((s.num * r.den - r.num * s.den : ℤ) : ℝ)| / (s.den * r.den) :=
        le_trans (one_div_le_one_div_of_le (mul_pos sd rd) le)
          (div_le_div_of_nonneg_right one (mul_pos sd rd).le)
      linarith
    · rw [irr t fun s hs => ht ⟨s, hs⟩]
      positivity

end Arche.Lessons.Claims.Gaps2
