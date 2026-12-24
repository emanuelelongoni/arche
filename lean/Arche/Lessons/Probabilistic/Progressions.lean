import Arche.Lessons.Probabilistic.Choices

/-! Two colours for `1, …, N` without a progression of `k` terms of one colour, by the local
lemma, and the comparison with the count of all progressions. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Progressions
open Choices

/-- The numbers `1, …, N`. -/
abbrev Num (N : ℕ) : Type := {x : ℕ // x ∈ Icc 1 N}

/-- The progressions `a, a + d, …, a + (k - 1) d` in `{1, …, N}`, given by `(a, d)`. -/
def progs (N k : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun z => z.1 + (k - 1) * z.2 ≤ N

lemma mem_progs {N k : ℕ} (hk : 2 ≤ k) {z : ℕ × ℕ} :
    z ∈ progs N k ↔ 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ z.1 + (k - 1) * z.2 ≤ N := by
  simp only [progs, mem_filter, mem_product, mem_Icc]
  refine ⟨fun h => ⟨h.1.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨⟨h.1, ?_⟩, h.2.1, ?_⟩, h.2.2⟩⟩
  · exact (Nat.le_add_right _ _).trans h.2.2
  · have : 1 * z.2 ≤ (k - 1) * z.2 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- The terms of a progression. -/
def terms (N k : ℕ) (z : ℕ × ℕ) : Finset (Num N) :=
  univ.filter fun x => ∃ i < k, (x : ℕ) = z.1 + i * z.2

lemma term_mem {N k : ℕ} (hk : 2 ≤ k) {z : ℕ × ℕ} (hz : z ∈ progs N k) {i : ℕ} (hi : i < k) :
    z.1 + i * z.2 ∈ Icc 1 N := by
  rw [mem_progs hk] at hz
  have : i * z.2 ≤ (k - 1) * z.2 := Nat.mul_le_mul_right _ (by omega)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma card_terms {N k : ℕ} (hk : 2 ≤ k) {z : ℕ × ℕ} (hz : z ∈ progs N k) :
    (terms N k z).card = k := by
  have hd : 1 ≤ z.2 := ((mem_progs hk).mp hz).2.1
  have : (terms N k z).card = (range k).card := by
    symm
    refine card_bij (fun i hi => ⟨z.1 + i * z.2, term_mem hk hz (mem_range.mp hi)⟩) ?_ ?_ ?_
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _, i, mem_range.mp hi, rfl⟩
    · intro i _ j _ h
      have h : z.1 + i * z.2 = z.1 + j * z.2 := congrArg Subtype.val h
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    · intro x hx
      obtain ⟨i, hi, h⟩ := (mem_filter.mp hx).2
      exact ⟨i, mem_range.mpr hi, Subtype.ext h.symm⟩
  rw [this, card_range]

/-! ### Step 1 -/

/-- The difference is at most `(N - 1) / (k - 1)`. -/
lemma difference_le {N k : ℕ} (hk : 2 ≤ k) {z : ℕ × ℕ} (hz : z ∈ progs N k) :
    z.2 ≤ (N - 1) / (k - 1) := by
  rw [mem_progs hk] at hz
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  omega

/-- A number lies in at most `k (N - 1) / (k - 1)` progressions: the place of the number and the
difference determine the progression. -/
lemma card_through {N k : ℕ} (hk : 2 ≤ k) (x : Num N) :
    ((progs N k).filter fun z => x ∈ terms N k z).card ≤ k * ((N - 1) / (k - 1)) := by
  have sub : ((progs N k).filter fun z => x ∈ terms N k z) ⊆
      (range k ×ˢ Icc 1 ((N - 1) / (k - 1))).image fun w => ((x : ℕ) - w.1 * w.2, w.2) := by
    intro z hz
    obtain ⟨hz, hx⟩ := mem_filter.mp hz
    obtain ⟨i, hi, h⟩ := (mem_filter.mp hx).2
    refine mem_image.mpr ⟨(i, z.2), mem_product.mpr ⟨mem_range.mpr hi, mem_Icc.mpr
      ⟨((mem_progs hk).mp hz).2.1, difference_le (z := z) hk hz⟩⟩, Prod.ext ?_ rfl⟩
    change (x : ℕ) - i * z.2 = z.1
    omega
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

/-- The progressions that have an element in common with `z`, itself included. -/
def meeting (N k : ℕ) (z : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (progs N k).filter fun w => ¬ Disjoint (terms N k z) (terms N k w)

/-- Step 1. Each progression meets fewer than `2 k N` progressions, itself included. -/
lemma card_meeting {N k : ℕ} (hk : 2 ≤ k) {z : ℕ × ℕ} (hz : z ∈ progs N k) :
    (meeting N k z).card < 2 * k * N := by
  have sub : meeting N k z ⊆ (terms N k z).biUnion fun x =>
      (progs N k).filter fun w => x ∈ terms N k w := by
    intro w hw
    obtain ⟨hw, h⟩ := mem_filter.mp hw
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hw, hx'⟩⟩
  have h₁ : (meeting N k z).card ≤ k * (k * ((N - 1) / (k - 1))) := by
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun x _ =>
      card_through hk x).trans ?_)
    rw [card_terms hk hz]
  have hN : 1 ≤ N := by have := (mem_progs hk).mp hz; omega
  have h₂ : k * ((N - 1) / (k - 1)) ≤ 2 * (N - 1) := by
    calc k * ((N - 1) / (k - 1)) ≤ (2 * (k - 1)) * ((N - 1) / (k - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((k - 1) * ((N - 1) / (k - 1))) := by ring
      _ ≤ 2 * (N - 1) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  calc (meeting N k z).card ≤ k * (2 * (N - 1)) := h₁.trans (Nat.mul_le_mul_left _ h₂)
    _ < k * (2 * N) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ = 2 * k * N := by ring

/-! ### Step 2 -/

/-- All elements of `S` have the same colour. -/
def oneColour {N : ℕ} (S : Finset (Num N)) (c : Num N → Bool) : Prop := ∃ b, ∀ x ∈ S, c x = b

lemma oneColour_uses {N : ℕ} (S : Finset (Num N)) : UsesOnly (V := fun _ => Bool) (oneColour S) S :=
  fun c c' h => exists_congr fun b => forall₂_congr fun x hx => by rw [h x hx]

lemma chance_eq {N : ℕ} (A : (Num N → Bool) → Prop) :
    chance (V := fun _ => Bool) A = (univ.filter A).card / 2 ^ Fintype.card (Num N) := by
  have : (Fintype.card (Num N → Bool) : ℝ) = 2 ^ Fintype.card (Num N) := by simp
  rw [← this, chance]
  congr!

/-- `P(A) = 2^{1-k}`. -/
lemma chance_oneColour {N : ℕ} (S : Finset (Num N)) (h : S.Nonempty) :
    chance (V := fun _ => Bool) (oneColour S) = 2 * (1 / 2) ^ S.card := by
  have e : univ.filter (oneColour S) =
      (univ.filter fun c : Num N → Bool => ∀ x ∈ S, c x = (fun _ => true) x) ∪
        univ.filter fun c : Num N → Bool => ∀ x ∈ S, c x = (fun _ => false) x := by
    ext c; simp [oneColour, or_comm]
  have d : Disjoint (univ.filter fun c : Num N → Bool => ∀ x ∈ S, c x = (fun _ => true) x)
      (univ.filter fun c : Num N → Bool => ∀ x ∈ S, c x = (fun _ => false) x) := by
    obtain ⟨x, hx⟩ := h
    refine disjoint_left.mpr fun c h₁ h₂ => ?_
    have := ((mem_filter.mp h₁).2 x hx).symm.trans ((mem_filter.mp h₂).2 x hx)
    simp at this
  rw [chance_eq, e, card_union_of_disjoint d, Nat.cast_add, Shared.prescribed, Shared.prescribed]
  field_simp
  ring

/-- Step 2. A colouring of `1, …, N` without a progression of one colour. -/
theorem colouring {k N : ℕ} (hk : 3 ≤ k) (hN : 1 ≤ N)
    (h : (N : ℝ) ≤ 2 ^ (k - 2) / (Real.exp 1 * k)) :
    ∃ c : Num N → Bool, ∀ z ∈ progs N k, ¬ oneColour (terms N k z) c := by
  have hk' : 2 ≤ k := by omega
  have pos : 1 ≤ 2 * k * N := Nat.mul_pos (by omega) hN
  suffices key : ∃ c : Num N → Bool, ∀ z : {z // z ∈ progs N k}, ¬ oneColour (terms N k z) c from
    key.imp fun c hc z hz => hc ⟨z, hz⟩
  refine avoidAll (V := fun _ : Num N => Bool) (J := {z // z ∈ progs N k})
    (fun z => oneColour (terms N k z)) (fun z => terms N k z) (fun z => oneColour_uses _)
    (fun z => univ.filter fun w => w ≠ z ∧ ¬ Disjoint (terms N k z) (terms N k w))
    (fun z w hw hd => mem_filter.mpr ⟨mem_univ _, hw, hd⟩)
    (2 * k * N - 1) (2 * (1 / 2) ^ k) ?_ ?_ ?_
  · intro z
    have : (univ.filter fun w : {z // z ∈ progs N k} =>
        w ≠ z ∧ ¬ Disjoint (terms N k z) (terms N k w)).card ≤ (meeting N k z).card - 1 := by
      have self : (z : ℕ × ℕ) ∈ meeting N k z := by
        refine mem_filter.mpr ⟨z.2, ?_⟩
        rw [disjoint_self, bot_eq_empty, ← card_eq_zero, card_terms hk' z.2]
        omega
      rw [← card_erase_of_mem self]
      refine card_le_card_of_injOn Subtype.val (fun w hw => ?_) Subtype.val_injective.injOn
      obtain ⟨h₁, h₂⟩ := (mem_filter.mp hw).2
      exact mem_erase.mpr ⟨fun e => h₁ (Subtype.ext e), mem_filter.mpr ⟨w.2, h₂⟩⟩
    have := card_meeting hk' z.2
    omega
  · intro z
    have := card_terms hk' z.2
    rw [chance_oneColour _ (card_pos.mp (by omega)), this]
  · have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [le_div_iff₀ (by positivity)] at h
    have e : ((2 * k * N - 1 : ℕ) : ℝ) + 1 = 2 * k * N := by
      rw [Nat.cast_sub pos]; push_cast; ring
    have p : (2 : ℝ) ^ k = 2 ^ (k - 2) * 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [e, one_div, inv_pow, p]
    have : (0 : ℝ) < 2 ^ (k - 2) := by positivity
    field_simp
    nlinarith

/-! ### Step 3 -/

/-- With `q = k - 1` and the largest difference `t` there are `t N - q t (t + 1) / 2`
progressions. -/
lemma two_mul_card {N k : ℕ} (hk : 2 ≤ k) :
    2 * ((progs N k).card : ℝ) = 2 * ((N - 1) / (k - 1) : ℕ) * N -
      (k - 1) * ((N - 1) / (k - 1) : ℕ) * (((N - 1) / (k - 1) : ℕ) + 1) := by
  have fibres : (progs N k).card = ∑ d ∈ Icc 1 ((N - 1) / (k - 1)), (N - (k - 1) * d) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Icc 1 ((N - 1) / (k - 1)))]
    · refine sum_congr rfl fun d hd => ?_
      have hd := mem_Icc.mp hd
      rw [show N - (k - 1) * d = (Icc 1 (N - (k - 1) * d)).card by simp]
      refine card_nbij' Prod.fst (fun a => (a, d)) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨hz, h⟩ := mem_filter.mp hz
        have := (mem_progs hk).mp hz
        rw [h] at this
        exact mem_coe.mpr (mem_Icc.mpr ⟨this.1, by omega⟩)
      · intro a ha
        have := mem_Icc.mp ha
        exact mem_filter.mpr ⟨(mem_progs hk).mpr ⟨this.1, hd.1, by dsimp only; omega⟩, rfl⟩
      · intro z hz
        exact Prod.ext rfl (mem_filter.mp hz).2.symm
      · intro a _; rfl
    · intro z hz
      exact mem_coe.mpr (mem_Icc.mpr ⟨((mem_progs hk).mp hz).2.1, difference_le hk hz⟩)
  have real (t : ℕ) (ht : (k - 1) * t ≤ N) :
      2 * ((∑ d ∈ Icc 1 t, (N - (k - 1) * d) : ℕ) : ℝ) = 2 * t * N - (k - 1) * t * (t + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have : (k - 1) * t ≤ (k - 1) * (t + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [sum_Icc_succ_top (by omega), Nat.cast_add, mul_add, ih (this.trans ht), Nat.cast_sub ht]
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
      ring
  rw [fibres]
  exact real _ ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))

/-- Step 3. The number of progressions is `N² / (2 (k - 1))` up to `N / 2`. -/
theorem count {N k : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    (N : ℝ) * (N - (k - 1)) / (2 * (k - 1)) ≤ (progs N k).card ∧
      ((progs N k).card : ℝ) ≤ N * (N - (k - 1)) / (2 * (k - 1)) + (k - 1) / 8 := by
  have q0 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have c := two_mul_card (N := N) hk
  have cast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have t₁ : ((k : ℝ) - 1) * ((N - 1) / (k - 1) : ℕ) ≤ N := by
    rw [← cast]; exact_mod_cast (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)
  have t₂ : (N : ℝ) ≤ (k - 1) * (((N - 1) / (k - 1) : ℕ) + 1) := by
    have := Nat.lt_mul_div_succ (N - 1) (show 0 < k - 1 by omega)
    rw [← cast]; exact_mod_cast (by omega : N ≤ (k - 1) * ((N - 1) / (k - 1) + 1))
  generalize (((N - 1) / (k - 1) : ℕ) : ℝ) = t at c t₁ t₂
  generalize (k : ℝ) - 1 = q at *
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr t₁) (sub_nonneg.mpr t₂)]
  · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (q * t) + q - 2 * N)]

/-- The mean number of progressions with one colour. -/
def meanNumber (N k : ℕ) : ℝ :=
  (∑ c : Num N → Bool, (((progs N k).filter fun z => oneColour (terms N k z) c).card : ℝ)) /
    2 ^ Fintype.card (Num N)

lemma meanNumber_eq {N k : ℕ} (hk : 2 ≤ k) :
    meanNumber N k = (progs N k).card / 2 ^ (k - 1) := by
  have h : ∀ z ∈ progs N k, chance (V := fun _ => Bool) (oneColour (terms N k z)) =
      1 / 2 ^ (k - 1) := by
    intro z hz
    have := card_terms hk hz
    rw [chance_oneColour _ (card_pos.mp (by omega)), this]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, one_div_pow]; field_simp
  simp only [chance_eq] at h
  simp only [meanNumber, card_filter, Nat.cast_sum]
  rw [sum_comm, sum_div, div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz => ?_
  rw [← h z hz, card_filter, Nat.cast_sum]

/-- Step 3. If the mean number is less than `1`, then `N < √(2(k-1)) · 2^{(k-1)/2} + (k-1)`, and it
is less than `1` for all `N` up to `√(2(k-1)) · 2^{(k-1)/2}`. -/
theorem simpleCount {N k : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    (meanNumber N k < 1 → (N : ℝ) < √(2 * (k - 1)) * √(2 ^ (k - 1)) + (k - 1)) ∧
      ((N : ℝ) ≤ √(2 * (k - 1)) * √(2 ^ (k - 1)) → meanNumber N k < 1) := by
  have q0 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨low, high⟩ := count hk hN
  have N0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have P : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  rw [meanNumber_eq hk, div_lt_one P, ← Real.sqrt_mul (by positivity)]
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (k - 1) * 2 ^ (k - 1) by positivity)
  have s0 := Real.sqrt_nonneg (2 * ((k : ℝ) - 1) * 2 ^ (k - 1))
  have small : N ≤ k - 1 → (progs N k).card = 0 := fun h => by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => ?_)
    have hz := (mem_progs hk).mp hz
    have : (k - 1) * 1 ≤ (k - 1) * z.2 := Nat.mul_le_mul_left _ hz.2.1
    omega
  generalize √(2 * ((k : ℝ) - 1) * 2 ^ (k - 1)) = r at *
  constructor
  · intro h
    have h := low.trans_lt h
    rw [div_lt_iff₀ (by positivity)] at h
    nlinarith
  · intro h
    by_cases hs : N ≤ k - 1
    · rw [small hs]; simp
    · have hq : (k : ℝ) - 1 < N := by
        have : k < N + 1 := by omega
        have : (k : ℝ) < N + 1 := by exact_mod_cast this
        linarith
      refine high.trans_lt ?_
      rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      nlinarith

/-- The bound of the simple count is much smaller than the one of the local lemma: their
quotient tends to `0`. -/
theorem muchSmaller : Filter.Tendsto (fun k : ℕ => (√(2 * (k - 1)) * √(2 ^ (k - 1)) + (k - 1)) /
    (2 ^ (k - 2) / (Real.exp 1 * k)) : ℕ → ℝ) Filter.atTop (nhds 0) := by
  have r0 : (0 : ℝ) < √2 := by positivity
  have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have r1 : 1 / √2 < (1 : ℝ) := by
    rw [div_lt_one r0]
    nlinarith
  have lim := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := 1 / √2)
    (by rwa [abs_of_pos (by positivity)])).const_mul (12 * Real.exp 1))
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ k - 1 := by linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have e₁ : √(2 ^ (j + 2 - 1) : ℝ) = √2 ^ (j + 1) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, s2]; rfl
    have e₂ : √(2 * (((j + 2 : ℕ) : ℝ) - 1)) ≤ 2 * ((j + 2 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have e₃ : (((j + 2 : ℕ) : ℝ) - 1) ≤ ((j + 2 : ℕ) : ℝ) * √2 ^ (j + 1) := by
      have : 1 ≤ √2 ^ (j + 1) := one_le_pow₀ (by nlinarith)
      have n0 : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have e₄ : (2 : ℝ) ^ (j + 2 - 2) = √2 ^ (j + 1) * √2 ^ (j + 2) / (2 * √2) := by
      have : (2 : ℝ) ^ (j + 2 - 2) = √2 ^ j * √2 ^ j := by rw [← mul_pow, s2]; rfl
      rw [this, eq_div_iff (by positivity), pow_succ, pow_add]
      linear_combination -(√2 ^ j * √2 ^ j * √2) * s2
    have s15 : √2 ≤ 2 := by nlinarith
    rw [e₁, e₄, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have n0 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    generalize ((j + 2 : ℕ) : ℝ) = n at *
    have pw : 0 < √2 ^ (j + 1) := by positivity
    have num : √(2 * (n - 1)) * √2 ^ (j + 1) + (n - 1) ≤ 3 * n * √2 ^ (j + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right e₂ pw.le]
    have E := Real.exp_pos 1
    have goal : 12 * Real.exp 1 * (n ^ 2 * (1 / √2) ^ (j + 2)) *
        (√2 ^ (j + 1) * √2 ^ (j + 2) / (2 * √2)) =
          3 * n * √2 ^ (j + 1) * (Real.exp 1 * n) * (2 / √2) := by
      rw [one_div_pow]; field_simp; ring
    rw [goal]
    have two : 1 ≤ 2 / √2 := by rwa [le_div_iff₀ r0, one_mul]
    calc _ ≤ 3 * n * √2 ^ (j + 1) * (Real.exp 1 * n) :=
          mul_le_mul_of_nonneg_right num (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) two

/-- `x.comb.probabilistic.progressions.solution`. The first part is the colouring, for the numbers
`1, …, N` and progressions `a, a + d, …, a + (k - 1) d` with `d ≥ 1`. The other parts compare with
the count of all progressions. -/
theorem solution {k N : ℕ} (hk : 3 ≤ k) (hN : 1 ≤ N) :
    ((N : ℝ) ≤ 2 ^ (k - 2) / (Real.exp 1 * k) → ∃ c : ℕ → Bool, ∀ a d, 1 ≤ a → 1 ≤ d →
      a + (k - 1) * d ≤ N → ∃ i < k, ∃ j < k, c (a + i * d) ≠ c (a + j * d)) ∧
    meanNumber N k = (progs N k).card / 2 ^ (k - 1) ∧
    ((N : ℝ) * (N - (k - 1)) / (2 * (k - 1)) ≤ (progs N k).card ∧
      ((progs N k).card : ℝ) ≤ N * (N - (k - 1)) / (2 * (k - 1)) + (k - 1) / 8) ∧
    (meanNumber N k < 1 → (N : ℝ) < √(2 * (k - 1)) * √(2 ^ (k - 1)) + (k - 1)) ∧
    ((N : ℝ) ≤ √(2 * (k - 1)) * √(2 ^ (k - 1)) → meanNumber N k < 1) ∧
    Filter.Tendsto (fun k : ℕ => (√(2 * (k - 1)) * √(2 ^ (k - 1)) + (k - 1)) /
      (2 ^ (k - 2) / (Real.exp 1 * k)) : ℕ → ℝ) Filter.atTop (nhds 0) := by
  have hk' : 2 ≤ k := by omega
  refine ⟨fun h => ?_, meanNumber_eq hk', count hk' hN, (simpleCount hk' hN).1,
    (simpleCount hk' hN).2, muchSmaller⟩
  obtain ⟨c, hc⟩ := colouring hk hN h
  refine ⟨fun x => if hx : x ∈ Icc 1 N then c ⟨x, hx⟩ else true, fun a d ha hd h => ?_⟩
  have hz : (a, d) ∈ progs N k := (mem_progs hk').mpr ⟨ha, hd, h⟩
  by_contra hn
  push Not at hn
  refine hc _ hz ⟨c ⟨a + 0 * d, term_mem hk' hz (by omega)⟩, fun x hx => ?_⟩
  obtain ⟨i, hi, hx⟩ := (mem_filter.mp hx).2
  have := hn i hi 0 (by omega)
  rw [dite_eq_left (term_mem hk' hz hi), dite_eq_left (term_mem hk' hz (i := 0) (by omega))] at this
  rw [← this]
  exact congrArg c (Subtype.ext hx)

end Arche.Lessons.Probabilistic.Progressions
