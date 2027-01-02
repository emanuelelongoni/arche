import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# The chances of endless tossing

The space `C` of sequences of zeros (`false`) and ones (`true`), with the smallest system of events
that contains the sets `[w]` of all sequences beginning with a finite word `w`. The places are
numbered from `0`, so the place `k` here is the place `k + 1` of the prose. The probability is built
from the binary digits of a point of `[0,1)` and Lebesgue measure.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.Next.N12Chance.Endless

/-- The sequences of zeros and ones. A separate type, so that Mathlib's product
σ-algebra on `ℕ → Bool` plays no part. -/
def C : Type := ℕ → Bool

/-- The first `n` letters of a sequence. -/
def start (n : ℕ) (x : C) : Fin n → Bool := fun i => x i

/-- The set `[w]` of all sequences that begin with the word `w`. -/
def cyl {n : ℕ} (w : Fin n → Bool) : Set C := {x | ∀ i : Fin n, x i = w i}

/-- The sets `[w]`, for all finite words. -/
def cylinders : Set (Set C) := {A | ∃ (n : ℕ) (w : Fin n → Bool), A = cyl w}

/-- The system of events: the smallest one that contains all sets `[w]`. -/
instance : MeasurableSpace C := MeasurableSpace.generateFrom cylinders

/-- The map that turns over the toss at the place `k`. -/
def flip (k : ℕ) (x : C) : C := fun i => if i = k then !(x i) else x i

lemma mem_cyl {n : ℕ} {w : Fin n → Bool} {x : C} : x ∈ cyl w ↔ start n x = w :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

lemma measurableSet_cyl {n : ℕ} (w : Fin n → Bool) : MeasurableSet (cyl w) :=
  MeasurableSpace.measurableSet_generateFrom ⟨n, w, rfl⟩

lemma flip_flip (k : ℕ) (x : C) : flip k (flip k x) = x := by
  funext i
  by_cases h : i = k <;> simp [flip, h]

lemma image_flip (k : ℕ) (A : Set C) : flip k '' A = flip k ⁻¹' A :=
  congrFun (image_eq_preimage_of_inverse (flip_flip k) (flip_flip k)) A

/-- `τ_k([w]) = [w']`, where `w'` differs from `w` exactly at the place `k`. -/
lemma flip_cyl {n : ℕ} (w : Fin n → Bool) (k : Fin n) :
    flip k '' cyl w = cyl (Function.update w k (!(w k))) := by
  rw [image_flip]
  ext x
  refine forall_congr' fun i => ?_
  by_cases h : i = k
  · subst h
    simp only [flip, ite_true, Function.update_self]
    cases x i <;> cases w i <;> simp
  · have h' : (i : ℕ) ≠ k := fun e => h (Fin.ext e)
    simp [flip, h, h']

/-- `τ_k([w]) = [w]` if the place `k` lies behind the word. -/
lemma flip_cyl_of_le {n : ℕ} (w : Fin n → Bool) {k : ℕ} (hk : n ≤ k) :
    flip k '' cyl w = cyl w := by
  rw [image_flip]
  ext x
  refine forall_congr' fun i => ?_
  have h' : (i : ℕ) ≠ k := by have := i.2; omega
  simp [flip, h']

/-- The probabilities that do not change if one toss is turned over. -/
def Invariant (P : Measure C) : Prop :=
  IsProbabilityMeasure P ∧ ∀ (k : ℕ) (A : Set C), MeasurableSet A → P (flip k '' A) = P A

/-- The sets of the words of one length are disjoint, so the chance of a finite union of them is
the sum. -/
lemma measure_words (P : Measure C) {n : ℕ} (T : Finset (Fin n → Bool)) :
    P {x | start n x ∈ T} = ∑ w ∈ T, P (cyl w) := by
  have : {x : C | start n x ∈ T} = ⋃ w ∈ T, cyl w := by
    ext x; simp [mem_cyl]
  rw [this, measure_biUnion_finset _ fun w _ => measurableSet_cyl w]
  intro w _ w' _ hne
  exact Set.disjoint_left.2 fun x h h' => hne ((mem_cyl.1 h).symm.trans (mem_cyl.1 h'))

/-- Step 1. An invariant probability gives `2⁻ⁿ` to each word of length `n`. -/
lemma words_of_one_length {P : Measure C} (hP : Invariant P) {n : ℕ} (w : Fin n → Bool) :
    P (cyl w) = 2⁻¹ ^ n := by
  have := hP.1
  -- by several changes one reaches every other word
  have reach : ∀ (S : Finset (Fin n)) (u v : Fin n → Bool), (∀ i ∉ S, u i = v i) →
      P (cyl u) = P (cyl v) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro u v h; rw [funext fun i => h i (Finset.notMem_empty i)]
    | insert a S _ ih =>
      intro u v h
      by_cases ha : u a = v a
      · refine ih u v fun i hi => ?_
        by_cases hia : i = a
        · rw [hia, ha]
        · exact h i (by simp [hia, hi])
      · rw [← hP.2 a (cyl u) (measurableSet_cyl u), flip_cyl]
        refine ih _ v fun i hi => ?_
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
          revert ha; cases u i <;> cases v i <;> simp
        · rw [Function.update_of_ne hia]
          exact h i (by simp [hia, hi])
  have total : ∑ v : Fin n → Bool, P (cyl v) = 1 := by
    rw [← measure_words P Finset.univ]; simp
  rw [Finset.sum_congr rfl fun v _ => reach Finset.univ v w (by simp)] at total
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at total
  rw [mul_comm] at total
  rw [ENNReal.eq_inv_of_mul_eq_one_left total, ENNReal.inv_pow]

/-- The sets `[w]` are closed under nonempty intersections: of two words, one is a beginning of the
other, or the intersection is empty. -/
lemma isPiSystem_cylinders : IsPiSystem cylinders := by
  have key : ∀ {n m : ℕ} (u : Fin n → Bool) (v : Fin m → Bool), n ≤ m →
      (cyl u ∩ cyl v).Nonempty → cyl u ∩ cyl v = cyl v := by
    rintro n m u v hnm ⟨x, hu, hv⟩
    refine inter_eq_right.2 fun y hy i => ?_
    have h1 := hy ⟨i, by omega⟩
    have h2 := hv ⟨i, by omega⟩
    exact (h1.trans h2.symm).trans (hu i)
  rintro _ ⟨n, u, rfl⟩ _ ⟨m, v, rfl⟩ hne
  rcases le_total n m with h | h
  · exact ⟨m, v, key u v h hne⟩
  · rw [inter_comm] at hne ⊢
    exact ⟨n, u, key v u h hne⟩

/-- Step 2. Two probabilities that agree on all sets `[w]` are equal. -/
lemma eq_of_agree {P Q : Measure C} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (n : ℕ) (w : Fin n → Bool), P (cyl w) = Q (cyl w)) : P = Q := by
  refine ext_of_generate_finite cylinders rfl isPiSystem_cylinders ?_ (by simp)
  rintro _ ⟨n, w, rfl⟩
  exact h n w

/-! ### Step 3: binary digits -/

/-- The half-open unit interval. -/
abbrev I : Type := Ico (0 : ℝ) 1

/-- The sequence of binary digits: the digit at the place `k` (the place `k + 1` of the prose) is
the remainder of the integer part of `2 ^ (k + 1) * t` modulo `2`. -/
noncomputable def digits (t : I) : C := fun k => decide (⌊(2 : ℝ) ^ (k + 1) * t⌋₊ % 2 = 1)

/-- The number `w₁ 2ⁿ⁻¹ + ⋯ + wₙ`. -/
def value {n : ℕ} (w : Fin n → Bool) : ℕ := ∑ i : Fin n, (w i).toNat * 2 ^ (n - 1 - i)

lemma value_start_succ (n : ℕ) (x : C) :
    value (start (n + 1) x) = 2 * value (start n x) + (x n).toNat := by
  simp only [value, start, Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : n + 1 - 1 - (i.castSucc : ℕ) = (n - 1 - i) + 1 := by
      have := i.2; simp only [Fin.val_castSucc]; omega
    rw [this, pow_succ, Fin.val_castSucc]; ring
  · simp

lemma value_injective {n : ℕ} (x y : C) (h : value (start n x) = value (start n y)) :
    start n x = start n y := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    rw [value_start_succ, value_start_succ] at h
    have hx := Bool.toNat_le (x n)
    have hy := Bool.toNat_le (y n)
    have h1 := ih (by omega)
    have h2 : x n = y n := by
      have : (x n).toNat = (y n).toNat := by omega
      revert this; cases x n <;> cases y n <;> simp
    funext i
    rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with hi | hi
    · exact congrFun h1 ⟨i, hi⟩
    · simpa [start, hi] using h2

/-- The first `n` digits of `t`, read as a number, give the integer part of `2ⁿ t`. -/
lemma value_digits (t : I) (n : ℕ) : value (start n (digits t)) = ⌊(2 : ℝ) ^ n * t⌋₊ := by
  induction n with
  | zero =>
    have : ⌊(t : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 t.2.2
    simp [value, this]
  | succ n ih =>
    rw [value_start_succ, ih]
    have h := Nat.cast_mul_floor_div_cancel two_ne_zero ((2 : ℝ) ^ n * t)
    rw [Nat.cast_ofNat, ← mul_assoc, ← pow_succ'] at h
    have hd : (digits t n).toNat = ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ % 2 := by
      rcases Nat.mod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ with e | e <;>
        simp [digits, e]
    rw [hd]; omega

/-- Each word is the beginning of a sequence. -/
lemma exists_start {n : ℕ} (w : Fin n → Bool) : ∃ x : C, start n x = w :=
  ⟨fun i => if h : i < n then w ⟨i, h⟩ else false, by funext i; simp [start]⟩

lemma value_lt {n : ℕ} (w : Fin n → Bool) : value w < 2 ^ n := by
  obtain ⟨x, rfl⟩ := exists_start w
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_start_succ, pow_succ]
    have := Bool.toNat_le (x n)
    omega

/-- The first `n` digits of `t` are `w` exactly if `t` lies in `[m/2ⁿ, (m+1)/2ⁿ)`. -/
lemma preimage_cyl {n : ℕ} (w : Fin n → Bool) :
    digits ⁻¹' cyl w =
      (Subtype.val : I → ℝ) ⁻¹' Ico ((value w : ℝ) / 2 ^ n) ((value w + 1 : ℝ) / 2 ^ n) := by
  ext t
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : digits t ∈ cyl w ↔ ⌊(2 : ℝ) ^ n * t⌋₊ = value w := by
    rw [mem_cyl, ← value_digits]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    obtain ⟨x, rfl⟩ := exists_start w
    exact value_injective _ _ h
  rw [mem_preimage, h1, Nat.floor_eq_iff (mul_nonneg h0.le t.2.1), mem_preimage, mem_Ico,
    div_le_iff₀ h0, lt_div_iff₀ h0, mul_comm]

/-- The inverse images of all events are Borel sets. -/
lemma measurable_digits : Measurable digits := by
  refine measurable_generateFrom ?_
  rintro _ ⟨n, w, rfl⟩
  rw [preimage_cyl]
  exact measurable_subtypeVal measurableSet_Ico

attribute [local instance] Measure.Subtype.measureSpace

/-- The probability of endless tossing: `P(A)` is the Lebesgue measure of `d⁻¹(A)`. -/
noncomputable def toss : Measure C := (volume : Measure I).map digits

lemma toss_apply {A : Set C} (hA : MeasurableSet A) : toss A = volume (digits ⁻¹' A) :=
  Measure.map_apply measurable_digits hA

instance : IsProbabilityMeasure toss := ⟨by
  rw [toss_apply MeasurableSet.univ, preimage_univ, Measure.Subtype.volume_univ
    measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
  simp⟩

/-- Step 3. -/
lemma toss_cyl {n : ℕ} (w : Fin n → Bool) : toss (cyl w) = 2⁻¹ ^ n := by
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have hsub : Ico ((value w : ℝ) / 2 ^ n) ((value w + 1 : ℝ) / 2 ^ n) ⊆ Ico (0 : ℝ) 1 := by
    refine Ico_subset_Ico (by positivity) ((div_le_one h0).2 ?_)
    exact_mod_cast value_lt w
  rw [toss_apply (measurableSet_cyl w), preimage_cyl,
    volume_preimage_coe measurableSet_Ico.nullMeasurableSet measurableSet_Ico,
    inter_eq_left.2 hsub, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div,
    ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_pow (by norm_num), ENNReal.inv_pow]
  simp

/-- The first half of Step 4: `τ_k(A)` is an event for each event `A`. -/
lemma measurable_flip (k : ℕ) : Measurable (flip k) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨n, w, rfl⟩
  rw [← image_flip]
  rcases lt_or_ge k n with h | h
  · rw [flip_cyl w ⟨k, h⟩]; exact measurableSet_cyl _
  · rw [flip_cyl_of_le w h]; exact measurableSet_cyl _

/-- Step 4. The probability `toss` does not change if one toss is turned over. -/
lemma toss_invariant : Invariant toss := by
  refine ⟨inferInstance, fun k A hA => ?_⟩
  -- the probability `A ↦ P(τ_k(A))`
  have happ : ∀ B, MeasurableSet B → toss.map (flip k) B = toss (flip k '' B) := fun B hB => by
    rw [Measure.map_apply (measurable_flip k) hB, image_flip]
  have : IsProbabilityMeasure (toss.map (flip k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_flip k).aemeasurable).2 inferInstance
  have heq : toss.map (flip k) = toss := eq_of_agree fun n w => by
    rw [happ _ (measurableSet_cyl w)]
    rcases lt_or_ge k n with h | h
    · rw [flip_cyl w ⟨k, h⟩, toss_cyl, toss_cyl]
    · rw [flip_cyl_of_le w h]
  rw [← happ A hA, heq]

/-- A single sequence is the intersection of the sets of its beginnings. -/
lemma singleton_eq (x : C) : {x} = ⋂ n, cyl (start n x) := by
  ext y
  simp only [mem_singleton_iff, mem_iInter]
  exact ⟨fun h n => h ▸ mem_cyl.2 rfl, fun h => funext fun i => h (i + 1) ⟨i, by omega⟩⟩

instance : MeasurableSingletonClass C := ⟨fun x => by
  rw [singleton_eq]; exact MeasurableSet.iInter fun n => measurableSet_cyl _⟩

/-- Step 5 for one sequence. -/
lemma toss_singleton (x : C) : toss {x} = 0 := by
  have h : ∀ n : ℕ, toss {x} ≤ 2⁻¹ ^ n := fun n => by
    rw [← toss_cyl (start n x), singleton_eq]
    exact measure_mono (iInter_subset _ n)
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) h)
    bot_le

/-- Step 5. Every countable set is an event of probability zero. -/
lemma toss_countable {S : Set C} (hS : S.Countable) : MeasurableSet S ∧ toss S = 0 := by
  rw [← biUnion_of_singleton S]
  exact ⟨MeasurableSet.biUnion hS fun x _ => measurableSet_singleton x,
    (measure_biUnion_null_iff hS).2 fun x _ => toss_singleton x⟩

/-- Certifies `prob.chance.endless.proof`: there is exactly one invariant probability on the events
of endless tossing, a word of length `n` has the chance `2⁻ⁿ`, and each countable set, in particular
each single sequence, is an event of probability zero. -/
theorem endless :
    ∃ P : Measure C, (Invariant P ∧ ∀ Q : Measure C, Invariant Q → Q = P) ∧
      (∀ (n : ℕ) (w : Fin n → Bool), P (cyl w) = 2⁻¹ ^ n) ∧
      (∀ S : Set C, S.Countable → MeasurableSet S ∧ P S = 0) ∧ ∀ x : C, P {x} = 0 := by
  refine ⟨toss, ⟨toss_invariant, fun Q hQ => ?_⟩, fun n w => toss_cyl w,
    fun S hS => toss_countable hS, toss_singleton⟩
  have := hQ.1
  exact eq_of_agree fun n w => by rw [words_of_one_length hQ, toss_cyl]

/-! ### Something of chance zero happens -/

/-- The refuted claim, for the space `Ω` with the probability `P`: the outcomes of probability zero
lie in one event of probability zero. -/
def ZeroClaim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∃ A : Set Ω, MeasurableSet A ∧ {ω | P {ω} = 0} ⊆ A ∧ P A = 0

/-- A countable part of the set of outcomes of probability zero has probability zero: its chance is
a sum of countably many zeros. -/
lemma countable_part {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) {S : Set Ω} (hS : S.Countable) (hN : S ⊆ {ω | P {ω} = 0}) :
    MeasurableSet S ∧ P S = 0 := by
  have := hS.to_subtype
  have hU : S = ⋃ x : S, {(x : Ω)} := by ext; simp
  have hM : MeasurableSet S := by
    rw [hU]; exact MeasurableSet.iUnion fun x => measurableSet_singleton _
  refine ⟨hM, ?_⟩
  rw [hU, measure_iUnion (fun x y hxy => by
      simpa [Subtype.ext_iff] using hxy) fun x => measurableSet_singleton _]
  exact tsum_eq_zero_iff.2 fun x => hN x.2

/-- The argument with the sum shows once more that there are uncountably many sequences. -/
lemma not_countable : ¬ (univ : Set C).Countable := fun h => by
  have := (countable_part toss h fun x _ => toss_singleton x).2
  simp at this

/-- Certifies `prob.chance.false-zero.witness`: for endless tossing every outcome has probability
zero, and the only event that contains them all is the whole space, with probability one; so the
claim is false. It holds for each countable space, and for each countable part of the set of
outcomes of probability zero. The space of sequences is not countable. -/
theorem false_zero :
    ({x : C | toss {x} = 0} = univ ∧
      ∀ A : Set C, MeasurableSet A → {x : C | toss {x} = 0} ⊆ A → A = univ ∧ toss A = 1) ∧
    (¬ ∀ (Ω : Type) [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Measure Ω)
      [IsProbabilityMeasure P], ZeroClaim P) ∧
    (∀ (Ω : Type*) [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (P : Measure Ω) [IsProbabilityMeasure P], ZeroClaim P) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (S : Set Ω), S.Countable → S ⊆ {ω | P {ω} = 0} →
        MeasurableSet S ∧ P S = 0) ∧
    ¬ (univ : Set C).Countable := by
  have hN : {x : C | toss {x} = 0} = univ := eq_univ_of_forall toss_singleton
  have hA : ∀ A : Set C, {x : C | toss {x} = 0} ⊆ A → A = univ ∧ toss A = 1 := fun A h => by
    rw [hN, univ_subset_iff] at h
    exact ⟨h, h ▸ measure_univ⟩
  refine ⟨⟨hN, fun A _ h => hA A h⟩, fun h => ?_, ?_, ?_, not_countable⟩
  · obtain ⟨A, _, hsub, h0⟩ := h C toss
    rw [(hA A hsub).2] at h0
    exact one_ne_zero h0
  · intro Ω _ _ _ P _
    obtain ⟨hM, h0⟩ := countable_part P (to_countable {ω | P {ω} = 0}) subset_rfl
    exact ⟨_, hM, subset_rfl, h0⟩
  · intro Ω _ _ P _ S hS hsub
    exact countable_part P hS hsub

end Arche.Lessons.Next.N12Chance.Endless
