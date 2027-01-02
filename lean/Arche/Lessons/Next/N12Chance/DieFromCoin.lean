import Arche.Lessons.Next.N12Chance.OneCoin

/-!
# A die made of coins

The index `j : Fin 8` stands for the number `j + 1` of the problem, and heads is `true`. So `6` and
`7` stand for the results `7` and `8`, after which one begins again.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chance.DieFromCoin
open Finset Waiting OneCoin
open scoped ENNReal

/-! ## Part (a) -/

/-- The same tosses with the answer `g a` instead of `a`. -/
def rename {α β : Type} (g : α → β) : Proc α → Proc β
  | .done a => .done (g a)
  | .toss next => .toss fun x => rename g (next x)

theorem rename_depth {α β : Type} (g : α → β) (t : Proc α) : (rename g t).depth = t.depth := by
  induction t with
  | done a => rfl
  | toss next ih => simp only [rename, Proc.depth, ih]

theorem rename_chance {α β : Type} (g : α → β) (B : Set β) (t : Proc α) :
    (rename g t).chance B = t.chance (g ⁻¹' B) := by
  induction t with
  | done a =>
    by_cases h : g a ∈ B <;> simp [rename, Proc.chance, h]
  | toss next ih => simp only [rename, Proc.chance, ih]

/-- Step 1. The answer is yes if the number is the first one. -/
theorem no_bound (n : ℕ) (t : Proc (Fin 6)) (ht : t.depth ≤ n) : t.chance {0} ≠ 1 / 6 := by
  intro h
  obtain ⟨a, ha⟩ := (bounded n (rename (fun i => decide (i = 0)) t) (by rwa [rename_depth])).1
  have pre : (fun i : Fin 6 => decide (i = 0)) ⁻¹' {true} = {0} := by ext i; simp
  rw [rename_chance, pre, h, div_eq_div_iff (by norm_num) (by positivity), one_mul] at ha
  have : 3 * (2 * a) = 2 ^ n := by
    have : (2 : ℝ) ^ n = a * 6 := ha
    have : 2 ^ n = a * 6 := by exact_mod_cast this
    omega
  exact three_not_dvd n _ this

/-! ## The attempts as words -/

/-- The number given by three tosses. -/
def num (x y z : Bool) : Fin 8 :=
  ⟨4 * (!x).toNat + 2 * (!y).toNat + (!z).toNat, by cases x <;> cases y <;> cases z <;> decide⟩

/-- The three tosses that give a number. -/
def bits (j : Fin 8) : Bool × Bool × Bool :=
  (decide (j.val < 4), decide (j.val % 4 < 2), decide (j.val % 2 < 1))

theorem num_bits (j : Fin 8) : num (bits j).1 (bits j).2.1 (bits j).2.2 = j := by
  revert j; decide

theorem bits_num (x y z : Bool) : bits (num x y z) = (x, y, z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- The failed result that is counted as the toss `c`: `7` is heads and `8` is tails. -/
def fail (c : Bool) : Fin 8 := if c then 6 else 7

theorem fail_iff (j : Fin 8) : 6 ≤ j ↔ ∃ c, j = fail c := by revert j; decide

/-- Procedure (b): `GivesB m w j` says that the tosses `w` lead to the attempt `m + 1` and that it
has the result `j`. All attempts before it failed. -/
inductive GivesB : ℕ → List Bool → Fin 8 → Prop
  | first (x y z : Bool) : GivesB 0 [x, y, z] (num x y z)
  | next (m : ℕ) (w : List Bool) (j : Fin 8) (x y z : Bool) :
      GivesB m w j → 6 ≤ j → GivesB (m + 1) (w ++ [x, y, z]) (num x y z)

/-- Procedure (c): a failed result is kept as the first toss of the next attempt. -/
inductive GivesC : ℕ → List Bool → Fin 8 → Prop
  | first (x y z : Bool) : GivesC 0 [x, y, z] (num x y z)
  | next (m : ℕ) (w : List Bool) (c y z : Bool) :
      GivesC m w (fail c) → GivesC (m + 1) (w ++ [y, z]) (num c y z)

/-- The tosses of (b), with the failed results in `l`, the last one first. -/
def wordB : List Bool → Fin 8 → List Bool
  | [], j => [(bits j).1, (bits j).2.1, (bits j).2.2]
  | c :: l, j => wordB l (fail c) ++ [(bits j).1, (bits j).2.1, (bits j).2.2]

/-- The tosses of (c) for the result `j` in the attempt `m + 1`. -/
def wordC : ℕ → Fin 8 → List Bool
  | 0, j => [(bits j).1, (bits j).2.1, (bits j).2.2]
  | m + 1, j => wordC m (fail (bits j).1) ++ [(bits j).2.1, (bits j).2.2]

theorem givesB_iff (m : ℕ) (w : List Bool) (j : Fin 8) :
    GivesB m w j ↔ ∃ l : List Bool, l.length = m ∧ w = wordB l j := by
  constructor
  · intro h
    induction h with
    | first x y z => exact ⟨[], rfl, by simp [wordB, bits_num]⟩
    | next m w j x y z _ bad ih =>
      obtain ⟨l, rfl, rfl⟩ := ih
      obtain ⟨c, rfl⟩ := (fail_iff j).mp bad
      exact ⟨c :: l, rfl, by simp [wordB, bits_num]⟩
  · rintro ⟨l, rfl, rfl⟩
    induction l generalizing j with
    | nil => simpa [wordB, num_bits] using GivesB.first (bits j).1 (bits j).2.1 (bits j).2.2
    | cons c l ih =>
      simpa [wordB, num_bits] using GivesB.next _ _ _ (bits j).1 (bits j).2.1 (bits j).2.2
        (ih (fail c)) ((fail_iff _).mpr ⟨c, rfl⟩)

/-- For each attempt and each of the eight results there is exactly one word: whatever the attempt
before it was, `7` and `8` were equally likely in it, and so are the eight results now. -/
theorem givesC_iff (m : ℕ) (w : List Bool) (j : Fin 8) : GivesC m w j ↔ w = wordC m j := by
  constructor
  · intro h
    induction h with
    | first x y z => simp [wordC, bits_num]
    | next m w c y z _ ih => simp [wordC, bits_num, ih]
  · rintro rfl
    induction m generalizing j with
    | zero => simpa [wordC, num_bits] using GivesC.first (bits j).1 (bits j).2.1 (bits j).2.2
    | succ m ih =>
      simpa [wordC, num_bits] using GivesC.next m _ (bits j).1 (bits j).2.1 (bits j).2.2
        (ih (fail (bits j).1))

theorem wordB_length (l : List Bool) (j : Fin 8) : (wordB l j).length = 3 * (l.length + 1) := by
  induction l generalizing j with
  | nil => rfl
  | cons c l ih => simp only [wordB, List.length_append, ih, List.length_cons, List.length_nil]; ring

theorem wordC_length (m : ℕ) (j : Fin 8) : (wordC m j).length = 3 + 2 * m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp only [wordC, List.length_append, ih, List.length_cons, List.length_nil]; ring

theorem bits_eq {i j : Fin 8} (h : [(bits i).1, (bits i).2.1, (bits i).2.2] =
    [(bits j).1, (bits j).2.1, (bits j).2.2]) : i = j := by
  simp only [List.cons.injEq, and_true] at h
  rw [← num_bits i, ← num_bits j, h.1, h.2.1, h.2.2]

/-- Different ends of (b) have different words. -/
theorem wordB_injective (l l' : List Bool) (i j : Fin 8) (h : wordB l i = wordB l' j) :
    l = l' ∧ i = j := by
  induction l generalizing l' i j with
  | nil =>
    cases l' with
    | nil => exact ⟨rfl, bits_eq h⟩
    | cons c l' =>
      have := congrArg List.length h
      rw [wordB_length, wordB_length] at this
      simp at this
  | cons c l ih =>
    cases l' with
    | nil =>
      have := congrArg List.length h
      rw [wordB_length, wordB_length] at this
      simp at this
    | cons c' l' =>
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      obtain ⟨rfl, e⟩ := ih _ _ _ h1
      have : c = c' := by revert e; cases c <;> cases c' <;> decide
      exact ⟨by rw [this], bits_eq h2⟩

/-! ## The chances -/

/-- The chance of a failed attempt. -/
def q : ℝ≥0∞ := 2⁻¹ ^ 2

theorem geo : ∑' m, q ^ m = 4 / 3 := by
  have : 1 - q = 3 / 4 := by
    rw [q, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness),
      ENNReal.toReal_sub_of_le (pow_le_one₀ (by simp) (by simp)) (by simp)]
    norm_num
  rw [ENNReal.tsum_geometric, this, ENNReal.inv_div (by simp) (by simp)]

/-- The number `i ≤ 6` as one of the eight results. -/
def up (i : Fin 6) : Fin 8 := i.castLE (by norm_num)

/-- What (b) and (c) have in common: the end with the result `i` in the attempt `m + 1` has the
chance `(1/4) ^ m * (1/8)`. -/
def Same {Ω : Type} (w : Ω → ℝ≥0∞) (at' : Ω → ℕ) (res : Ω → Fin 6) : Prop :=
  ∀ g : ℕ → Fin 6 → ℝ≥0∞, ∑' e, w e * g (at' e) (res e) = ∑' m, q ^ m * (2⁻¹ ^ 3 * ∑ i, g m i)

section same
variable {Ω : Type} {w : Ω → ℝ≥0∞} {at' : Ω → ℕ} {res : Ω → Fin 6} (h : Same w at' res)
include h

theorem same_total : ∑' e, w e = 1 := by
  have := h fun _ _ => 1
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
  rw [this, ENNReal.tsum_mul_right, geo, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
  norm_num

theorem same_result (p : Space Ω) (hp : p.w = w) (i : Fin 6) : P p {e | res e = i} = 1 / 6 := by
  have := h fun _ j => if j = i then 1 else 0
  have e : P p {e | res e = i} = ∑' e, w e * if res e = i then 1 else 0 :=
    tsum_congr fun e => by simp [Set.indicator_apply, hp]
  rw [e, this]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [ENNReal.tsum_mul_right, geo, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

/-- The attempt `m + 1` takes place with the chance `1 / 4 ^ m`. -/
theorem same_attempt (p : Space Ω) (hp : p.w = w) (m : ℕ) : P p {e | m ≤ at' e} = q ^ m := by
  have := h fun k _ => if m ≤ k then 1 else 0
  have e : P p {e | m ≤ at' e} = ∑' e, w e * if m ≤ at' e then 1 else 0 :=
    tsum_congr fun e => by simp [Set.indicator_apply, hp]
  have t (k : ℕ) : q ^ k * (2⁻¹ ^ 3 * ∑ _i : Fin 6, if m ≤ k then 1 else 0) =
      if m ≤ k then q ^ k * (2⁻¹ ^ 3 * 6) else 0 := by split <;> simp
  rw [e, this]
  simp_rw [t]
  rw [sum_from (fun k => q ^ k * (2⁻¹ ^ 3 * 6))]
  simp_rw [pow_add, mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geo]
  have : (4 / 3 * (2⁻¹ ^ 3 * 6) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
    norm_num
  rw [this, mul_one]

end same

theorem sameB : Same (fun e : List Bool × Fin 6 => 2⁻¹ ^ (wordB e.1 (up e.2)).length)
    (fun e => e.1.length) Prod.snd := by
  intro g
  simp_rw [wordB_length]
  rw [tsum_prod (f := fun (l : List Bool) i => 2⁻¹ ^ (3 * (l.length + 1)) * g l.length i)]
  have := sum_words (fun _ : Bool => 1) fun m => 2⁻¹ ^ (3 * (m + 1)) * ∑ i, g m i
  simp only [List.map_const', List.prod_replicate, one_pow, one_mul, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at this
  simp_rw [tsum_fintype, ← mul_sum]
  rw [this]
  refine tsum_congr fun m => ?_
  rw [show 3 * (m + 1) = m + (2 * m + 3) by ring, pow_add, pow_add, pow_mul, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, cancel, one_mul, mul_assoc, q]

theorem sameC : Same (fun e : ℕ × Fin 6 => 2⁻¹ ^ (wordC e.1 (up e.2)).length)
    Prod.fst Prod.snd := by
  intro g
  simp_rw [wordC_length]
  rw [tsum_prod (f := fun m i => 2⁻¹ ^ (3 + 2 * m) * g m i)]
  refine tsum_congr fun m => ?_
  rw [tsum_fintype, ← mul_sum, add_comm 3, pow_add, pow_mul, mul_assoc, q]

/-- The ends of (b): the failed results and the number, with the chance of the word of tosses. -/
def endsB : Space (List Bool × Fin 6) := ⟨_, same_total sameB⟩

/-- The ends of (c): the number of failed attempts and the number. -/
def endsC : Space (ℕ × Fin 6) := ⟨_, same_total sameC⟩

/-- Step 2. The mean number of tosses in (b). -/
theorem meanB : mean endsB (fun e => ((wordB e.1 (up e.2)).length : ℝ≥0∞)) = 4 := by
  have attempts : mean endsB (fun e => ((e.1.length + 1 : ℕ) : ℝ≥0∞)) = 4 / 3 := by
    rw [(tail_sum endsB fun e => e.1.length + 1).1, ← geo]
    refine tsum_congr fun m => ?_
    simpa using same_attempt sameB endsB rfl m
  have : mean endsB (fun e => ((wordB e.1 (up e.2)).length : ℝ≥0∞)) =
      3 * mean endsB (fun e => ((e.1.length + 1 : ℕ) : ℝ≥0∞)) := by
    simp_rw [mean, wordB_length]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    push_cast
    ring
  rw [this, attempts, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- Step 3. The first attempt costs three tosses, and each later one costs two. -/
theorem meanC : mean endsC (fun e => ((wordC e.1 (up e.2)).length : ℝ≥0∞)) = 11 / 3 := by
  have later : mean endsC (fun e => (e.1 : ℝ≥0∞)) = q * (4 / 3) := by
    rw [(tail_sum endsC fun e => e.1).1, ← geo, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [same_attempt sameC endsC rfl (m + 1), pow_succ']
  have : mean endsC (fun e => ((wordC e.1 (up e.2)).length : ℝ≥0∞)) =
      3 + 2 * mean endsC (fun e => (e.1 : ℝ≥0∞)) := by
    simp_rw [mean, wordC_length]
    rw [← ENNReal.tsum_mul_left]
    have three : (3 : ℝ≥0∞) = 3 * ∑' e, endsC.w e := by rw [endsC.total, mul_one]
    conv_rhs => rw [three]
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun e => ?_
    push_cast
    ring
  rw [this, later, q, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- `x.prob.chance.die-from-coin.solution`. The words `wordB l (up i)` and `wordC m (up i)` are
exactly the words of tosses after which the procedures (b) and (c) end with the number `i`. -/
theorem die_from_coin :
    -- (a)
    (∀ (n : ℕ) (t : Proc (Fin 6)), t.depth ≤ n → ¬ ∀ i, t.chance {i} = 1 / 6) ∧
    -- (b)
    ((∀ m w i, GivesB m w (up i) ↔ ∃ l : List Bool, l.length = m ∧ w = wordB l (up i)) ∧
      (∀ l l' i j, wordB l i = wordB l' j → l = l' ∧ i = j) ∧
      (∀ e, endsB.w e = 2⁻¹ ^ (wordB e.1 (up e.2)).length) ∧
      (∀ i, P endsB {e | e.2 = i} = 1 / 6) ∧
      mean endsB (fun e => ((wordB e.1 (up e.2)).length : ℝ≥0∞)) = 4) ∧
    -- (c)
    (∀ m w i, GivesC m w (up i) ↔ w = wordC m (up i)) ∧
      (∀ e, endsC.w e = 2⁻¹ ^ (wordC e.1 (up e.2)).length) ∧
      (∀ i, P endsC {e | e.2 = i} = 1 / 6) ∧
      mean endsC (fun e => ((wordC e.1 (up e.2)).length : ℝ≥0∞)) = 11 / 3 :=
  ⟨fun n t ht h => no_bound n t ht (h 0),
    ⟨fun m w i => givesB_iff m w (up i), wordB_injective, fun _ => rfl,
      same_result sameB endsB rfl, meanB⟩,
    fun m w i => givesC_iff m w (up i), fun _ => rfl, same_result sameC endsC rfl, meanC⟩

end Arche.Lessons.Next.N12Chance.DieFromCoin
