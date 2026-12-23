import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Counting with words

A word of length `m` over an alphabet of `b` letters is a number below `b ^ m`; the next word is
found by a pass with a carry. The sum of the digits is a counter up to `m (b - 1)`.
-/

namespace Arche.Lessons.Complexity.Machine

section words
variable {D : Type} {b : ℕ} (e : D ≃ Fin (b + 1)) {m : ℕ}

/-- The largest letter. -/
def Top (d : D) : Prop := (e d).val = b

/-- The next letter, and after the largest one the first. -/
def suc (d : D) : D := e.symm (if h : (e d).val < b then ⟨(e d).val + 1, by omega⟩ else 0)

lemma suc_of_not_top {d : D} (h : ¬ Top e d) : (e (suc e d)).val = (e d).val + 1 := by
  have : (e d).val < b := by have := (e d).isLt; unfold Top at h; omega
  simp [suc, this]

lemma suc_of_top {d : D} (h : Top e d) : (e (suc e d)).val = 0 := by
  unfold Top at h
  simp [suc, h]

/-- All letters before the place `i` are the largest ones. -/
def Carry (v : Fin m → D) (i : ℕ) : Prop := ∀ j : Fin m, j.val < i → Top e (v j)

def zeroWord : Fin m → D := fun _ => e.symm 0

open Classical in
noncomputable def nextWord (v : Fin m → D) : Fin m → D :=
  fun i => if Carry e v i then suc e (v i) else v i

open Classical in
noncomputable def bumpWord (v : Fin m → D) : Fin m → D :=
  fun i => if Carry e v i ∧ ¬ Top e (v i) then suc e (v i) else v i

def val (v : Fin m → D) : ℕ := ∑ i, (e (v i)).val * (b + 1) ^ i.val

def level (v : Fin m → D) : ℕ := ∑ i, (e (v i)).val

lemma carry_castSucc (v : Fin (m + 1) → D) (i : Fin m) :
    Carry e (fun j => v j.castSucc) i ↔ Carry e v i.castSucc := by
  constructor
  · intro h j hj
    exact h ⟨j, lt_trans hj i.isLt⟩ hj
  · exact fun h j hj => h j.castSucc hj

lemma carry_last (v : Fin (m + 1) → D) :
    Carry e (fun j => v j.castSucc) m ↔ Carry e v (Fin.last m) := by
  constructor
  · intro h j hj
    exact h ⟨j, hj⟩ hj
  · exact fun h j hj => h j.castSucc hj

lemma carry_succ (v : Fin m → D) (i : Fin m) :
    Carry e v (i + 1) ↔ Carry e v i ∧ Top e (v i) := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, k⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l | l
    · exact h j l
    · rwa [Fin.ext l]

lemma carry_all (v : Fin (m + 1) → D) :
    Carry e v (m + 1) ↔ Carry e (fun j => v j.castSucc) m ∧ Top e (v (Fin.last m)) := by
  rw [carry_last]
  exact carry_succ e v (Fin.last m)

open Classical in
lemma val_next (v : Fin m → D) :
    val e (nextWord e v) + (if Carry e v m then (b + 1) ^ m else 0) = val e v + 1 := by
  induction m with
  | zero => simp [val, Carry]
  | succ m ih =>
    have := ih fun j => v j.castSucc
    have r : (fun j : Fin m => nextWord e v j.castSucc) = nextWord e fun j => v j.castSucc := by
      funext j; simp only [nextWord, carry_castSucc]
    unfold val at this ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← r] at this
    rw [show nextWord e v (Fin.last m) = if Carry e (fun j => v j.castSucc) m then
      suc e (v (Fin.last m)) else v (Fin.last m) by simp only [nextWord, carry_last]]
    simp only [carry_all]
    by_cases h : Carry e (fun j => v j.castSucc) m
    · simp only [h, ite_true, true_and] at this ⊢
      by_cases k : Top e (v (Fin.last m))
      · rw [suc_of_top e k, ite_eq_left k]
        unfold Top at k
        rw [k, pow_succ]
        linarith
      · rw [suc_of_not_top e k, ite_eq_right k]
        linarith
    · simp only [h, ite_false, false_and] at this ⊢
      linarith

lemma val_lt (v : Fin m → D) : val e v < (b + 1) ^ m := by
  induction m with
  | zero => simp [val]
  | succ m ih =>
    have := ih fun j => v j.castSucc
    unfold val at this ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have l : (e (v (Fin.last m))).val * (b + 1) ^ m ≤ b * (b + 1) ^ m :=
      Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]
    linarith

lemma val_injective : Function.Injective (val e : (Fin m → D) → ℕ) := by
  induction m with
  | zero => intro u v _; exact Subsingleton.elim _ _
  | succ m ih =>
    intro u v h
    have hu := val_lt e fun j => u j.castSucc
    have hv := val_lt e fun j => v j.castSucc
    unfold val at h hu hv
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have q := congrArg (· / (b + 1) ^ m) h
    have r := congrArg (· % (b + 1) ^ m) h
    simp only [Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.succ_pos b)), Nat.div_eq_of_lt hu,
      Nat.div_eq_of_lt hv, zero_add] at q
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at r
    have w := ih r
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact e.injective (Fin.ext q)
    · exact congrFun w j

lemma val_zero : val e (zeroWord e : Fin m → D) = 0 := by simp [val, zeroWord]

include e in
lemma card_words [Fintype D] : Fintype.card (Fin m → D) = (b + 1) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr e, Fintype.card_fin]

/-- The numbers below `(b + 1) ^ m` are the values of the words. -/
lemma exists_val [Finite D] {n : ℕ} (h : n < (b + 1) ^ m) : ∃ v : Fin m → D, val e v = n := by
  have := Fintype.ofFinite D
  have inj : Function.Injective fun v : Fin m → D => (⟨val e v, val_lt e v⟩ : Fin ((b + 1) ^ m)) :=
    fun u v h => val_injective e (congrArg Fin.val h)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by rw [card_words e, Fintype.card_fin]⟩
  obtain ⟨v, hv⟩ := bij.2 ⟨n, h⟩
  exact ⟨v, congrArg Fin.val hv⟩

lemma val_next_of_not {v : Fin m → D} (h : ¬ Carry e v m) : val e (nextWord e v) = val e v + 1 := by
  have := val_next e v
  rwa [ite_eq_right h, add_zero] at this

lemma carry_iff (v : Fin m → D) : Carry e v m ↔ val e v + 1 = (b + 1) ^ m := by
  have := val_next e v
  have l := val_lt e (nextWord e v)
  constructor
  · intro h
    rw [ite_eq_left h] at this
    have := val_lt e v
    omega
  · intro h
    by_contra k
    rw [ite_eq_right k] at this
    omega

lemma next_of_carry {v : Fin m → D} (h : Carry e v m) : nextWord e v = zeroWord e := by
  apply val_injective e
  have := val_next e v
  rw [ite_eq_left h, ← (carry_iff e v).mp h] at this
  rw [val_zero]
  omega

lemma level_zero : level e (zeroWord e : Fin m → D) = 0 := by simp [level, zeroWord]

open Classical in
lemma level_bump (v : Fin m → D) :
    level e (bumpWord e v) = level e v + (if Carry e v m then 0 else 1) := by
  induction m with
  | zero => simp [level, Carry]
  | succ m ih =>
    have := ih fun j => v j.castSucc
    have r : (fun j : Fin m => bumpWord e v j.castSucc) = bumpWord e fun j => v j.castSucc := by
      funext j; simp only [bumpWord, carry_castSucc]
    unfold level at this ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [← r] at this
    rw [show bumpWord e v (Fin.last m) = if Carry e (fun j => v j.castSucc) m ∧
      ¬ Top e (v (Fin.last m)) then suc e (v (Fin.last m)) else v (Fin.last m) by
        simp only [bumpWord, carry_last]]
    simp only [carry_all]
    by_cases h : Carry e (fun j => v j.castSucc) m
    · simp only [h, ite_true, true_and] at this ⊢
      by_cases k : Top e (v (Fin.last m))
      · simp only [k, not_true, ite_true, ite_false]; omega
      · simp only [k, not_false_eq_true, ite_true, ite_false]; rw [suc_of_not_top e k]; omega
    · simp only [h, ite_false, false_and] at this ⊢
      omega

lemma level_full (v : Fin m → D) : Carry e v m ↔ level e v = m * b := by
  have le : ∀ i ∈ Finset.univ, (e (v i)).val ≤ b := fun i _ => by omega
  have s : ∑ _i : Fin m, b = m * b := by simp
  rw [level, ← s, Finset.sum_eq_sum_iff_of_le le]
  exact ⟨fun h i _ => h i i.isLt, fun h i _ => h i (Finset.mem_univ _)⟩

lemma words_le : (b + 1) ^ m ≤ 2 ^ (m * b) := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self m

end words

/-- The binary digits of `n + 1`. -/
lemma testBit_add_one (n i : ℕ) :
    (n + 1).testBit i = (n.testBit i ^^ decide (∀ j < i, n.testBit j = true)) := by
  induction i generalizing n with
  | zero =>
    simp only [Nat.testBit_zero, Nat.not_lt_zero, false_imp_iff, implies_true, decide_true]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show (n + 1) / 2 = n / 2 by omega]
      have : ¬ ∀ j < i + 1, n.testBit j = true := fun k => by
        have := k 0 (by omega); simp [Nat.testBit_zero, h] at this
      rw [decide_eq_false this, Bool.xor_false]
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega, ih]
      congr 1
      rw [decide_eq_decide]
      constructor
      · intro k j hj
        cases j with
        | zero => simp [Nat.testBit_zero, h]
        | succ j => rw [Nat.testBit_succ]; exact k j (by omega)
      · intro k j hj
        rw [← Nat.testBit_succ]; exact k (j + 1) (by omega)

/-- The number with given binary digits. -/
def bits {m : ℕ} (u : Fin m → Bool) : ℕ := Nat.ofBits u

lemma eq_bits {m n : ℕ} (u : Fin m → Bool) (h : n < 2 ^ m) :
    n = bits u ↔ ∀ i : Fin m, n.testBit i = u i := by
  constructor
  · rintro rfl i
    simp [bits, Nat.testBit_ofBits_lt]
  · intro k
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · rw [k ⟨i, hi⟩, bits, Nat.testBit_ofBits_lt _ _ hi]
    · rw [bits, Nat.testBit_ofBits_ge _ _ (by omega)]
      exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

lemma bits_lt {m : ℕ} (u : Fin m → Bool) : bits u < 2 ^ m := Nat.ofBits_lt_two_pow _

end Arche.Lessons.Complexity.Machine
