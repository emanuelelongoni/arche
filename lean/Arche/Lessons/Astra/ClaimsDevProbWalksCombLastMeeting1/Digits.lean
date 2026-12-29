import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Digits
noncomputable section
open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared

theorem bp : 0 < base := by decide
theorem bpow : base = 2^80 := by decide

variable {l p q c j i : ℕ}

lemma div_digit (p i : ℕ) : digit p i = p / base^i % base := by
  rw [digit,Nat.shiftRight_eq_div_pow,mul_comm i,pow_mul,bpow]

@[simp] lemma zero_digit (i : ℕ) : digit 0 i = 0 := by simp [div_digit]
@[simp] lemma digit_zero (p : ℕ) : digit p 0 = p % base := by simp [div_digit]
lemma digit_succ (p i : ℕ) : digit p (i+1) = digit (p/base) i := by
  rw [div_digit,div_digit,Nat.div_div_eq_div_mul,pow_succ']

lemma add {p q : ℕ} (h : ∀ i, digit p i + digit q i < base) (i : ℕ) :
    digit (p+q) i = digit p i + digit q i := by
  induction i generalizing p q with
  | zero =>
    have e := h 0
    simp only [digit_zero] at e ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := h 0
    simp only [digit_zero] at e
    rw [digit_succ,Nat.add_div bp,ite_eq_right (not_le.mpr e),add_zero,digit_succ,digit_succ]
    exact ih fun j => by simpa only [digit_succ] using h (j+1)

lemma times (h : ∀ i, digit p i * c < base) (i : ℕ) :
    digit (p*c) i = digit p i * c := by
  induction i generalizing p with
  | zero =>
    have a := h 0
    simp only [digit_zero] at a ⊢
    rw [← Nat.mod_mul_mod, Nat.mod_eq_of_lt a]
  | succ i ih =>
    have a := h 0
    rw [digit_zero] at a
    have e : p*c / base = (p/base)*c := by
      conv_lhs => arg 1; lhs; rw [← Nat.div_add_mod p base]
      rw [add_mul,mul_assoc,Nat.mul_add_div bp,Nat.div_eq_of_lt a,add_zero]
    rw [digit_succ,e,digit_succ]
    exact ih fun j => by simpa only [digit_succ] using h (j+1)

lemma up (p i : ℕ) : digit (p <<< 80) i = if i = 0 then 0 else digit p (i-1) := by
  rw [Nat.shiftLeft_eq,← bpow]
  cases i with
  | zero => simp
  | succ i => rw [digit_succ,Nat.mul_div_cancel _ bp]; simp

lemma down (p i : ℕ) : digit (p >>> 80) i = digit p (i+1) := by
  rw [Nat.shiftRight_eq_div_pow,← bpow,digit_succ]

lemma and (p q i : ℕ) : digit (p &&& q) i = digit p i &&& digit q i := by
  simp only [digit,bpow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

lemma cut (p i a b : ℕ) (h : a+b ≤ 80) :
    digit (p >>> a) i % 2^b = digit p i / 2^a % 2^b := by
  rw [digit,digit,← Nat.shiftRight_add,add_comm a,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ a,
    Nat.mod_mod_of_dvd _ (bpow ▸ Nat.pow_dvd_pow 2 (show b ≤ 80 by omega) : 2^b ∣ base),
    ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (_ % base),← pow_add,
    Nat.mod_mod_of_dvd _ (bpow ▸ Nat.pow_dvd_pow 2 h : 2^(a+b) ∣ base)]

lemma small (h : c < base) (i : ℕ) : digit c i = if i = 0 then c else 0 := by
  cases i <;> simp [digit_succ,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

lemma single (j i : ℕ) : digit (start j) i = if i = j then unit else 0 := by
  induction j generalizing i with
  | zero => simpa [start] using small (show unit < base by decide) i
  | succ j ih =>
    have e : start (j+1) = start j <<< 80 := by simp [start,Nat.succ_mul,Nat.shiftLeft_eq,pow_add,mul_assoc]
    rw [e,up,ih]
    split_ifs <;> first | rfl | omega

def repunit : ℕ → ℕ
  | 0 => 0
  | n+1 => base * repunit n + 1

lemma spread (l : ℕ) : ones l = repunit l := by
  have E (n : ℕ) : repunit n * (base-1) + 1 = base^n := by
    induction n with
    | zero => simp [repunit]
    | succ n ih =>
      rw [repunit,add_mul,mul_assoc,one_mul,add_assoc,Nat.sub_add_cancel bp,pow_succ',
        ← ih,mul_add,mul_one]
  rw [ones,Nat.shiftLeft_eq,one_mul,mul_comm l,pow_mul,← bpow,← E l,
      Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1)]

lemma ones_digit (l i : ℕ) : digit (ones l) i = if i < l then 1 else 0 := by
  rw [spread]
  induction l generalizing i with
  | zero => simp [repunit]
  | succ l ih =>
    have e : repunit (l+1) = base * repunit l + 1 := rfl
    rw [e]
    cases i with
    | zero => rw [digit_zero,Nat.mul_add_mod]; simp [base]
    | succ i =>
      rw [digit_succ,Nat.mul_add_div bp,Nat.div_eq_of_lt (by decide : 1 < base),add_zero,ih]
      simp

def Good (l p : ℕ) : Prop := ∀ i, digit p i ≤ unit ∧ (l ≤ i → digit p i = 0)

lemma good_start (h : j < l) : Good l (start j) := by
  intro i
  rw [single]
  split <;> omega

/-- The extra contribution at zero is the fraction of downward steps
retained there. All other sites get just the two neighbouring digits. -/
def incoming (p r i : ℕ) :=
  digit p (i+1) + if i = 0 then digit p 0 * r / Q else digit p (i-1)

lemma retained {r : ℕ} (a : r ≤ Q) (p : ℕ) : digit p 0 * r / Q ≤ digit p 0 :=
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ a)).trans_eq (Nat.mul_div_cancel _ (by decide))

lemma incoming_le {r : ℕ} (a : r ≤ Q) (g : Good l p) (i : ℕ) :
    incoming p r i ≤ 2*unit := by
  unfold incoming
  rw [two_mul]
  apply Nat.add_le_add (g _).1
  split
  · exact (retained a p).trans (g 0).1
  exact (g _).1

lemma step {r : ℕ} (a : r ≤ Q) (g : Good l p) (i : ℕ) :
    digit (Shared.next l r p) i = if i < l then incoming p r i / 2 else 0 := by
  let v := (p <<< 80) + (p >>> 80)
  let c := digit p 0 * r / Q
  have vdig (j : ℕ) : digit v j =
      (if j = 0 then 0 else digit p (j-1)) + digit p (j+1) := by
    unfold v
    rw [add,up,down]
    intro k
    rw [up,down]
    have := (g (k+1)).1
    have := (g (k-1)).1
    unfold unit base at *
    split <;> omega
  have hc : c < base := ((retained a p).trans (g 0).1).trans_lt (by decide)
  have both (j : ℕ) : digit v j + digit c j = incoming p r j := by
    rw [vdig,small hc,incoming]
    unfold c
    split <;> omega
  have combined : digit (v+c) i = incoming p r i := by
    rw [add,both]
    intro k
    rw [both]
    exact (incoming_le a g k).trans_lt (by decide)
  have m : digit (mask l) i = if i < l then 2^40-1 else 0 := by
    rw [mask,times,ones_digit]
    · split <;> decide
    intro k
    rw [ones_digit]
    split <;> decide
  change digit (((v+(p%base*r/Q)) >>> 1) &&& mask l) i = _
  rw [and,m,← digit_zero]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,cut _ _ _ _ (by decide),combined,Nat.mod_eq_of_lt]
    · rfl
    have u := incoming_le a g i
    unfold unit at u
    norm_num
    omega
  simp

lemma good_next {r : ℕ} (a : r ≤ Q) (g : Good l p) : Good l (Shared.next l r p) := by
  intro i
  rw [step a g]
  have := incoming_le a g i
  split <;> omega

lemma part_digit (g : Good l p) (hi : i < 26) (j : ℕ) :
    digit (part l p i) j = digit p j * (digit p j / 2^(i+14) % 2) * 2^i := by
  let z := (p >>> (i+14)) &&& ones l
  let m := z * 1099511627775
  have zd (k : ℕ) : digit z k = digit p k / 2^(i+14) % 2 := by
    rw [show z = _ from rfl, and,ones_digit]
    split
    · rw [Nat.and_one_is_mod]
      exact cut p k (i+14) 1 (by omega)
    · rename_i h
      simp [(g _).2 (le_of_not_gt h)]
  have md (k : ℕ) : digit (p &&& m) k = digit p k * (digit p k / 2^(i+14) % 2) := by
    rw [and,show m = _ from rfl,times,zd]
    · have h := (g k).1
      rcases Nat.mod_two_eq_zero_or_one (digit p k / 2^(i+14)) with u|u
      · simp [u]
      · rw [u,mul_one,one_mul]
        exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 40) (h.trans_lt (by decide))
    intro t
    rw [zd]
    unfold base
    omega
  change digit ((p &&& m) <<< i) j = _
  rw [Nat.shiftLeft_eq,times,md]
  intro k
  rw [md]
  have b : digit p k * (digit p k / 2^(i+14) % 2) ≤ unit :=
    (mul_le_of_le_one_right (Nat.zero_le _) (by omega)).trans (g _).1
  exact (Nat.mul_le_mul b (Nat.pow_le_pow_right (by decide) hi.le)).trans_lt (by decide)

def subtotal (l p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal l p i + part l p i

lemma score_sum (l p : ℕ) : score l p = p + subtotal l p 26 := by rfl

lemma subdigit (g : Good l p) (hi : i ≤ 26) (j : ℕ) :
    digit (subtotal l p i) j = digit p j * (digit p j / 16384 % 2^i) := by
  induction i generalizing j with
  | zero => simp [subtotal,Nat.mod_one]
  | succ i ih =>
    have eq (k : ℕ) : digit (subtotal l p i) k + digit (part l p i) k =
        digit p k * (digit p k / 16384 % 2^(i+1)) := by
      rw [ih (by omega),part_digit g hi,Nat.mod_pow_succ,Nat.div_div_eq_div_mul,
          pow_add 2 i 14,mul_comm (2^i) (2^14), show (2:ℕ)^14 = 16384 by decide]
      ring
    rw [subtotal,add,eq]
    intro k
    rw [eq]
    exact (Nat.mul_le_mul (g k).1 ((Nat.mod_lt _ (by positivity)).le.trans
      (Nat.pow_le_pow_right (by decide) hi))).trans_lt (by decide)

def approx (a : ℕ) := a * (1+a/16384)
def budget : ℕ := 2^65

lemma approx_small {a : ℕ} (h : a ≤ unit) : approx a ≤ budget :=
  (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.div_le_div_right h) 1)).trans (by decide)

lemma score_digit (g : Good l p) (j : ℕ) : digit (score l p) j = approx (digit p j) := by
  have eq (k : ℕ) : digit p k + digit (subtotal l p 26) k = approx (digit p k) := by
    rw [subdigit g le_rfl, Nat.mod_eq_of_lt ((Nat.div_le_div_right (g k).1).trans_lt
      (by decide : unit / 16384 < 2^26)),approx,mul_add,mul_one]
  rw [score_sum,add,eq]
  intro k
  rw [eq]
  exact (approx_small (g k).1).trans_lt (by decide)

open Finset

def state (l r j n : ℕ) := (Shared.next l r)^[n] (start j)

lemma table_succ (l r j n : ℕ) : table l r j (n+1) =
    table l r j n + score l (state l r j n) := by
  suffices ∀ p s, run l r (n+1) p s = run l r n p s +
      score l ((Shared.next l r)^[n] p) from this _ _
  induction n with
  | zero => intro p s; rfl
  | succ n ih =>
    intro p s
    conv_lhs => rw [run, ih]
    conv_rhs => rw [run,Function.iterate_succ_apply]

variable {r n : ℕ}

lemma state_good (a : r ≤ Q) (h : j < l) (n : ℕ) : Good l (state l r j n) := by
  induction n with
  | zero => exact good_start h
  | succ n ih =>
    rw [state, Function.iterate_succ_apply']
    exact good_next a ih

lemma table_digit (a : r ≤ Q) (h : j < l) (t : n ≤ 10001) (i : ℕ) :
    digit (table l r j n) i = ∑ m ∈ range n, approx (digit (state l r j m) i) := by
  induction n generalizing i with
  | zero => simp [table,run]
  | succ n ih =>
    have e (k : ℕ) : digit (table l r j n) k + digit (score l (state l r j n)) k =
        ∑ m ∈ range (n+1), approx (digit (state l r j m) k) := by
      rw [ih (by omega),score_digit (state_good a h n),sum_range_succ]
    rw [table_succ,add,e]
    intro k
    rw [e]
    calc
      _ ≤ ∑ _m ∈ range (n+1), budget :=
        sum_le_sum fun m _ => approx_small (state_good a h m k).1
      _ = (n+1)*budget := by simp
      _ < base := (Nat.mul_le_mul_right _ t).trans_lt (by decide)

lemma guard (a : r ≤ Q) (h : j < l) (t : n ≤ 10001)
    (b : table l r j n >>> ((l-1)*80) = 0) {m : ℕ} (hm : m < n) :
    digit (state l r j m) (l-1) = 0 := by
  have zero : digit (table l r j n) (l-1) = 0 := by rw [digit,b]; rfl
  rw [table_digit a h t] at zero
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero m (mem_range.mpr hm)
  unfold approx at e
  exact (Nat.mul_eq_zero.mp e).resolve_right (by omega)

lemma bill_sum (s : ℕ) (d : ℕ → ℕ) (l : ℕ) :
    bill s d l = ∑ i ∈ range l, digit s i / d i := by
  induction l with
  | zero => simp [bill]
  | succ l ih => rw [bill,sum_range_succ,ih]

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Digits
