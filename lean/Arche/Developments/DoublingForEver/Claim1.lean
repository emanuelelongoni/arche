import Arche.Developments.DoublingForEver.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Filter Finset

namespace Arche.Developments.DoublingForEver

/-!
Certificate for the claim `m1` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"What did we use?".

The numbers are the elements of any field `K` of characteristic `0`, so in particular the real or the
complex numbers. `Method K` is defined in `Basic.lean`.
-/

namespace Method

variable {K : Type*} [Field K]

/-- The rule for the first term, for a series whose rest is known by another name. -/
theorem first_term (M : Method K) {a b : ℕ → K} (ha : a ∈ M.V) (hb : b ∈ M.V) (e : shift a = b) :
    M.m ⟨a, ha⟩ = a 0 + M.m ⟨b, hb⟩ := by
  subst e; exact M.map_eq a ha

/-- The rule for multiples. -/
theorem multiple (M : Method K) {a b : ℕ → K} (c : K) (ha : a ∈ M.V) (hb : b ∈ M.V)
    (e : ∀ n, b n = c * a n) : M.m ⟨b, hb⟩ = c * M.m ⟨a, ha⟩ := by
  have : (⟨b, hb⟩ : M.V) = c • ⟨a, ha⟩ := Subtype.ext (funext e)
  rw [this, map_smul, smul_eq_mul]

/-- The rule for sums. -/
theorem sum (M : Method K) {a b c : ℕ → K} (ha : a ∈ M.V) (hb : b ∈ M.V) (hc : c ∈ M.V)
    (e : ∀ n, c n = a n + b n) : M.m ⟨c, hc⟩ = M.m ⟨a, ha⟩ + M.m ⟨b, hb⟩ := by
  have : (⟨c, hc⟩ : M.V) = ⟨a, ha⟩ + ⟨b, hb⟩ := Subtype.ext (funext e)
  rw [this, map_add]

/-- `1 + z + z² + ⋯` gets `1/(1 - z)`, because without the first term it is `z` times the whole. -/
theorem geometric (M : Method K) {z : K} (hz : z ≠ 1) (h : (fun n => z ^ n) ∈ M.V) :
    M.m ⟨_, h⟩ = 1 / (1 - z) := by
  have h' := (M.shift_mem _).1 h
  have e1 := M.map_eq _ h
  have e2 := M.multiple z h h' fun n => pow_succ' z n
  have : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  rw [e2, pow_zero] at e1
  rw [eq_div_iff this]
  linear_combination e1

/-- `1 + 1 + 1 + ⋯` gets no number: it would have to satisfy `s = 1 + s`. -/
theorem ones_notMem (M : Method K) : (fun _ => 1 : ℕ → K) ∉ M.V := fun h => by
  have := M.first_term h h rfl
  simp at this

/-- `1 + 2 + 3 + ⋯` gets no number: put `0` in front and subtract. -/
theorem naturals_notMem (M : Method K) : (fun n => (n : K) + 1 : ℕ → K) ∉ M.V := fun h => by
  have h0 : (fun n => (n : K) : ℕ → K) ∈ M.V :=
    (M.shift_mem _).2 (by convert h using 2; simp [shift])
  refine M.ones_notMem ?_
  convert M.V.sub_mem h h0 using 1
  funext n
  simp

section recurrence

/-- The first `n` terms of `a`, together with a correction made of the next two terms. -/
def corrected (p q : K) (a : ℕ → K) (n : ℕ) : K :=
  ∑ k ∈ range n, a k + ((1 - p) * a n + a (n + 1)) / (1 - p - q)

/-- From some place on, every term is `p` times the one before it plus `q` times the one before that. -/
def Follows (p q : K) (a : ℕ → K) : Prop := ∀ᶠ n in atTop, a (n + 2) = p * a (n + 1) + q * a n

theorem follows_shift {p q : K} {a : ℕ → K} : Follows p q a ↔ Follows p q (shift a) := by
  unfold Follows
  rw [← map_add_atTop_eq_nat 1, eventually_map, map_add_atTop_eq_nat 1]
  rfl

theorem corrected_const {p q : K} (h : 1 - p - q ≠ 0) {a : ℕ → K} (ha : Follows p q a) :
    ∃ s, ∀ᶠ n in atTop, corrected p q a n = s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  refine ⟨corrected p q a N, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih, corrected, corrected, sum_range_succ, hN n hn]
    field_simp
    ring

omit [Field K] in
theorem const_unique {f : ℕ → K} {s t : K} (hs : ∀ᶠ n in atTop, f n = s)
    (ht : ∀ᶠ n in atTop, f n = t) : s = t := by
  obtain ⟨n, h1, h2⟩ := (hs.and ht).exists
  exact h1.symm.trans h2

/-- A very modest method, for each pair `p, q` with `p + q ≠ 1`. It knows only the series that follow,
from some place on, the rule `a (n + 2) = p * a (n + 1) + q * a n`. The number is the value at which the
corrected partial sums stay. -/
noncomputable def recurrence (p q : K) (h : 1 - p - q ≠ 0) : Method K where
  V :=
    { carrier := {a | Follows p q a}
      add_mem' := fun {a b} ha hb => by
        filter_upwards [ha, hb] with n h1 h2
        simp only [Pi.add_apply, h1, h2]; ring
      zero_mem' := .of_forall fun n => by simp
      smul_mem' := fun c a ha => by
        filter_upwards [ha] with n h1
        simp only [Pi.smul_apply, smul_eq_mul, h1]; ring }
  m :=
    { toFun := fun a => (corrected_const h a.2).choose
      map_add' := fun a b => by
        refine const_unique (corrected_const h (a + b).2).choose_spec ?_
        filter_upwards [(corrected_const h a.2).choose_spec,
          (corrected_const h b.2).choose_spec] with n h1 h2
        rw [← h1, ← h2]
        simp only [corrected, Submodule.coe_add, Pi.add_apply, sum_add_distrib]
        ring
      map_smul' := fun c a => by
        refine const_unique (corrected_const h (c • a).2).choose_spec ?_
        filter_upwards [(corrected_const h a.2).choose_spec] with n h1
        rw [← h1]
        simp only [corrected, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum,
          RingHom.id_apply]
        ring }
  shift_mem := fun _ => follows_shift
  map_eq := fun a ha => by
    have ha' : Follows p q (shift a) := (tendsto_add_atTop_nat 1).eventually ha
    refine const_unique ((tendsto_add_atTop_nat 1).eventually (corrected_const h ha).choose_spec) ?_
    filter_upwards [(corrected_const h ha').choose_spec] with n h1
    change _ = a 0 + (corrected_const h ha').choose
    rw [← h1]
    simp only [corrected, shift, sum_range_succ' _ n]
    ring

theorem mem_recurrence {p q : K} (h : 1 - p - q ≠ 0) {a : ℕ → K} :
    a ∈ (recurrence p q h).V ↔ Follows p q a := Iff.rfl

end recurrence

end Method

namespace Claim1

/-- The claim `m1`. -/
theorem certificate {K : Type*} [Field K] [CharZero K] :
    -- whatever the method is, these three series can get only these numbers
    (∀ M : Method K,
      (∀ h : (fun n : ℕ => 2 ^ n) ∈ M.V, M.m ⟨_, h⟩ = -1) ∧
      (∀ h : (fun n : ℕ => (-1) ^ n) ∈ M.V, M.m ⟨_, h⟩ = 1 / 2) ∧
      (∀ h : (fun n : ℕ => (-1) ^ n * ((n : K) + 1)) ∈ M.V, M.m ⟨_, h⟩ = 1 / 4) ∧
      -- and `1, 1, 1, …` and `1, 2, 3, …` get none
      (fun _ => 1) ∉ M.V ∧ (fun n : ℕ => (n : K) + 1) ∉ M.V) ∧
    -- there is a method that gives a number to `1, 2, 4, …`
    (∃ M : Method K, (fun n : ℕ => 2 ^ n) ∈ M.V) ∧
    -- and there are methods for the other two series, so nothing above is empty
    (∃ M : Method K, (fun n : ℕ => (-1) ^ n) ∈ M.V ∧ (fun n : ℕ => (-1) ^ n * ((n : K) + 1)) ∈ M.V) := by
  refine ⟨fun M => ⟨fun h => ?_, fun h => ?_, fun h => ?_, M.ones_notMem, M.naturals_notMem⟩,
    ⟨.recurrence 2 0 (by norm_num), .of_forall fun n => by ring⟩,
    ⟨.recurrence (-2) (-1) (by norm_num), .of_forall fun n => by ring,
      .of_forall fun n => by push_cast; ring⟩⟩
  · rw [M.geometric (by norm_num) h]; norm_num
  · rw [M.geometric (by norm_num) h]; norm_num
  · -- the rest, added to the whole, is `-1 + 1 - 1 + ⋯`
    have h' := (M.shift_mem _).1 h
    have hs := M.V.add_mem h h'
    have hg : (fun n : ℕ => (-1) ^ n : ℕ → K) ∈ M.V := by
      convert M.V.smul_mem (-1) hs using 1
      funext n
      simp only [Pi.smul_apply, Pi.add_apply, shift, smul_eq_mul]
      push_cast; ring
    have e1 := M.map_eq _ h
    have e2 := M.sum h h' hs fun _ => rfl
    have e3 := M.multiple (-1) hs hg fun n => by
      simp only [Pi.add_apply, shift]
      push_cast; ring
    have e4 := M.geometric (z := -1) (by norm_num) hg
    rw [e4, e2] at e3
    norm_num at e1 e3 ⊢
    linear_combination (1 / 2 : K) * e1 + (1 / 2 : K) * e3

end Claim1

end Arche.Developments.DoublingForEver
