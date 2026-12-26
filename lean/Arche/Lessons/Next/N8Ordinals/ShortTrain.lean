import Arche.Lessons.Next.N8Ordinals.Train

/-! On a line with countably many stops and no last one, somebody can stay on the train. -/

namespace Arche.Lessons.Next.N8Ordinals.ShortTrain
open Set Ordinal Cardinal Train

/-- The refuted claim for the length `α`: whatever train obeys the rules, nobody is on it after all
stops. -/
def Claim (α : Ordinal.{0}) : Prop := ∀ (P : Type) (T : Line α P), T.after = ∅

/-- The stops except `0`. -/
abbrev Later (α : Ordinal.{0}) := {s : Iio α // s.1 ≠ 0}

/-- A list of all stops except `0`, each of them once. -/
theorem list (α : Ordinal.{0}) (lim : Order.IsSuccLimit α) (c : (Iio α).Countable) :
    Nonempty (ℕ ≃ Later α) := by
  have : Countable (Iio α) := c.to_subtype
  have big : ω ≤ α := omega0_le_of_isSuccLimit lim
  have : Infinite (Later α) := Infinite.of_injective
    (fun n : ℕ => (⟨⟨((n + 1 : ℕ) : Ordinal), (natCast_lt_omega0 _).trans_le big⟩,
      show ((n + 1 : ℕ) : Ordinal.{0}) ≠ 0 from Nat.cast_ne_zero.mpr n.succ_ne_zero⟩ : Later α))
    fun m n h => by
      have h' : ((m + 1 : ℕ) : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal) :=
        congrArg (fun s : Later α => s.1.1) h
      exact Nat.succ_injective (Nat.cast_injective h')
  exact nonempty_equiv_of_countable

/-- Step 1. Anna is `none`, her friend `Pᵢ` is `some i`. All get on at the stop `0`, and at the stop
`sᵢ` the person `Pᵢ` gets off. -/
def annasTrain {α : Ordinal.{0}} (e : ℕ ≃ Later α) : Line α (Option ℕ) where
  on s := {_p | s.1 = 0}
  off s := {p | ∃ i, p = some i ∧ (e i).1 = s}
  off_sub := by
    rintro _ p ⟨i, rfl, rfl⟩
    have pos : 0 < (e i).1.1 := pos_iff_ne_zero.mpr (e i).2
    refine ⟨⟨⟨0, pos.trans (e i).1.2⟩, pos, rfl⟩, ?_⟩
    rintro r hr ⟨j, hj, rfl⟩
    cases Option.some_injective _ hj
    exact lt_irrefl _ hr
  somebody := by
    rintro s ⟨p, ⟨r, hr, -⟩, -⟩
    have hr : r.1 < s.1 := hr
    exact ⟨some (e.symm ⟨s, (bot_le.trans_lt hr).ne'⟩), _, rfl, by simp⟩
  countable _ := to_countable _
  once s t _ hs ht := Subtype.ext (Eq.trans hs (Eq.symm ht))

/-- Step 1 for every countable limit ordinal, with the remark of Step 2: the stops at which Anna's
friends get off have no upper bound before `α`. -/
theorem anna_stays (α : Ordinal.{0}) (lim : Order.IsSuccLimit α) (c : (Iio α).Countable) :
    ∃ (P : Type) (T : Line α P) (anna : P),
      (∀ s, (∃ p, p ∈ T.on s) ↔ s.1 = 0) ∧ (∀ s, s.1 = 0 → ∀ p, p ∈ T.on s) ∧
      (∀ s, s.1 ≠ 0 → (T.off s).Nonempty) ∧ T.after = {anna} ∧
      ∀ s, ∃ t, s < t ∧ ∃ p, p ≠ anna ∧ p ∈ T.off t := by
  obtain ⟨e⟩ := list α lim c
  have off (s : Iio α) (h : s.1 ≠ 0) : some (e.symm ⟨s, h⟩) ∈ (annasTrain e).off s :=
    ⟨_, rfl, by simp⟩
  refine ⟨_, annasTrain e, none, fun s => ⟨fun ⟨_, h⟩ => h, fun h => ⟨none, h⟩⟩,
    fun s h _ => h, fun s h => ⟨_, off s h⟩, ?_, fun s => ?_⟩
  · ext p
    constructor
    · rintro ⟨-, never⟩
      cases p with
      | none => rfl
      | some i => exact absurd ⟨i, rfl, rfl⟩ (never (e i).1)
    · rintro rfl
      refine ⟨⟨⟨0, lim.bot_lt⟩, rfl⟩, ?_⟩
      rintro s ⟨i, hi, -⟩
      cases hi
  · have up : s.1 < Order.succ s.1 := Order.lt_succ _
    exact ⟨⟨Order.succ s.1, lim.succ_lt s.2⟩, up, _, Option.some_ne_none _,
      off ⟨Order.succ s.1, lim.succ_lt s.2⟩ (bot_le.trans_lt up).ne'⟩

/-- What is true: if at each stop everybody gets off, nobody is on the train at the end. -/
theorem all_off {α : Ordinal.{0}} (lim : Order.IsSuccLimit α) {P : Type*} (T : Line α P)
    (h : ∀ s, T.off s = arriving T.on T.off s) : T.after = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨⟨s, hs⟩, never⟩ := hp
  have up : s.1 < Order.succ s.1 := Order.lt_succ _
  refine never ⟨Order.succ s.1, lim.succ_lt s.2⟩ ?_
  rw [h]
  exact ⟨⟨s, up, hs⟩, fun r _ => never r⟩

/-- The example `ω²` is countable. -/
theorem countable_square : (Iio (ω * ω : Ordinal.{0})).Countable := by
  refine countable_Iio_of_lt_omega_one ?_
  rw [← ord_aleph, lt_ord]
  simp

/-- `logic.ordinals.false-short-train.witness`. The claim "for every limit ordinal nobody is on the
train after all stops" is false. It is false for every countable limit ordinal, by a train on which
all get on at the stop `0`, somebody gets off at each other stop, and exactly Anna stays; two such
ordinals are `ω` and `ω²`. The claim holds for `ω₁`, and for each limit ordinal if at each stop
everybody gets off. -/
theorem false_short_train :
    ¬ (∀ α : Ordinal.{0}, Order.IsSuccLimit α → Claim α) ∧
    (∀ α : Ordinal.{0}, Order.IsSuccLimit α → (Iio α).Countable → ¬ Claim α ∧
      ∃ (P : Type) (T : Line α P) (anna : P),
        (∀ s, (∃ p, p ∈ T.on s) ↔ s.1 = 0) ∧ (∀ s, s.1 = 0 → ∀ p, p ∈ T.on s) ∧
        (∀ s, s.1 ≠ 0 → (T.off s).Nonempty) ∧ T.after = {anna} ∧
        ∀ s, ∃ t, s < t ∧ ∃ p, p ≠ anna ∧ p ∈ T.off t) ∧
    (Order.IsSuccLimit (ω : Ordinal.{0}) ∧ (Iio (ω : Ordinal.{0})).Countable ∧
      Order.IsSuccLimit (ω * ω : Ordinal.{0}) ∧ (Iio (ω * ω : Ordinal.{0})).Countable) ∧
    Claim ω₁ ∧
    (∀ α : Ordinal.{0}, Order.IsSuccLimit α → ∀ (P : Type) (T : Line α P),
      (∀ s, T.off s = arriving T.on T.off s) → T.after = ∅) := by
  have fails (α : Ordinal.{0}) (lim : Order.IsSuccLimit α) (c : (Iio α).Countable) : ¬ Claim α := by
    intro claim
    obtain ⟨P, T, anna, -, -, -, h, -⟩ := anna_stays α lim c
    rw [claim P T] at h
    exact (singleton_nonempty anna).ne_empty h.symm
  have cω : (Iio (ω : Ordinal.{0})).Countable := countable_Iio_of_lt_omega_one omega0_lt_omega_one
  exact ⟨fun claim => fails ω isSuccLimit_omega0 cω (claim ω isSuccLimit_omega0),
    fun α lim c => ⟨fails α lim c, anna_stays α lim c⟩,
    ⟨isSuccLimit_omega0, cω, isSuccLimit_mul_right omega0_pos isSuccLimit_omega0,
      countable_square⟩,
    fun _ T => (train T).2.2, fun _ lim _ T h => all_off lim T h⟩

end Arche.Lessons.Next.N8Ordinals.ShortTrain
