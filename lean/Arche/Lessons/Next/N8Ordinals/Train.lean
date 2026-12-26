import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

/-! The train with one stop for each ordinal below `ω₁`. The stops of a line of length `α` are the
elements of `Set.Iio α`. -/

namespace Arche.Lessons.Next.N8Ordinals.Train
open Set Ordinal Cardinal

/-- Those who are on the train on arrival at the stop `s`: they got on at a stop before `s` and did
not get off before `s`. -/
def arriving {S P : Type*} [LT S] (on off : S → Set P) (s : S) : Set P :=
  {p | (∃ r < s, p ∈ on r) ∧ ∀ r < s, p ∉ off r}

/-- The rules, for a line with one stop for each ordinal smaller than `α`, and the set `P` of
people. `on s` and `off s` are the sets of those who get on and off at `s`. -/
structure Line (α : Ordinal.{0}) (P : Type*) where
  on : Iio α → Set P
  off : Iio α → Set P
  /-- Only passengers get off. -/
  off_sub : ∀ s, off s ⊆ arriving on off s
  /-- At least one passenger gets off, if there is anybody on the train. -/
  somebody : ∀ s, (arriving on off s).Nonempty → (off s).Nonempty
  /-- Finitely or countably many people get on, or nobody. -/
  countable : ∀ s, (on s).Countable
  /-- Nobody gets on twice. -/
  once : ∀ s t p, p ∈ on s → p ∈ on t → s = t

/-- Those who are on the train after all stops: they got on, and never got off. -/
def Line.after {α : Ordinal.{0}} {P : Type*} (T : Line α P) : Set P :=
  {p | (∃ s, p ∈ T.on s) ∧ ∀ s, p ∉ T.off s}

/-- The train starts empty: on arrival at the stop `0` nobody is on it. -/
theorem Line.start {α : Ordinal.{0}} {P : Type*} (T : Line α P) (s : Iio α) (h : s.1 = 0) :
    arriving T.on T.off s = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨r, hr, -⟩ := hp.1
  have : r.1 < s.1 := hr
  simp [h] at this

variable {P : Type*} (T : Line ω₁ P)

/-- Step 1. Some stop `β' > β` settles all old business: whoever gets on up to `β` and gets off at
some stop gets off before `β'`. -/
theorem settle (β : Iio ω₁) : ∃ β' : Iio ω₁, β < β' ∧
    ∀ p, (∃ s ≤ β, p ∈ T.on s) → (∃ t, p ∈ T.off t) → ∃ t < β', p ∈ T.off t := by
  classical
  -- countably many stops up to `β`
  have stops : (Iic β).Countable := by
    have h : (Iio (Order.succ β.1)).Countable :=
      countable_Iio_of_lt_omega_one ((isSuccLimit_omega 1).succ_lt β.2)
    exact (h.preimage Subtype.val_injective).mono fun s hs =>
      show s.1 < Order.succ β.1 from Order.lt_succ_of_le hs
  -- so countably many people get on there
  have people : (⋃ s ∈ Iic β, T.on s).Countable := stops.biUnion fun s _ => T.countable s
  let Q := {p | p ∈ (⋃ s ∈ Iic β, T.on s) ∧ ∃ t, p ∈ T.off t}
  have : Countable Q := (people.mono (show Q ⊆ _ from fun _ hp => hp.1)).to_subtype
  have leave (q : Q) : ∃ t, q.1 ∈ T.off t := q.2.2
  choose t ht using leave
  -- the stops at which they get off have an upper bound below `ω₁`
  have bound : (⨆ q, (t q).1) < ω₁ := iSup_lt_omega_one fun q => (t q).2
  refine ⟨⟨Order.succ (max β.1 (⨆ q, (t q).1)), (isSuccLimit_omega 1).succ_lt (max_lt β.2 bound)⟩,
    show β.1 < Order.succ _ from Order.lt_succ_of_le (le_max_left _ _), fun p hp off => ?_⟩
  obtain ⟨s, hs, ps⟩ := hp
  let q : Q := ⟨p, mem_biUnion (show s ∈ Iic β from hs) ps, off⟩
  have le : (t q).1 ≤ ⨆ q, (t q).1 := Ordinal.le_iSup (fun q => (t q).1) q
  exact ⟨t q, show (t q).1 < Order.succ _ from Order.lt_succ_of_le (le.trans (le_max_right _ _)),
    ht q⟩

/-- Step 2, part (a). -/
theorem empty_arrival (β : Iio ω₁) : ∃ l, β < l ∧ arriving T.on T.off l = ∅ := by
  choose f up old using settle T
  -- the climb `β₀ = β`, `βₙ₊₁ = βₙ'`, and its least upper bound
  let b : ℕ → Iio ω₁ := Nat.rec β fun _ => f
  have climb (n : ℕ) : b n < b (n + 1) := up (b n)
  let l : Iio ω₁ := ⟨⨆ n, (b n).1, iSup_lt_omega_one fun n => (b n).2⟩
  have below (n : ℕ) : b n < l :=
    (climb n).trans_le (show (b (n + 1)).1 ≤ _ from Ordinal.le_iSup (fun n => (b n).1) (n + 1))
  refine ⟨l, below 0, ?_⟩
  by_contra ne
  -- each passenger at `l` never gets off
  have never (p) (hp : p ∈ arriving T.on T.off l) (t) : p ∉ T.off t := by
    intro pt
    obtain ⟨⟨s, sl, ps⟩, stays⟩ := hp
    obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).mp (show s.1 < ⨆ n, (b n).1 from sl)
    obtain ⟨t', lt, off⟩ := old (b n) p ⟨s, le_of_lt hn, ps⟩ ⟨t, pt⟩
    exact stays t' (lt.trans (below (n + 1))) off
  -- but at the stop `l` one of them must get off
  obtain ⟨p, hp⟩ := T.somebody l (ne_empty_iff_nonempty.mp ne)
  exact never p (T.off_sub l hp) l hp

/-- `logic.ordinals.train.proof`: (a) for each `β < ω₁` there is a stop `l > β` at which the train
arrives empty; (b) everybody who gets on gets off at some (later) stop, so nobody is on the train
after all stops. -/
theorem train {P : Type*} (T : Line ω₁ P) :
    (∀ β : Iio ω₁, ∃ l, β < l ∧ arriving T.on T.off l = ∅) ∧
    (∀ s, ∀ p ∈ T.on s, ∃ t, s < t ∧ p ∈ T.off t) ∧ T.after = ∅ := by
  -- Step 3
  have b (s) (p) (hp : p ∈ T.on s) : ∃ t, p ∈ T.off t := by
    by_contra! never
    obtain ⟨l, sl, he⟩ := empty_arrival T s
    have : p ∈ arriving T.on T.off l := ⟨⟨s, sl, hp⟩, fun r _ => never r⟩
    simp [he] at this
  refine ⟨empty_arrival T, fun s p hp => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := b s p hp
    obtain ⟨r, rt, pr⟩ := (T.off_sub t ht).1
    exact ⟨t, T.once _ _ p pr hp ▸ rt, ht⟩
  · refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨⟨s, hs⟩, never⟩ := hp
    obtain ⟨t, ht⟩ := b s p hs
    exact never t ht

end Arche.Lessons.Next.N8Ordinals.Train
