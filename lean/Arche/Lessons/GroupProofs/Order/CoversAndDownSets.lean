import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-!
# Covers determine a finite order (two proofs), and the down-set embedding
-/

namespace Arche.Lessons.GroupProofs.Order.CoversAndDownSets

universe u

/-- `y` covers `x`: `x < y` and nothing lies strictly between. -/
def Covers {P : Type u} [PartialOrder P] (x y : P) : Prop := x < y ∧ ¬ ∃ z, x < z ∧ z < y

/-- `x = z 0 ⋖ z 1 ⋖ ⋯ ⋖ z k = y`; the values `z i` with `i > k` play no part. -/
def CoverPath {P : Type u} [PartialOrder P] (x y : P) (k : ℕ) (z : ℕ → P) : Prop :=
  z 0 = x ∧ z k = y ∧ ∀ i < k, Covers (z i) (z (i + 1))

/-- The theorem: for a finite interval, `x ≤ y` exactly when a sequence of covers leads from `x` to
`y`, and `x < y` exactly when one with at least one step does; so in a finite poset, where the
covering pairs determine the order. -/
def CoversDetermineOrder : Prop :=
  (∀ (P : Type u) [PartialOrder P] (x y : P), (Set.Icc x y).Finite →
    ((x ≤ y ↔ ∃ k z, CoverPath x y k z) ∧ (x < y ↔ ∃ k z, 1 ≤ k ∧ CoverPath x y k z))) ∧
  (∀ (P : Type u) [Finite P] [PartialOrder P] (x y : P),
    ((x ≤ y ↔ ∃ k z, CoverPath x y k z) ∧ (x < y ↔ ∃ k z, 1 ≤ k ∧ CoverPath x y k z))) ∧
  ∀ (P : Type u) [Finite P] (o o' : PartialOrder P),
    (∀ x y, @Covers P o x y ↔ @Covers P o' x y) → o = o'

section Common

variable {P : Type u} [PartialOrder P] {x y : P}

/-- Transitivity along a strictly increasing sequence. -/
theorem lt_of_steps {k : ℕ} {z : ℕ → P} (h : ∀ i < k, z i < z (i + 1)) {i j : ℕ} (ij : i < j)
    (jk : j ≤ k) : z i < z j := by
  induction j, ij using Nat.le_induction with
  | base => exact h i jk
  | succ j _ ih => exact (ih (by omega)).trans (h j jk)

theorem le_of_path {k : ℕ} {z : ℕ → P} (h : CoverPath x y k z) : x ≤ y := by
  obtain ⟨rfl, rfl, c⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_rfl
  · exact (lt_of_steps (fun i hi => (c i hi).1) hk le_rfl).le

end Common

/-- What both proofs have in common: transitivity, and the consequences. The existence of a sequence
of covers is the hypothesis `ex`. -/
theorem consequences (ex : ∀ (P : Type u) [PartialOrder P] (x y : P), (Set.Icc x y).Finite →
    x ≤ y → ∃ k z, CoverPath x y k z) : CoversDetermineOrder.{u} := by
  have main : ∀ (P : Type u) [PartialOrder P] (x y : P), (Set.Icc x y).Finite →
      ((x ≤ y ↔ ∃ k z, CoverPath x y k z) ∧
        (x < y ↔ ∃ k z, 1 ≤ k ∧ CoverPath x y k z)) := by
    intro P _ x y fin
    refine ⟨⟨ex P x y fin, fun ⟨k, z, h⟩ => le_of_path h⟩, fun lt => ?_, ?_⟩
    · obtain ⟨k, z, h⟩ := ex P x y fin lt.le
      refine ⟨k, z, Nat.one_le_iff_ne_zero.mpr ?_, h⟩
      rintro rfl
      exact lt.ne (h.1.symm.trans h.2.1)
    · rintro ⟨k, z, hk, rfl, rfl, c⟩
      exact lt_of_steps (fun i hi => (c i hi).1) hk le_rfl
  refine ⟨main, fun P _ _ x y => main P x y (Set.toFinite _), fun P _ o o' same => ?_⟩
  refine PartialOrder.ext fun x y => ?_
  have h := (@main P o x y (Set.toFinite _)).1
  have h' := (@main P o' x y (Set.toFinite _)).1
  refine h.trans (Iff.trans ?_ h'.symm)
  exact exists_congr fun k => exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => imp_congr_right fun _ => same _ _

section LongestChain

variable {P : Type u} [PartialOrder P] {x y : P}

/-- A strict sequence `x = z 0 < z 1 < ⋯ < z k = y` with `k ≥ 1`. -/
def StrictSeq (x y : P) (k : ℕ) (z : ℕ → P) : Prop :=
  1 ≤ k ∧ z 0 = x ∧ z k = y ∧ ∀ i < k, z i < z (i + 1)

/-- The terms are distinct and lie in the interval, so `k + 1` is at most its size. -/
theorem steps_bounded (fin : (Set.Icc x y).Finite) {k : ℕ} {z : ℕ → P} (h : StrictSeq x y k z) :
    k + 1 ≤ (Set.Icc x y).ncard := by
  obtain ⟨_, rfl, rfl, s⟩ := h
  have mono : ∀ {i j}, i ≤ j → j ≤ k → z i ≤ z j := fun {i j} ij jk =>
    ij.eq_or_lt.elim (fun e => e ▸ le_rfl) fun lt => (lt_of_steps s lt jk).le
  have maps : ∀ i ∈ Finset.range (k + 1), z i ∈ fin.toFinset := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact fin.mem_toFinset.mpr ⟨mono (Nat.zero_le i) hi', mono hi' le_rfl⟩
  have inj : Set.InjOn z (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj e
    have hi' : i < k + 1 := by simpa using hi
    have hj' : j < k + 1 := by simpa using hj
    rcases lt_trichotomy i j with lt | eq | lt
    · exact ((lt_of_steps s lt (by omega)).ne e).elim
    · exact eq
    · exact ((lt_of_steps s lt (by omega)).ne e.symm).elim
  have := Finset.card_le_card_of_injOn z maps inj
  rwa [Finset.card_range, ← Set.ncard_eq_toFinset_card _ fin] at this

/-- An element slipped in at a step that is not a cover gives a longer strict sequence. -/
theorem insert_element {k : ℕ} {z : ℕ → P} (h : StrictSeq x y k z) {i : ℕ} (hi : i < k) {w : P}
    (h1 : z i < w) (h2 : w < z (i + 1)) :
    ∃ z', StrictSeq x y (k + 1) z' := by
  obtain ⟨_, h0, hk, s⟩ := h
  refine ⟨fun j => if j ≤ i then z j else if j = i + 1 then w else z (j - 1),
    by omega, by simpa using h0, ?_, fun j hj => ?_⟩
  · have a : ¬ k + 1 ≤ i := by omega
    have b : ¬ k + 1 = i + 1 := by omega
    simpa only [a, b, ite_false, Nat.add_sub_cancel] using hk
  · rcases lt_trichotomy j i with lt | rfl | gt
    · have a : j ≤ i := lt.le
      have b : j + 1 ≤ i := lt
      simpa only [a, b, ite_true] using s j (by omega)
    · simpa using h1
    · have a : ¬ j ≤ i := by omega
      have b : ¬ j + 1 ≤ i := by omega
      have c : ¬ j + 1 = i + 1 := by omega
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt gt) with e | lt
      · obtain rfl : j = i + 1 := e.symm
        simpa using h2
      · have d : ¬ j = i + 1 := by omega
        have e : j - 1 + 1 = j := by omega
        have := s (j - 1) (by omega)
        rw [e] at this
        simpa only [a, b, c, d, ite_false, Nat.add_sub_cancel] using this

end LongestChain

/-- `grp.order.covering-and-hasse.proof-longest-chain-is-saturated`. The number of steps of a strict
sequence from `x` to `y` is bounded by the size of the interval; in one with the largest number of
steps every step is a cover, since otherwise an element could be slipped in. -/
theorem by_longest_chain : CoversDetermineOrder.{u} := by
  refine consequences fun P _ x y fin le => ?_
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨0, fun _ => x, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  let S : Set ℕ := {k | ∃ z, StrictSeq x y k z}
  have ne : S.Nonempty := by
    refine ⟨1, fun i => if i = 0 then x else y, le_rfl, by simp, by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using lt
  have bdd : BddAbove S := by
    refine ⟨(Set.Icc x y).ncard, ?_⟩
    rintro k ⟨z, h⟩
    exact (Nat.le_succ k).trans (steps_bounded fin h)
  obtain ⟨z, h⟩ : sSup S ∈ S := Nat.sSup_mem ne bdd
  refine ⟨sSup S, z, h.2.1, h.2.2.1, fun i hi => ⟨h.2.2.2 i hi, ?_⟩⟩
  rintro ⟨w, h1, h2⟩
  have longer : sSup S + 1 ∈ S := insert_element h hi h1 h2
  exact absurd (le_csSup bdd longer) (by omega)

section Split

variable {P : Type u} [PartialOrder P]

/-- Concatenation of two sequences of covers. -/
theorem concatenate {x y w : P} {k l : ℕ} {z z' : ℕ → P} (h : CoverPath x w k z)
    (h' : CoverPath w y l z') : ∃ m t, CoverPath x y m t := by
  obtain ⟨h0, hk, c⟩ := h
  obtain ⟨h0', hl, c'⟩ := h'
  refine ⟨k + l, fun i => if i ≤ k then z i else z' (i - k), by simpa using h0, ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | pos
    · simpa using hk.trans (h0'.symm.trans hl)
    · have : ¬ k + l ≤ k := by omega
      simpa [this] using hl
  · rcases lt_trichotomy i k with lt | rfl | gt
    · have a : i ≤ k := lt.le
      have b : i + 1 ≤ k := lt
      simpa only [a, b, ite_true] using c i lt
    · have := c' 0 (by omega)
      rw [h0', ← hk] at this
      simpa using this
    · have a : ¬ i ≤ k := by omega
      have b : ¬ i + 1 ≤ k := by omega
      have e : i + 1 - k = i - k + 1 := by omega
      simpa only [a, b, e, ite_false] using c' (i - k) (by omega)

/-- Strong induction on the size of the interval: an element strictly between `x` and `y` gives two
smaller intervals. -/
theorem split_interval (n : ℕ) : ∀ x y : P, (Set.Icc x y).Finite → (Set.Icc x y).ncard = n →
    x ≤ y → ∃ k z, CoverPath x y k z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y fin card le
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨0, fun _ => x, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    by_cases cov : Covers x y
    · refine ⟨1, fun i => if i = 0 then x else y, by simp, by simp, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simpa using cov
    obtain ⟨z, xz, zy⟩ : ∃ z, x < z ∧ z < y := by
      by_contra none
      exact cov ⟨lt, none⟩
    have left : Set.Icc x z ⊂ Set.Icc x y :=
      ⟨fun t ht => ⟨ht.1, ht.2.trans zy.le⟩, fun sub => zy.not_ge (sub ⟨le, le_rfl⟩).2⟩
    have right : Set.Icc z y ⊂ Set.Icc x y :=
      ⟨fun t ht => ⟨xz.le.trans ht.1, ht.2⟩, fun sub => xz.not_ge (sub ⟨le_rfl, le⟩).1⟩
    obtain ⟨k, s, hs⟩ := ih _ (card ▸ Set.ncard_lt_ncard left fin) x z (fin.subset left.1) rfl xz.le
    obtain ⟨l, t, ht⟩ := ih _ (card ▸ Set.ncard_lt_ncard right fin) z y (fin.subset right.1) rfl zy.le
    exact concatenate hs ht

end Split

/-- `grp.order.covering-and-hasse.proof-split-the-interval`. If `x < y` is not a cover, an element
between them splits the problem into two smaller intervals, and the two sequences are joined. -/
theorem by_splitting : CoversDetermineOrder.{u} :=
  consequences fun _ _ x y fin le => split_interval _ x y fin rfl le

/-- `grp.order.down-set-embedding.proof-membership-is-the-order`. The equivalence
`x ≤ y ↔ ↓x ⊆ ↓y` is transitivity one way and reflexivity the other way; an order embedding is an
isomorphism onto its image. -/
theorem down_set_embedding (P : Type u) [PartialOrder P] :
    (∃ f : P ↪o Set P, ∀ x, f x = {z | z ≤ x}) ∧
    ∃ e : P ≃o Set.range (fun x : P => {z | z ≤ x}), ∀ x, (e x : Set P) = {z | z ≤ x} := by
  have key : ∀ x y : P, {z | z ≤ x} ⊆ {z | z ≤ y} ↔ x ≤ y := fun x y =>
    ⟨fun sub => sub (le_refl x), fun xy _ zx => le_trans zx xy⟩
  let f : P ↪o Set P := OrderEmbedding.ofMapLEIff (fun x => {z | z ≤ x}) key
  exact ⟨⟨f, fun _ => rfl⟩, ⟨f.orderIso, fun _ => rfl⟩⟩

end Arche.Lessons.GroupProofs.Order.CoversAndDownSets
