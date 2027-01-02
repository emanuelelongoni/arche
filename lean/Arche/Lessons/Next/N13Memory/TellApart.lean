import Mathlib.Computability.DFA
import Mathlib.Tactic

namespace Arche.Lessons.Next.N13Memory.TellApart

variable {A Q P : Type*}

/-- The word `w` tells the states `q` and `r` apart: exactly one of `q·w`, `r·w` is accepting. -/
def Tells (D : DFA A Q) (w : List A) (q r : Q) : Prop :=
  Xor (D.evalFrom q w ∈ D.accept) (D.evalFrom r w ∈ D.accept)

lemma not_tells (D : DFA A Q) (w : List A) (q r : Q) :
    ¬ Tells D w q r ↔ (D.evalFrom q w ∈ D.accept ↔ D.evalFrom r w ∈ D.accept) := by
  unfold Tells
  rw [xor_iff_not_iff, not_not]

/-- The relation `∼_k`: no word of length at most `k` tells the two states apart. -/
def near (D : DFA A Q) (k : ℕ) : Setoid Q where
  r q r := ∀ w : List A, w.length ≤ k → ¬ Tells D w q r
  iseqv := by
    simp only [not_tells]
    exact ⟨fun _ _ _ => Iff.rfl, fun h w l => (h w l).symm,
      fun h g w l => (h w l).trans (g w l)⟩

lemma near_iff (D : DFA A Q) (k : ℕ) (q r : Q) :
    near D k q r ↔ ∀ w : List A, w.length ≤ k → ¬ Tells D w q r := Iff.rfl

/-- `q ∼_{k+1} r` implies `q ∼_k r`. -/
lemma finer (D : DFA A Q) (k : ℕ) : near D (k + 1) ≤ near D k :=
  fun _ _ h w l => h w (l.trans k.le_succ)

/-- The rule that gives `∼_{k+1}` from `∼_k`: a word of positive length begins with a letter. -/
lemma rule (D : DFA A Q) (k : ℕ) (q r : Q) :
    near D (k + 1) q r ↔ near D 0 q r ∧ ∀ a, near D k (D.step q a) (D.step r a) := by
  constructor
  · intro h
    exact ⟨fun w l => h w (l.trans (Nat.zero_le _)),
      fun a w l => h (a :: w) (by simpa using l)⟩
  · rintro ⟨h, g⟩ w l
    cases w with
    | nil => exact h [] le_rfl
    | cons a w => exact g a w (by simpa using l)

/-- Step 1. If one more letter brings nothing new, nothing new comes later. -/
lemma one_more_letter (D : DFA A Q) (k : ℕ) (h : near D (k + 1) = near D k) :
    ∀ j, k ≤ j → near D j = near D k := by
  have next (i : ℕ) (e : near D (i + 1) = near D i) : near D (i + 2) = near D (i + 1) := by
    ext q r
    rw [rule D (i + 1), rule D i, e]
  have all : ∀ d, near D (k + d + 1) = near D (k + d) := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih => exact next (k + d) ih
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (all d).trans ih

/-- The number of classes of `∼_k`. -/
noncomputable def classes (D : DFA A Q) (k : ℕ) : ℕ := Nat.card (Quotient (near D k))

/-- If `∼_{k+1}` differs from `∼_k`, it has at least one class more. -/
lemma more [Finite Q] (D : DFA A Q) (k : ℕ) (ne : near D (k + 1) ≠ near D k) :
    classes D k + 1 ≤ classes D (k + 1) := by
  let f : Quotient (near D (k + 1)) → Quotient (near D k) :=
    Quotient.map' id (fun _ _ h => finer D k h)
  have sur : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn with
    | h q => exact ⟨Quotient.mk _ q, rfl⟩
  have le : classes D k ≤ classes D (k + 1) := Nat.card_le_card_of_surjective f sur
  refine Nat.lt_of_le_of_ne le fun e => ne ?_
  have inj : Function.Injective f :=
    ((Nat.bijective_iff_surjective_and_card f).2 ⟨sur, e.symm⟩).1
  apply le_antisymm (finer D k)
  intro q r h
  have : f (Quotient.mk _ q) = f (Quotient.mk _ r) := Quotient.sound h
  exact Quotient.exact (inj this)

/-- If some state is accepting and some is not, `∼_0` has two classes (at least two suffices). -/
lemma two_classes [Finite Q] (D : DFA A Q) {q r : Q} (hq : q ∈ D.accept) (hr : r ∉ D.accept) :
    2 ≤ classes D 0 := by
  have ne : (Quotient.mk (near D 0) q) ≠ Quotient.mk (near D 0) r := by
    intro e
    have := (not_tells D [] q r).1 (Quotient.exact e [] le_rfl)
    exact hr (this.1 hq)
  have : Nontrivial (Quotient (near D 0)) := ⟨_, _, ne⟩
  exact Finite.one_lt_card

/-- As long as `∼_0, …, ∼_k` are all different, `∼_k` has at least `k + 2` classes. -/
lemma grow [Finite Q] (D : DFA A Q) (two : 2 ≤ classes D 0) (k : ℕ)
    (ne : ∀ i < k, near D (i + 1) ≠ near D i) : k + 2 ≤ classes D k := by
  induction k with
  | zero => exact two
  | succ k ih =>
    have := ih fun i hi => ne i (hi.trans k.lt_succ_self)
    have := more D k (ne k k.lt_succ_self)
    omega

/-- Step 2, part (a). -/
theorem part_a [Fintype Q] (D : DFA A Q) (n2 : 2 ≤ Fintype.card Q) (q r : Q)
    (h : ∃ w, Tells D w q r) : ∃ w, w.length ≤ Fintype.card Q - 2 ∧ Tells D w q r := by
  obtain ⟨w, hw⟩ := h
  -- some state is accepting and some state is not
  obtain ⟨s, t, hs, ht⟩ : ∃ s t, s ∈ D.accept ∧ t ∉ D.accept := by
    rcases hw with ⟨x, y⟩ | ⟨x, y⟩ <;> exact ⟨_, _, x, y⟩
  have two := two_classes D hs ht
  -- two neighbours among the first `n` relations are equal
  obtain ⟨k, hk, e⟩ : ∃ k < Fintype.card Q - 1, near D (k + 1) = near D k := by
    by_contra! no
    have big := grow D two (Fintype.card Q - 1) no
    have small : classes D (Fintype.card Q - 1) ≤ Fintype.card Q := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    omega
  have same (j : ℕ) (hj : Fintype.card Q - 2 ≤ j) :
      near D j = near D (Fintype.card Q - 2) :=
    (one_more_letter D k e j (by omega)).trans (one_more_letter D k e _ (by omega)).symm
  by_contra! no
  have rel : near D (max w.length (Fintype.card Q - 2)) q r := by
    rw [same _ (le_max_right _ _)]
    exact no
  exact rel w (le_max_left _ _) hw

/-- Two automata side by side; the initial state does not matter. -/
def side (D : DFA A Q) (E : DFA A P) : DFA A (Q ⊕ P) where
  step := Sum.elim (fun q a => .inl (D.step q a)) (fun p a => .inr (E.step p a))
  start := .inl D.start
  accept := {s | Sum.elim (· ∈ D.accept) (· ∈ E.accept) s}

lemma side_left (D : DFA A Q) (E : DFA A P) (w : List A) (q : Q) :
    (side D E).evalFrom (.inl q) w = .inl (D.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

lemma side_right (D : DFA A Q) (E : DFA A P) (w : List A) (p : P) :
    (side D E).evalFrom (.inr p) w = .inr (E.evalFrom p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (E.step p a)

lemma side_tells (D : DFA A Q) (E : DFA A P) (w : List A) :
    Tells (side D E) w (.inl D.start) (.inr E.start) ↔ ¬ (w ∈ D.accepts ↔ w ∈ E.accepts) := by
  unfold Tells
  rw [xor_iff_not_iff, side_left, side_right]
  rfl

/-- Step 3, part (b). -/
theorem part_b [Fintype Q] [Fintype P] (D : DFA A Q) (E : DFA A P)
    (h : ∀ w : List A, w.length ≤ Fintype.card Q + Fintype.card P - 2 →
      (w ∈ D.accepts ↔ w ∈ E.accepts)) : D.accepts = E.accepts := by
  have m1 : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨D.start⟩
  have n1 : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨E.start⟩
  ext w
  by_contra no
  obtain ⟨v, short, hv⟩ := part_a (side D E) (by rw [Fintype.card_sum]; omega) _ _
    ⟨w, (side_tells D E w).2 no⟩
  rw [Fintype.card_sum] at short
  exact (side_tells D E v).1 hv (h v short)

/-- Certifies `logic.finite.tell-apart.proof`: parts (a) and (b). -/
theorem tell_apart :
    (∀ {A Q : Type*} [Fintype Q] (D : DFA A Q), 2 ≤ Fintype.card Q → ∀ q r : Q,
      (∃ w, Tells D w q r) → ∃ w, w.length ≤ Fintype.card Q - 2 ∧ Tells D w q r) ∧
    (∀ {A Q P : Type*} [Fintype Q] [Fintype P] (D : DFA A Q) (E : DFA A P),
      (∀ w : List A, w.length ≤ Fintype.card Q + Fintype.card P - 2 →
        (w ∈ D.accepts ↔ w ∈ E.accepts)) → D.accepts = E.accepts) :=
  ⟨fun D => part_a D, fun D E => part_b D E⟩

end Arche.Lessons.Next.N13Memory.TellApart
