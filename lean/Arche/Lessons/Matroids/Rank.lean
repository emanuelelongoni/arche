import Mathlib

namespace Arche.Lessons.Matroids.Rank
open Finset
variable {E : Type} [DecidableEq E] {I : Finset E → Prop}

structure Rules (I : Finset E → Prop) : Prop where
  empty : I ∅
  down : ∀ {A B}, A ⊆ B → I B → I A
  aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ x ∈ B \ A, I (insert x A)

def Largest (I : Finset E → Prop) (X A : Finset E) :=
  A ⊆ X ∧ I A ∧ ∀ B, B ⊆ X → I B → B.card ≤ A.card

lemma extend (h : Rules I) {S X : Finset E} (s : I S) (sx : S ⊆ X) :
    ∃ A, S ⊆ A ∧ Largest I X A := by
  classical
  let F := X.powerset.filter fun A => S ⊆ A ∧ I A
  obtain ⟨A, ha, m⟩ := exists_max_image F card ⟨S, by simp [F, sx, s]⟩
  obtain ⟨ax, sa, ia⟩ := (show A ⊆ X ∧ S ⊆ A ∧ I A by simpa [F] using ha)
  refine ⟨A, sa, ax, ia, fun B bx ib => le_of_not_gt fun lt => ?_⟩
  obtain ⟨x, hx, hi⟩ := h.aug ia ib lt
  obtain ⟨xb, xa⟩ := mem_sdiff.mp hx
  have := m (insert x A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (bx xb) ax),
    sa.trans (subset_insert _ _), hi⟩)
  simp [xa] at this

def IsRank (I : Finset E → Prop) (r : Finset E → ℤ) :=
  ∀ X A, Largest I X A → r X = A.card

structure Conditions (r : Finset E → ℤ) : Prop where
  bound : ∀ X, 0 ≤ r X ∧ r X ≤ X.card
  mono : ∀ {X Y}, X ⊆ Y → r X ≤ r Y
  sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y

variable {r : Finset E → ℤ}

lemma conditions (h : Rules I) (hr : IsRank I r) : Conditions r := by
  have pick := fun X : Finset E => extend h h.empty (empty_subset X)
  have lower : ∀ {X A}, A ⊆ X → I A → (A.card : ℤ) ≤ r X := by
    intro X A ax ia
    obtain ⟨B, _, b⟩ := pick X
    rw [hr X B b]
    exact_mod_cast b.2.2 A ax ia
  constructor
  · intro X
    obtain ⟨A, _, a⟩ := pick X
    rw [hr X A a]
    exact ⟨by positivity, by exact_mod_cast card_le_card a.1⟩
  · intro X Y xy
    obtain ⟨A, _, a⟩ := pick X
    rw [hr X A a]
    exact lower (a.1.trans xy) a.2.1
  · intro X Y
    obtain ⟨A, _, a⟩ := pick (X ∩ Y)
    obtain ⟨B, ab, b⟩ := extend h a.2.1 (a.1.trans (show X ∩ Y ⊆ X ∪ Y by grind))
    rw [hr _ _ b, hr _ _ a]
    have bx := lower (A := B ∩ X) inter_subset_right (h.down inter_subset_left b.2.1)
    have by' := lower (A := B ∩ Y) inter_subset_right (h.down inter_subset_left b.2.1)
    have k := card_union_add_card_inter (B ∩ X) (B ∩ Y)
    have bu := b.1
    have ai := a.1
    rw [show (B ∩ X) ∪ (B ∩ Y) = B by ext; grind] at k
    have := card_le_card (show A ⊆ (B ∩ X) ∩ (B ∩ Y) by grind)
    omega

lemma flat (h : Conditions r) (A X : Finset E) (p : ∀ x ∈ X, r (insert x A) = r A) :
    r (A ∪ X) = r A := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    rw [union_insert]
    by_cases hx : x ∈ A ∪ S
    · rw [insert_eq_of_mem hx, ih (fun y hy => p y (by simp [hy]))]
    have prev := ih (fun y hy => p y (by simp [hy]))
    have k := h.sub (A ∪ S) (insert x A)
    rw [show (A ∪ S) ∪ insert x A = insert x (A ∪ S) by ext; grind,
      show (A ∪ S) ∩ insert x A = A by ext; grind, prev, p x (by simp)] at k
    have := h.mono (show A ⊆ insert x (A ∪ S) by grind)
    omega

def full (r : Finset E → ℤ) (A : Finset E) := r A = A.card

lemma rules (h : Conditions r) : Rules (full r) := by
  constructor
  · simpa [full] using le_antisymm (h.bound ∅).2 (by simpa using (h.bound ∅).1)
  · intro A B ab hb
    unfold full at *
    have k := h.sub A (B \ A)
    rw [show A ∪ (B \ A) = B by ext; grind, hb] at k
    have := (h.bound (A ∩ (B \ A))).1
    have := (h.bound (B \ A)).2
    have := (h.bound A).2
    have := card_sdiff_of_subset ab
    have := card_le_card ab
    omega
  · intro A B a b lt
    unfold full at *
    by_contra! no
    have eq := flat h A B (by
      intro x hx
      by_cases xa : x ∈ A
      · rw [insert_eq_of_mem xa]
      have := no x (mem_sdiff.mpr ⟨hx, xa⟩)
      have := (h.bound (insert x A)).2
      have := h.mono (subset_insert x A)
      have := card_insert_of_notMem xa
      omega)
    have := h.mono (subset_union_right (s₁ := A) (s₂ := B))
    omega

lemma recover (h : Conditions r) : IsRank (full r) r := by
  intro X A a
  obtain ⟨ax, ha, m⟩ := a
  unfold full at *
  have eq := flat h A X (by
    intro x hx
    by_cases xa : x ∈ A
    · rw [insert_eq_of_mem xa]
    have k := m (insert x A) (insert_subset hx ax)
    have := (h.bound (insert x A)).2
    have := h.mono (subset_insert x A)
    have := card_insert_of_notMem xa
    omega)
  rwa [union_eq_right.mpr ax, ha] at eq

lemma uniqueRank (h : Rules I) (hr : IsRank I r) : I = full r := by
  funext X
  apply propext
  constructor
  · intro ix
    exact hr X X ⟨Subset.rfl, ix, fun _ s _ => card_le_card s⟩
  · intro fx
    obtain ⟨A, _, a⟩ := extend h h.empty (empty_subset X)
    have := hr X A a
    unfold full at fx
    rw [← eq_of_subset_of_card_le a.1 (by omega)]; exact a.2.1

/-- comb.matroids.rank.proof -/
theorem characterization (r : Finset E → ℤ) :
    (∀ I, Rules I → IsRank I r → Conditions r) ∧
    (Conditions r → (∀ A X, (∀ x ∈ X, r (insert x A) = r A) → r (A ∪ X) = r A) ∧
      Rules (full r) ∧ IsRank (full r) r ∧ ∀ I, Rules I → IsRank I r → I = full r) :=
  ⟨fun _ => conditions, fun h => ⟨flat h, rules h, recover h, fun _ => uniqueRank⟩⟩

end Arche.Lessons.Matroids.Rank
