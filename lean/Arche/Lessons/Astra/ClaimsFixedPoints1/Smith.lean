import Mathlib
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsFixedPoints1.Smith
open Finset
noncomputable section
open scoped Classical

variable {V : Type*} {m : ℕ} {G : SimpleGraph V} {u v : V}

abbrev Pos (m : ℕ) := Fin (m + 3)
def last (m : ℕ) : Pos m := ⟨m+2, by omega⟩
def prev (m : ℕ) : Pos m := ⟨m+1, by omega⟩

/-- All vertices exactly once, beginning with u,v. The order is the
orientation of the given road. It is not a choice made for each cycle. -/
abbrev Path (G : SimpleGraph V) (u v : V) (m : ℕ) :=
  {p : Pos m ≃ V // p 0 = u ∧ p 1 = v ∧
    ∀ i j : Pos m, i.val + 1 = j.val → G.Adj (p i) (p j)}

def Closes (p : Path G u v m) : Prop := G.Adj (p.val (last m)) (p.val 0)

/-- The possible extra edge from the end of the path, indexed by its
other endpoint's position. The penultimate vertex is already used. -/
def Allowed (p : Path G u v m) (i : Pos m) : Prop :=
  i ≠ prev m ∧ G.Adj (p.val (last m)) (p.val i)

abbrev Ticket (G : SimpleGraph V) (u v : V) (m : ℕ) :=
  {t : Path G u v m × Pos m // Allowed t.1 t.2}

abbrev Door (G : SimpleGraph V) (u v : V) (m : ℕ) :=
  {t : Ticket G u v m // t.val.2 ≠ 0}

private lemma index_lt (p : Path G u v m) (i : Pos m) (h : Allowed p i) :
    i.val < m+1 := by
  have n : i ≠ last m := by
    intro e
    exact h.2.ne (congrArg p.val e.symm)
  have := h.1
  unfold last at n
  unfold prev at this
  omega

private def flip (i j : Pos m) : Pos m :=
  if j.val ≤ i.val then j else ⟨m+3+i.val-j.val, by omega⟩

private lemma reverse_twice (i j : Pos m) : flip i (flip i j) = j := by
  apply Fin.ext
  unfold flip
  split_ifs <;> simp only <;> omega

private def reversal (i : Pos m) : Equiv.Perm (Pos m) where
  toFun := flip i
  invFun := flip i
  left_inv := reverse_twice i
  right_inv := reverse_twice i

private lemma reverse_step (p : Path G u v m) (i : Pos m)
    (h : Allowed p i) (j k : Pos m) (next : j.val+1 = k.val) :
    G.Adj (p.val (flip i j)) (p.val (flip i k)) := by
  rcases lt_trichotomy j.val i.val with lt|eq|gt
  · apply p.property.2.2
    unfold flip
    split_ifs <;> simp only <;> omega
  · rw [show flip i j = i by apply Fin.ext; unfold flip; split <;> simp only <;> omega,
        show flip i k = last m by apply Fin.ext; unfold flip last; split <;> simp only <;> omega]
    exact h.2.symm
  · apply SimpleGraph.Adj.symm
    apply p.property.2.2
    unfold flip
    split_ifs <;> simp only <;> omega

private def turn (p : Path G u v m) (i : Pos m)
    (h : Allowed p i) (hi : i ≠ 0) : Path G u v m := by
  refine ⟨(reversal i).trans p.val, ?_, ?_, reverse_step p i h⟩
  · change p.val (flip i 0) = u
    rw [flip, if_pos (by simp)]
    exact p.property.1
  · change p.val (flip i 1) = v
    have e : (1 : Pos m).val = 1 := by simp [Pos]
    rw [flip, if_pos (by omega)]
    exact p.property.2.1

private lemma unused (p : Path G u v m) (i : Pos m)
    (h : Allowed p i) (hi : i ≠ 0) : Allowed (turn p i h hi) i := by
  refine ⟨h.1, ?_⟩
  change G.Adj (p.val (flip i (last m))) (p.val (flip i i))
  apply SimpleGraph.Adj.symm
  apply p.property.2.2
  have := index_lt p i h
  unfold flip last
  split_ifs <;> simp only <;> omega

private def partner (d : Door G u v m) : Door G u v m :=
  ⟨⟨(turn d.val.val.1 d.val.val.2 d.val.property d.property, d.val.val.2),
    unused _ _ d.val.property d.property⟩, d.property⟩

private lemma twice (d : Door G u v m) : partner (partner d) = d := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext _ rfl
  apply Subtype.ext
  apply Equiv.ext
  intro j
  change d.val.val.1.val (flip d.val.val.2 (flip d.val.val.2 j)) = _
  rw [reverse_twice]
  rfl

private lemma different (d : Door G u v m) : partner d ≠ d := by
  intro e
  have eq := congrArg (fun x : Door G u v m => x.val.val.1.val (last m)) e
  have h : flip d.val.val.2 (last m) = last m := d.val.val.1.val.injective eq
  have := index_lt _ _ d.val.property
  unfold flip last at h
  split at h <;> simp only at h <;> omega

private lemma even_pairing {α : Type*} [Fintype α] (f : α → α)
    (tw : ∀ a, f (f a) = a) (ne : ∀ a, f a ≠ a) : Even (Fintype.card α) := by
  have h : ∑ _ : α, (1 : ZMod 2) = 0 :=
    sum_ninvolution f (fun _ => by decide) (fun a _ => ne a) (fun _ => mem_univ _) tw
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  simpa using h

#check Equiv.subtypeProdEquivSigmaSubtype
#check Finset.card_filter_add_card_filter_not
#check Fintype.card_subtype_compl
#check Fintype.card_subtype_add_card_subtype_neg
#check Equiv.sumCompl
#check Equiv.sumComplSymm
#check Nat.card_sigma
