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
  have n₁ : i.val ≠ m+1 := fun e => h.1 (Fin.ext e)
  have n₂ : i.val ≠ m+2 := fun e => n (Fin.ext e)
  omega

private def flip (i j : Pos m) : Pos m :=
  if _ : j.val ≤ i.val then j else ⟨m+3+i.val-j.val, by omega⟩

private lemma flip_val (i j : Pos m) :
    (flip i j).val = if j.val ≤ i.val then j.val else m+3+i.val-j.val := by
  unfold flip
  split <;> simp_all

private lemma reverse_twice (i j : Pos m) : flip i (flip i j) = j := by
  apply Fin.ext
  simp only [flip_val]
  split_ifs <;> omega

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
    simp only [flip_val]
    split_ifs <;> omega
  · rw [show flip i j = i by apply Fin.ext; rw [flip_val]; split <;> omega,
        show flip i k = last m by apply Fin.ext; rw [flip_val]; change _ = m+2; split <;> omega]
    exact h.2.symm
  · apply SimpleGraph.Adj.symm
    apply p.property.2.2
    simp only [flip_val]
    split_ifs <;> omega

private def turn (p : Path G u v m) (i : Pos m)
    (h : Allowed p i) (hi : i ≠ 0) : Path G u v m := by
  refine ⟨(reversal i).trans p.val, ?_, ?_, reverse_step p i h⟩
  · change p.val (flip i 0) = u
    rw [flip, dif_pos (by simp)]
    exact p.property.1
  · change p.val (flip i 1) = v
    have e : (1 : Pos m).val = 1 := by simp
    have nn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [flip, dif_pos (by omega)]
    exact p.property.2.1

private lemma unused (p : Path G u v m) (i : Pos m)
    (h : Allowed p i) (hi : i ≠ 0) : Allowed (turn p i h hi) i := by
  refine ⟨h.1, ?_⟩
  change G.Adj (p.val (flip i (last m))) (p.val (flip i i))
  apply SimpleGraph.Adj.symm
  apply p.property.2.2
  have := index_lt p i h
  simp only [flip_val,last]
  split_ifs <;> omega

private def partner (d : Door G u v m) : Door G u v m :=
  ⟨⟨(turn d.val.val.1 d.val.val.2 d.val.property d.property, d.val.val.2),
    unused _ _ d.val.property d.property⟩, d.property⟩

private lemma twice (d : Door G u v m) : partner (partner d) = d := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ rfl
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
  have hv := congrArg Fin.val h
  simp only [flip_val,last] at hv
  split at hv <;> omega

private lemma even_pairing {α : Type*} [Fintype α] (f : α → α)
    (tw : ∀ a, f (f a) = a) (ne : ∀ a, f a ≠ a) : Even (Fintype.card α) := by
  have h : ∑ _ : α, (1 : ZMod 2) = 0 :=
    sum_ninvolution f (fun _ => by decide) (fun a _ => ne a) (fun _ => mem_univ _) tw
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  simpa using h

abbrev Cycle (G : SimpleGraph V) (u v : V) (m : ℕ) :=
  {p : Path G u v m // Closes p}

private def closedTicket :
    {t : Ticket G u v m // t.val.2 = 0} ≃ Cycle G u v m where
  toFun t := ⟨t.val.val.1, by
    have h := t.val.property.2
    rw [t.property] at h
    exact h⟩
  invFun p := ⟨⟨(p.val,0), by
    refine ⟨?_, p.property⟩
    intro e
    have h := congrArg Fin.val e
    simp [prev] at h⟩,rfl⟩
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl t.property.symm
  right_inv _ := rfl

variable [Fintype V] [DecidableRel G.Adj]

private lemma two (reg : G.IsRegularOfDegree 3) (p : Path G u v m) :
    Fintype.card {i // Allowed p i} = 2 := by
  let endpt := p.val (last m)
  let A := univ.filter (fun i => G.Adj endpt (p.val i))
  have card : A.card = 3 := by
    have e : {i // G.Adj endpt (p.val i)} ≃ G.neighborSet endpt :=
      Equiv.subtypeEquivOfSubtype p.val
    have h := Fintype.card_congr e
    rw [SimpleGraph.card_neighborSet_eq_degree, reg.degree_eq, Fintype.card_subtype] at h
    exact h
  have he : univ.filter (Allowed p) = A.erase (prev m) := by
    ext i
    simp [Allowed,A,endpt]
  have hp : prev m ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(p.property.2.2 (prev m) (last m) rfl).symm⟩
  rw [Fintype.card_subtype,he,card_erase_of_mem hp,card]

theorem even_cycles (reg : G.IsRegularOfDegree 3) (u v : V) (m : ℕ) :
    Even (Fintype.card (Cycle G u v m)) := by
  have total : Fintype.card (Ticket G u v m) = Fintype.card (Path G u v m) * 2 := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (Allowed (G := G) (u := u) (v := v) (m := m))), Fintype.card_sigma]
    simp [two reg]
  have split := Fintype.card_congr (Equiv.sumCompl (fun t : Ticket G u v m => t.val.2 = 0))
  rw [Fintype.card_sum, Fintype.card_congr closedTicket, total] at split
  have ev : Even (Fintype.card (Door G u v m)) := even_pairing partner twice different
  change Fintype.card (Cycle G u v m) + Fintype.card (Door G u v m) = _ at split
  rw [even_iff_two_dvd] at ev ⊢
  omega
