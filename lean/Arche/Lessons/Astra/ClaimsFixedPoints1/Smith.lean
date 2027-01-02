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
    rw [flip, dite_eq_left (by simp)]
    exact p.property.1
  · change p.val (flip i 1) = v
    have e : (1 : Pos m).val = 1 := by simp
    have nn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [flip, dite_eq_left (by omega)]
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

section Counting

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
end Counting

/-- Consecutive positions on the cycle, including the closing edge. -/
def Near (i j : Pos m) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = m+2 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = m+2)

/-- A round trip is recorded as a set of unordered roads. -/
def roads (p : Cycle G u v m) : Set (Sym2 V) :=
  {e | ∃ i j, Near i j ∧ s(p.val.val i, p.val.val j) = e}

private lemma membership (p : Cycle G u v m) (x y : V) :
    s(x, y) ∈ roads p ↔ Near (p.val.val.symm x) (p.val.val.symm y) := by
  constructor
  · rintro ⟨i,j,h,e⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa using h
    · simp only [Equiv.symm_apply_apply]
      unfold Near at *
      omega
  · exact fun h => ⟨_,_,h,by simp⟩

private lemma roads_valid (p : Cycle G u v m) :
    s(u,v) ∈ roads p ∧ roads p ⊆ G.edgeSet := by
  constructor
  · refine ⟨0,1,Or.inl (by simp),?_⟩
    rw [p.val.property.1,p.val.property.2.1]
  · rintro _ ⟨i,j,h,rfl⟩
    rw [SimpleGraph.mem_edgeSet]
    rcases h with h | h | ⟨a,b⟩ | ⟨a,b⟩
    · exact p.val.property.2.2 i j h
    · exact (p.val.property.2.2 j i h).symm
    · rw [show i = last m from Fin.ext a, show j = 0 from Fin.ext b]
      exact p.property
    · rw [show j = last m from Fin.ext b, show i = 0 from Fin.ext a]
      exact SimpleGraph.Adj.symm p.property

/-- Once the first road is prescribed in one direction, each next
vertex is forced: it is the neighbour other than the previous one. -/
theorem roads_injective : Function.Injective (roads (G := G) (u := u) (v := v) (m := m)) := by
  intro p q e
  have next (i j : Pos m) (h : i.val+1 = j.val) :
      Near (q.val.val.symm (p.val.val i)) (q.val.val.symm (p.val.val j)) := by
    rw [← membership, ← e]
    exact ⟨i,j,Or.inl h,rfl⟩
  have same (k : ℕ) (hk : k < m+3) : p.val.val ⟨k,hk⟩ = q.val.val ⟨k,hk⟩ := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h0 : k = 0
      · subst k
        exact p.val.property.1.trans q.val.property.1.symm
      by_cases h1 : k = 1
      · rw [show (⟨k,hk⟩ : Pos m) = 1 by apply Fin.ext; simp [h1]]
        exact p.val.property.2.1.trans q.val.property.2.1.symm
      let i : Pos m := ⟨k-2,by omega⟩
      let j : Pos m := ⟨k-1,by omega⟩
      let l : Pos m := ⟨k,hk⟩
      have ei : p.val.val i = q.val.val i := ih (k-2) (by omega) i.isLt
      have ej : p.val.val j = q.val.val j := ih (k-1) (by omega) j.isLt
      have nb := next j l (by simp only [j,l]; omega)
      rw [ej, Equiv.symm_apply_apply] at nb
      let a := q.val.val.symm (p.val.val l)
      have ne : a.val ≠ i.val := by
        intro h
        have r : p.val.val l = q.val.val i := (q.val.val.symm_apply_eq).mp (Fin.ext h)
        have eq := congrArg Fin.val (p.val.val.injective (r.trans ei.symm))
        simp only [l,i] at eq
        omega
      change Near j a at nb
      have ha : a = l := by
        apply Fin.ext
        simp only [Near,j] at nb
        simp only [i] at ne
        change a.val = k
        omega
      exact (q.val.val.symm_apply_eq).mp ha
  exact Subtype.ext (Subtype.ext (Equiv.ext fun i => same i.val i.isLt))

/-- The selected road fixes the starting point and direction. An
enumeration beginning this way and closed at its end represents a trip. -/
def trips (G : SimpleGraph V) [Fintype V] (u v : V) : Set (Set (Sym2 V)) :=
  Set.range (roads (G := G) (u := u) (v := v) (m := Fintype.card V - 3))

variable [Fintype V] [DecidableRel G.Adj]

theorem certificate (reg : G.IsRegularOfDegree 3) (d : G.Dart) :
    Fintype.card V - 3 + 3 = Fintype.card V ∧
    (trips G d.fst d.snd).Finite ∧
    (∀ S ∈ trips G d.fst d.snd, d.edge ∈ S ∧ S ⊆ G.edgeSet) ∧
    Even (trips G d.fst d.snd).ncard ∧
    ∀ S ∈ trips G d.fst d.snd, ∃ T ∈ trips G d.fst d.snd, T ≠ S := by
  have size := G.degree_lt_card_verts d.fst
  rw [reg.degree_eq] at size
  have fin : (trips G d.fst d.snd).Finite := Set.finite_range _
  have parity : Even (trips G d.fst d.snd).ncard := by
    unfold trips
    rw [Set.ncard_range_of_injective roads_injective,Nat.card_eq_fintype_card]
    exact even_cycles reg _ _ _
  refine ⟨by omega,fin,?_,parity,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact roads_valid p
  · intro S h
    have pos := (Set.ncard_pos fin).mpr ⟨S,h⟩
    rw [even_iff_two_dvd] at parity
    exact Set.exists_ne_of_one_lt_ncard (by omega) S

end
end Arche.Lessons.Astra.ClaimsFixedPoints1.Smith
