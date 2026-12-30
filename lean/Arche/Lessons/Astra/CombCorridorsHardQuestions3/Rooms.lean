import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions3.Rooms

open scoped Classical

variable {k : ℕ} {V : Type*} {G : SimpleGraph V} {u v : V}

abbrev Room (k : ℕ) (G : SimpleGraph V) (u v : V) :=
  {e : Fin (k + 3) ≃ V // e 0 = u ∧ e 1 = v ∧
    ∀ i j, j.val = i.val + 1 → G.Adj (e i) (e j)}

def last (k : ℕ) : Fin (k + 3) := ⟨k + 2, by omega⟩
def previous (k : ℕ) : Fin (k + 3) := ⟨k + 1, by omega⟩

abbrev ClosedRoom (k : ℕ) (G : SimpleGraph V) (u v : V) :=
  {p : Room k G u v // G.Adj (p.val (last k)) u}

abbrev DoorChoice (p : Room k G u v) :=
  {j : Fin (k + 3) // 0 < j.val ∧ j.val + 2 < k + 3 ∧
    G.Adj (p.val (last k)) (p.val j)}

private def reverseTail (j i : Fin (k + 3)) : Fin (k + 3) :=
  if h : i.val ≤ j.val then i else ⟨k + 3 + j.val - i.val, by omega⟩

private theorem reverse_before {j i : Fin (k + 3)} (h : i.val ≤ j.val) :
    reverseTail j i = i := dite_eq_left h

private theorem reverse_after {j i : Fin (k + 3)} (h : j.val < i.val) :
    (reverseTail j i).val = k + 3 + j.val - i.val := by
  simp [reverseTail, Nat.not_le.mpr h]

private theorem reverse_twice (j : Fin (k + 3)) : Function.Involutive (reverseTail j) := by
  intro i
  by_cases h : i.val ≤ j.val
  · rw [reverse_before h, reverse_before h]
  · have hi : j.val < i.val := by omega
    have hr := reverse_after hi
    have hb : j.val < (reverseTail j i).val := by omega
    apply Fin.ext
    rw [reverse_after hb, hr]
    omega

private def following (j : Fin (k + 3)) (h : j.val + 2 < k + 3) : Fin (k + 3) :=
  ⟨j.val + 1, by omega⟩

private theorem reverse_last (j : Fin (k + 3)) (h : j.val + 2 < k + 3) :
    reverseTail j (last k) = following j h := by
  have hb : j.val < (last k).val := by change j.val < k + 2; omega
  apply Fin.ext
  rw [reverse_after hb]
  change k + 3 + j.val - (k + 2) = j.val + 1
  omega

private theorem reverse_following (j : Fin (k + 3)) (h : j.val + 2 < k + 3) :
    reverseTail j (following j h) = last k := by
  rw [← reverse_last j h]
  exact reverse_twice j (last k)

def rotate (p : Room k G u v) (d : DoorChoice p) : Room k G u v := by
  let e := ((reverse_twice d.val).toPerm _).trans p.val
  have h0 : (0 : Fin (k + 3)).val ≤ d.val.val := Nat.zero_le _
  have h1 : (1 : Fin (k + 3)).val ≤ d.val.val := by
    change 1 ≤ d.val.val
    exact d.property.1
  refine ⟨e, ?_, ?_, ?_⟩
  · change p.val (reverseTail d.val 0) = u
    rw [reverse_before h0]
    exact p.property.1
  · change p.val (reverseTail d.val 1) = v
    rw [reverse_before h1]
    exact p.property.2.1
  · intro i j hij
    change G.Adj (p.val (reverseTail d.val i)) (p.val (reverseTail d.val j))
    by_cases hj : j.val ≤ d.val.val
    · have hi : i.val ≤ d.val.val := by omega
      rw [reverse_before hi, reverse_before hj]
      exact p.property.2.2 i j hij
    by_cases hi : i.val ≤ d.val.val
    · have heq : i = d.val := Fin.ext (by omega)
      have hn : j = following d.val d.property.2.1 := Fin.ext (by
        change j.val = d.val.val + 1
        omega)
      rw [reverse_before hi, heq, hn, reverse_following]
      exact d.property.2.2.symm
    · have hia : d.val.val < i.val := by omega
      have hja : d.val.val < j.val := by omega
      apply SimpleGraph.Adj.symm
      apply p.property.2.2
      rw [reverse_after hia, reverse_after hja]
      omega

private theorem rotate_end (p : Room k G u v) (d : DoorChoice p) :
    (rotate p d).val (last k) = p.val (following d.val d.property.2.1) := by
  change p.val (reverseTail d.val (last k)) = _
  rw [reverse_last]

private def returnDoor (p : Room k G u v) (d : DoorChoice p) : DoorChoice (rotate p d) := by
  refine ⟨d.val, d.property.1, d.property.2.1, ?_⟩
  rw [rotate_end]
  change G.Adj _ (p.val (reverseTail d.val d.val))
  rw [reverse_before (Nat.le_refl _)]
  exact (p.property.2.2 d.val (following d.val d.property.2.1) rfl).symm

private theorem rotate_return (p : Room k G u v) (d : DoorChoice p) :
    rotate (rotate p d) (returnDoor p d) = p := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change p.val (reverseTail d.val (reverseTail d.val i)) = p.val i
  rw [reverse_twice]

private theorem rotate_ne (p : Room k G u v) (d : DoorChoice p) : rotate p d ≠ p := by
  intro heq
  have h := rotate_end p d
  rw [heq] at h
  have hidx := congrArg Fin.val (p.val.injective h)
  change k + 2 = d.val.val + 1 at hidx
  have := d.property.2.1
  omega

private theorem rotate_injective (p : Room k G u v) : Function.Injective (rotate p) := by
  intro d e h
  have he := congrArg (fun q : Room k G u v => q.val (last k)) h
  rw [rotate_end, rotate_end] at he
  have hi := congrArg Fin.val (p.val.injective he)
  change d.val.val + 1 = e.val.val + 1 at hi
  exact Subtype.ext (Fin.ext (by omega))

def roomGraph (k : ℕ) (G : SimpleGraph V) (u v : V) : SimpleGraph (Room k G u v) where
  Adj p q := ∃ d : DoorChoice p, rotate p d = q
  symm := ⟨by
    rintro p _ ⟨d, rfl⟩
    exact ⟨returnDoor p d, rotate_return p d⟩⟩
  loopless := ⟨by
    rintro p ⟨d, hd⟩
    exact rotate_ne p d hd⟩

noncomputable instance [Finite V] : Fintype (Room k G u v) := Fintype.ofFinite _
noncomputable instance [Finite V] : Fintype (ClosedRoom k G u v) := Fintype.ofFinite _
noncomputable instance (p : Room k G u v) : Fintype (DoorChoice p) := Fintype.ofFinite _

private noncomputable def doorNeighbors (p : Room k G u v) :
    DoorChoice p ≃ (roomGraph k G u v).neighborSet p :=
  Equiv.ofBijective (fun d => ⟨rotate p d, ⟨d, rfl⟩⟩)
    ⟨fun _ _ h => rotate_injective p (congrArg Subtype.val h),
     by rintro ⟨_, d, rfl⟩; exact ⟨d, rfl⟩⟩

variable [Fintype V]

private noncomputable def availableNeighbors (p : Room k G u v) :
    Finset V :=
  ((G.neighborFinset (p.val (last k))).erase (p.val (previous k))).erase u

private theorem available_iff (p : Room k G u v) (j : Fin (k + 3)) :
    p.val j ∈ availableNeighbors p ↔
      0 < j.val ∧ j.val + 2 < k + 3 ∧ G.Adj (p.val (last k)) (p.val j) := by
  classical
  have h := p.property.1
  simp only [availableNeighbors, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  simp only [← h, p.val.injective.ne_iff]
  constructor
  · rintro ⟨h0, hp, ha⟩
    have hl : j ≠ last k := by
      intro hj
      rw [hj] at ha
      exact G.loopless.irrefl _ ha
    have hp' : j.val ≠ k + 1 := fun hv => hp (Fin.ext hv)
    have hl' : j.val ≠ k + 2 := fun hv => hl (Fin.ext hv)
    have h0' : j.val ≠ 0 := fun hv => h0 (Fin.ext hv)
    exact ⟨by omega, by omega, ha⟩
  · rintro ⟨h0, hp, ha⟩
    refine ⟨fun h => ?_, fun h => ?_, ha⟩
    · have hv := congrArg Fin.val h
      change j.val = 0 at hv
      omega
    · have hv := congrArg Fin.val h
      change j.val = k + 1 at hv
      omega

private noncomputable def doorEquiv (p : Room k G u v) :
    DoorChoice p ≃ (availableNeighbors p : Set V) :=
  Equiv.ofBijective (fun d => ⟨p.val d.val, (available_iff p d.val).mpr d.property⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (p.val.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    let j := p.val.symm x
    have he : p.val j = x := p.val.apply_symm_apply x
    have hj : p.val j ∈ availableNeighbors p := he ▸ hx
    exact ⟨⟨j, (available_iff p j).mp hj⟩, Subtype.ext he⟩)

theorem degree_eq (p : Room k G u v) :
    (roomGraph k G u v).degree p =
      if G.Adj (p.val (last k)) u then G.degree (p.val (last k)) - 2
      else G.degree (p.val (last k)) - 1 := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (doorNeighbors p),
    Fintype.card_congr (doorEquiv p)]
  have hc : Fintype.card (availableNeighbors p : Set V) = (availableNeighbors p).card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  rw [hc]
  have hp : p.val (previous k) ∈ G.neighborFinset (p.val (last k)) :=
    (G.mem_neighborFinset _ _).mpr (p.property.2.2 (previous k) (last k) rfl).symm
  have hne : u ≠ p.val (previous k) := by
    simp only [← p.property.1, p.val.injective.ne_iff]
    intro h
    have hv := congrArg Fin.val h
    change 0 = k + 1 at hv
    omega
  unfold availableNeighbors
  by_cases hu : G.Adj (p.val (last k)) u
  · have hm : u ∈ (G.neighborFinset (p.val (last k))).erase (p.val (previous k)) :=
      Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset _ _).mpr hu⟩
    rw [ite_eq_left hu, Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hp,
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  · have hn : u ∉ (G.neighborFinset (p.val (last k))).erase (p.val (previous k)) :=
      fun h => hu ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h))
    rw [ite_eq_right hu, Finset.erase_eq_of_notMem hn, Finset.card_erase_of_mem hp,
      SimpleGraph.card_neighborFinset_eq_degree]

theorem odd_iff_closed
    (ho : ∀ w, w ≠ u → w ≠ v → Odd (G.degree w)) (p : Room k G u v) :
    Odd ((roomGraph k G u v).degree p) ↔ G.Adj (p.val (last k)) u := by
  classical
  have hu : p.val (last k) ≠ u := by
    simp only [← p.property.1, p.val.injective.ne_iff]
    intro h
    have hv := congrArg Fin.val h
    change k + 2 = 0 at hv
    omega
  have hv : p.val (last k) ≠ v := by
    simp only [← p.property.2.1, p.val.injective.ne_iff]
    intro h
    have he := congrArg Fin.val h
    change k + 2 = 1 at he
    omega
  have hodd := ho _ hu hv
  simp only [Nat.odd_iff] at hodd ⊢
  have hp : p.val (previous k) ∈ G.neighborFinset (p.val (last k)) :=
    (G.mem_neighborFinset _ _).mpr (p.property.2.2 (previous k) (last k) rfl).symm
  have hne : u ≠ p.val (previous k) := by
    simp only [← p.property.1, p.val.injective.ne_iff]
    intro h
    have he := congrArg Fin.val h
    change 0 = k + 1 at he
    omega
  rw [degree_eq]
  by_cases ha : G.Adj (p.val (last k)) u
  · have hpair : {u, p.val (previous k)} ⊆ G.neighborFinset (p.val (last k)) :=
      Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,
        Finset.singleton_subset_iff.mpr hp⟩
    have hcard := Finset.card_le_card hpair
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    rw [ite_eq_left ha, iff_true_intro ha]
    have he := Nat.sub_add_cancel hcard
    have hm := congrArg (· % 2) he
    rw [Nat.add_mod] at hm
    simp only [Nat.reduceMod, Nat.add_zero, Nat.mod_mod] at hm
    exact iff_true_intro (hm.trans hodd)
  · have hcard := Finset.card_pos.mpr ⟨_, hp⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    rw [ite_eq_right ha, iff_false_intro ha]
    apply iff_false_intro
    intro he
    have hm := congrArg (· % 2) (Nat.sub_add_cancel hcard)
    rw [Nat.add_mod, he] at hm
    change 0 = _ at hm
    omega

theorem even_closedRooms
    (ho : ∀ w, w ≠ u → w ≠ v → Odd (G.degree w)) :
    Even (Fintype.card (ClosedRoom k G u v)) := by
  classical
  have h := (roomGraph k G u v).even_card_odd_degree_vertices
  rw [show (Finset.univ.filter fun p => Odd ((roomGraph k G u v).degree p)) =
      (Finset.univ.filter fun p : Room k G u v => G.Adj (p.val (last k)) u) by
        ext p
        simp [odd_iff_closed ho]] at h
  have hc : Fintype.card (ClosedRoom k G u v) = _ :=
    Fintype.card_of_subtype
      (Finset.univ.filter fun p : Room k G u v => G.Adj (p.val (last k)) u)
      (by intro p; simp)
  rwa [hc]

end Arche.Lessons.Astra.CombCorridorsHardQuestions3.Rooms
