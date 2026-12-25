import Arche.Developments.NinePlayers.Claim1

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim6

/-!
Certificate for the claim `m6` of `dev.geo.infinity.height.two-rails`, stated in the section
"Thirteen players" and its pause.

The nine players and their timetable `table` are those of the reading `nine-players`; the rows are
Monday, Tuesday, Wednesday, Thursday. The timetable of both pages is the same.
-/

open Arche.Developments.NinePlayers.Claim1 (Player table)

/-- The thirteen people: the nine players, and one host for each evening. -/
abbrev Person := Player ⊕ Fin 4

/-- The thirteen tables: `some (e, i)` is the table `i` of the evening `e`, and `none` is the table
of the hosts. -/
abbrev Table := Option (Fin 4 × Fin 3)

/-- The people at a table: three players and the host of the evening, or the four hosts. -/
def people : Table → Finset Person
  | some x => insert (Sum.inr x.1) ((table x.1 x.2).image Sum.inl)
  | none => Finset.univ.image Sum.inr

/-- What is left of the table `S` when the people of the table `T` are sent home. -/
def left (T S : Table) : Finset Person := people S \ people T

theorem four : ∀ S, (people S).card = 4 := by decide +kernel

theorem join : ∀ p q, p ≠ q → ∃! S, p ∈ people S ∧ q ∈ people S := by
  simp only [ExistsUnique]; decide +kernel

theorem meet : ∀ S T, S ≠ T → (people S ∩ people T).card = 1 := by decide +kernel

theorem three_tables : ∀ T, ∀ h ∈ people T,
    (Finset.univ.filter fun S => S ≠ T ∧ h ∈ people S).card = 3 := by decide +kernel

/-- Two different tables have no two different people in common. -/
theorem one {S S' : Table} (n : S ≠ S') {p q : Person} (a : p ∈ people S) (b : p ∈ people S')
    (c : q ∈ people S) (d : q ∈ people S') : p = q := by
  by_contra e
  exact n ((join p q e).unique ⟨a, c⟩ ⟨b, d⟩)

/-- Two different tables have exactly one person in common. -/
theorem common {S T : Table} (n : S ≠ T) : ∃! p, p ∈ people S ∧ p ∈ people T := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (meet S T n)
  have k : ∀ q, q ∈ people S ∧ q ∈ people T ↔ q = p := fun q => by
    rw [← Finset.mem_inter, hp, Finset.mem_singleton]
  exact ⟨p, (k p).2 rfl, fun q => (k q).1⟩

/-- The claim `m6`. -/
theorem certificate :
    -- 13 people, 13 tables, four people at each table
    (Fintype.card Person = 13 ∧ Fintype.card Table = 13 ∧ Function.Injective people ∧
      ∀ S, (people S).card = 4) ∧
    -- each host is at the three tables of his evening and at the table of the hosts
    (∀ (e : Fin 4) (S : Table), Sum.inr e ∈ people S ↔ S = none ∨ ∃ i, S = some (e, i)) ∧
    -- the players at the old tables are those of the timetable
    (∀ (p : Player) (S : Table), Sum.inl p ∈ people S ↔
      ∃ e i, S = some (e, i) ∧ p ∈ table e i) ∧
    -- any two people are at exactly one table, any two tables have exactly one person in common
    (∀ p q, p ≠ q → ∃! S, p ∈ people S ∧ q ∈ people S) ∧
    (∀ S T, S ≠ T → ∃! p, p ∈ people S ∧ p ∈ people T) ∧
    -- now the four people of any one table `T` are sent home
    ∀ T : Table,
      -- nine people are left; at `T` there is nobody; there are 12 other tables, each with three
      -- of the nine people, and each has lost exactly one person
      ((Finset.univ \ people T).card = 9 ∧ left T T = ∅ ∧
        Fintype.card {S : Table // S ≠ T} = 12 ∧
        (∀ S, left T S ⊆ Finset.univ \ people T) ∧
        (∀ S, S ≠ T → (left T S).card = 3) ∧
        ∀ S, S ≠ T → ∃! h, h ∈ people T ∧ h ∈ people S) ∧
      -- any two of the nine people meet at exactly one of the 12 tables
      (∀ p q, p ∉ people T → q ∉ people T → p ≠ q →
        ∃! S, S ≠ T ∧ p ∈ left T S ∧ q ∈ left T S) ∧
      -- two tables that have lost the same person have nobody in common, and two tables that have
      -- lost different people still have exactly one person in common
      (∀ S S', S ≠ T → S' ≠ T → S ≠ S' → ∀ h ∈ people T, h ∈ people S → h ∈ people S' →
        Disjoint (left T S) (left T S')) ∧
      (∀ S S', S ≠ T → S' ≠ T → ∀ h ∈ people T, ∀ h' ∈ people T, h ≠ h' → h ∈ people S →
        h' ∈ people S' → ∃! p, p ∈ left T S ∧ p ∈ left T S') ∧
      -- for each of the four people sent home there are three tables that have lost this person,
      -- and each of the nine people is at exactly one of these three
      ((people T).card = 4 ∧ ∀ h ∈ people T,
        (Finset.univ.filter fun S => S ≠ T ∧ h ∈ people S).card = 3 ∧
        ∀ p, p ∉ people T → ∃! S, S ≠ T ∧ h ∈ people S ∧ p ∈ left T S) := by
  refine ⟨⟨by decide, by decide, fun S T h => ?_, four⟩, by decide +kernel, ?_, join,
    fun S T n => common n, fun T => ⟨⟨?_, by simp [left], ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, four T, ?_⟩⟩
  · by_contra n
    have a := meet S T n
    rw [h, Finset.inter_self, four] at a
    omega
  · rintro p (_ | ⟨e, i⟩) <;> simp [people]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), four]; decide
  · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; decide
  · exact fun S => Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl
  · intro S n
    have a := Finset.card_sdiff_add_card_inter (people S) (people T)
    rw [meet S T n, four] at a
    exact Nat.succ.inj a
  · exact fun S n => common n.symm
  · intro p q hp hq pq
    obtain ⟨S, ⟨a, b⟩, u⟩ := join p q pq
    simp only [left, Finset.mem_sdiff]
    exact ⟨S, ⟨fun e => hp (e ▸ a), ⟨a, hp⟩, b, hq⟩, fun S' h => u S' ⟨h.2.1.1, h.2.2.1⟩⟩
  · intro S S' _ _ n h hT a b
    rw [Finset.disjoint_left]
    simp only [left, Finset.mem_sdiff]
    rintro p ⟨c, k⟩ ⟨d, -⟩
    exact k (one n a b c d ▸ hT)
  · intro S S' n n' h hT h' hT' hh a b
    have ne : S ≠ S' := fun e => hh (one n a hT (e ▸ b) hT')
    obtain ⟨p, ⟨c, d⟩, u⟩ := common ne
    have k : p ∉ people T := fun k => hh ((one n a hT c k).trans (one n' d k b hT'))
    simp only [left, Finset.mem_sdiff]
    exact ⟨p, ⟨⟨c, k⟩, d, k⟩, fun q h => u q ⟨h.1.1, h.2.1⟩⟩
  · intro h hT
    refine ⟨three_tables T h hT, fun p hp => ?_⟩
    obtain ⟨S, ⟨a, b⟩, u⟩ := join h p (fun e => hp (e ▸ hT))
    simp only [left, Finset.mem_sdiff]
    exact ⟨S, ⟨fun e => hp (e ▸ b), a, b, hp⟩, fun S' h => u S' ⟨h.2.1, h.2.2.1⟩⟩

end Arche.Developments.TwoRails.Claim6
