import Arche.Lessons.GeoCoordinates.Plane
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace Arche.Developments.NinePlayers.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.affine.coordinates.nine-players`, stated in the opening and
in the section "Points and lines, and nothing else".

A timetable is a map `T` that gives for each evening `e` and each number `i` of a table the set
`T e i` of the players at this table. Its plane has the players as points and the tables as lines.
Other claims of the reading import the plane `nine` from here.
-/

open Arche.Lessons.GeoCoordinates.Plane

/-- The nine friends. -/
inductive Player
  | A | B | C | D | E | F | G | H | I
  deriving DecidableEq, Fintype

/-- The four other friends. -/
inductive Friend
  | a | b | c | d
  deriving DecidableEq, Fintype

section General
variable {P : Type} {n k : ℕ}

/-- The rules of a timetable, as finite statements about its tables: two different players share
exactly one table, a player who is not at a table has exactly one table disjoint from it, two
different tables are disjoint exactly if they belong to the same evening, and some three players are
at no table together. -/
def Rules (T : Fin n → Fin k → Finset P) : Prop :=
  (∀ p q, p ≠ q → ∃! x : Fin n × Fin k, p ∈ T x.1 x.2 ∧ q ∈ T x.1 x.2) ∧
  (∀ (x : Fin n × Fin k) (p : P), p ∉ T x.1 x.2 →
    ∃! y : Fin n × Fin k, p ∈ T y.1 y.2 ∧ Disjoint (T y.1 y.2) (T x.1 x.2)) ∧
  (∀ x y : Fin n × Fin k, x ≠ y → (Disjoint (T x.1 x.2) (T y.1 y.2) ↔ x.1 = y.1)) ∧
  ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ x : Fin n × Fin k,
    ¬ (p ∈ T x.1 x.2 ∧ q ∈ T x.1 x.2 ∧ r ∈ T x.1 x.2)

/-- The affine plane of a timetable: the points are the players, the lines are the tables. -/
def plane (T : Fin n → Fin k → Finset P) (h : Rules T) : AffinePlane P where
  lines := {l | ∃ e i, l = (T e i : Set P)}
  join p q pq := by
    obtain ⟨x, hx, u⟩ := h.1 p q pq
    refine ⟨T x.1 x.2, ⟨⟨_, _, rfl⟩, hx.1, hx.2⟩, ?_⟩
    rintro _ ⟨⟨e, i, rfl⟩, a, b⟩
    rw [← u (e, i) ⟨a, b⟩]
  playfair := by
    rintro _ ⟨e, i, rfl⟩ p hp
    obtain ⟨y, hy, u⟩ := h.2.1 (e, i) p hp
    refine ⟨T y.1 y.2, ⟨⟨_, _, rfl⟩, hy.1, fun x a b => Finset.disjoint_left.mp hy.2 a b⟩, ?_⟩
    rintro _ ⟨⟨e', i', rfl⟩, a, b⟩
    rw [← u (e', i') ⟨a, Finset.disjoint_left.mpr fun x hx => b x hx⟩]
  triangle := by
    obtain ⟨p, q, r, pq, pr, qr, k⟩ := h.2.2.2
    refine ⟨p, q, r, pq, pr, qr, ?_⟩
    rintro _ ⟨e, i, rfl⟩
    exact k (e, i)

/-- Two tables are parallel exactly if they belong to the same evening. -/
theorem par_iff (T : Fin n → Fin k → Finset P) (h : Rules T) (e e' : Fin n) (i i' : Fin k)
    (inj : ∀ x y : Fin n × Fin k, T x.1 x.2 = T y.1 y.2 → x = y) :
    Par (T e i : Set P) (T e' i') ↔ e = e' := by
  by_cases c : ((e, i) : Fin n × Fin k) = (e', i')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
  · rw [← h.2.2.1 (e, i) (e', i') c, Finset.disjoint_left]
    refine ⟨fun k => ?_, fun k => Or.inr fun x a b => k a b⟩
    rcases k with k | k
    · exact (c (inj _ _ (Finset.coe_injective k))).elim
    · exact fun x a b => k x a b

end General

open Player in
/-- The timetable of the page. The rows are Monday, Tuesday, Wednesday, Thursday. -/
def table : Fin 4 → Fin 3 → Finset Player :=
  ![![{A, B, C}, {D, E, F}, {G, H, I}],
    ![{A, D, G}, {B, E, H}, {C, F, I}],
    ![{A, E, I}, {B, F, G}, {C, D, H}],
    ![{A, F, H}, {B, D, I}, {C, E, G}]]

open Friend in
/-- The timetable for four friends: three evenings with two tables for two. -/
def table₄ : Fin 3 → Fin 2 → Finset Friend :=
  ![![{a, b}, {c, d}], ![{a, c}, {b, d}], ![{a, d}, {b, c}]]

theorem rules : Rules table := by
  simp only [Rules, ExistsUnique]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem rules₄ : Rules table₄ := by
  simp only [Rules, ExistsUnique]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Different numbers belong to different tables. -/
theorem table_inj : ∀ x y : Fin 4 × Fin 3, table x.1 x.2 = table y.1 y.2 → x = y := by
  decide +kernel
theorem table₄_inj : ∀ x y : Fin 3 × Fin 2, table₄ x.1 x.2 = table₄ y.1 y.2 → x = y := by
  decide +kernel

/-- The plane of the timetable for nine. -/
def nine : AffinePlane Player := plane table rules

/-- The plane of the timetable for four. -/
def fourFriends : AffinePlane Friend := plane table₄ rules₄

/-- The claim `m1`. -/
theorem certificate :
    -- nine players; twelve different tables, each for three; each evening every player has one table
    (Fintype.card Player = 9 ∧ (∀ x y : Fin 4 × Fin 3, table x.1 x.2 = table y.1 y.2 → x = y) ∧
      (∀ e i, (table e i).card = 3) ∧ ∀ e p, ∃! i, p ∈ table e i) ∧
    -- any two different players share exactly one table
    (∀ p q, p ≠ q → ∃! x : Fin 4 × Fin 3, p ∈ table x.1 x.2 ∧ q ∈ table x.1 x.2) ∧
    -- through every point outside a table there is exactly one table disjoint from it, and it
    -- belongs to the same evening
    (∀ (x : Fin 4 × Fin 3) (p : Player), p ∉ table x.1 x.2 →
      ∃! y : Fin 4 × Fin 3, p ∈ table y.1 y.2 ∧ Disjoint (table y.1 y.2) (table x.1 x.2)) ∧
    (∀ (x y : Fin 4 × Fin 3) (p : Player), p ∉ table x.1 x.2 → p ∈ table y.1 y.2 →
      Disjoint (table y.1 y.2) (table x.1 x.2) → y.1 = x.1) ∧
    -- two different tables are disjoint exactly if they belong to the same evening; tables of
    -- different evenings share exactly one player
    (∀ x y : Fin 4 × Fin 3, x ≠ y → (Disjoint (table x.1 x.2) (table y.1 y.2) ↔ x.1 = y.1)) ∧
    (∀ x y : Fin 4 × Fin 3, x.1 ≠ y.1 → (table x.1 x.2 ∩ table y.1 y.2).card = 1) ∧
    -- three players are not at one table
    (∃ p q r : Player, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ e i,
      ¬ (p ∈ table e i ∧ q ∈ table e i ∧ r ∈ table e i)) ∧
    -- so the tables are the lines of the affine plane `nine`, and parallel means the same evening
    ((∀ l, l ∈ nine.lines ↔ ∃ e i, l = (table e i : Set Player)) ∧
      ∀ e e' i i', Par (table e i : Set Player) (table e' i') ↔ e = e') ∧
    -- the second timetable: four players, and the tables are all six pairs, each once
    (Fintype.card Friend = 4 ∧ Fintype.card (Fin 3 × Fin 2) = 6 ∧
      (∀ x y : Fin 3 × Fin 2, table₄ x.1 x.2 = table₄ y.1 y.2 → x = y) ∧
      (∀ s : Finset Friend, s.card = 2 ↔ ∃ e i, s = table₄ e i) ∧
      ∀ e p, ∃! i, p ∈ table₄ e i) ∧
    -- the same rules hold for it
    (∀ p q, p ≠ q → ∃! x : Fin 3 × Fin 2, p ∈ table₄ x.1 x.2 ∧ q ∈ table₄ x.1 x.2) ∧
    (∀ (x : Fin 3 × Fin 2) (p : Friend), p ∉ table₄ x.1 x.2 →
      ∃! y : Fin 3 × Fin 2, p ∈ table₄ y.1 y.2 ∧ Disjoint (table₄ y.1 y.2) (table₄ x.1 x.2)) ∧
    (∀ x y : Fin 3 × Fin 2, x ≠ y → (Disjoint (table₄ x.1 x.2) (table₄ y.1 y.2) ↔ x.1 = y.1)) ∧
    (∃ p q r : Friend, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ e i,
      ¬ (p ∈ table₄ e i ∧ q ∈ table₄ e i ∧ r ∈ table₄ e i)) ∧
    -- so its tables are the lines of the affine plane `fourFriends`, and its three evenings are the
    -- parallel classes
    ((∀ l, l ∈ fourFriends.lines ↔ ∃ e i, l = (table₄ e i : Set Friend)) ∧
      ∀ e e' i i', Par (table₄ e i : Set Friend) (table₄ e' i') ↔ e = e') := by
  refine ⟨⟨by decide, table_inj, by decide +kernel, by simp only [ExistsUnique]; decide +kernel⟩, rules.1, rules.2.1,
    by decide +kernel, rules.2.2.1, by decide +kernel, ?_,
    ⟨fun _ => Iff.rfl, fun e e' i i' => par_iff table rules e e' i i' table_inj⟩,
    ⟨by decide, by decide, table₄_inj, by decide +kernel,
      by simp only [ExistsUnique]; decide +kernel⟩, rules₄.1, rules₄.2.1, rules₄.2.2.1, ?_,
    ⟨fun _ => Iff.rfl,
      fun e e' i i' => par_iff table₄ rules₄ e e' i i' table₄_inj⟩⟩
  · obtain ⟨p, q, r, a, b, c, h⟩ := rules.2.2.2
    exact ⟨p, q, r, a, b, c, fun e i => h (e, i)⟩
  · obtain ⟨p, q, r, a, b, c, h⟩ := rules₄.2.2.2
    exact ⟨p, q, r, a, b, c, fun e i => h (e, i)⟩

end Arche.Developments.NinePlayers.Claim1
