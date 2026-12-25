import Arche.Lessons.GeoCoordinates.Theorem
import Arche.Developments.NinePlayers.Claim1
import Arche.Developments.NinePlayers.Claim9

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"Names for the players", with its figure.

The timetable `table` and its plane `nine` are those of the claim `m1`. The evenings 0, 1, 2, 3 are
Monday, Tuesday, Wednesday, Thursday.
-/

namespace Arche.Developments.NinePlayers.Claim6
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane
open Claim1 Claim9

/-- The names of the players. -/
def name : Player → ZMod 3 × ZMod 3
  | .A => (0, 0) | .B => (1, 0) | .C => (2, 0)
  | .D => (0, 1) | .E => (1, 1) | .F => (2, 1)
  | .G => (0, 2) | .H => (1, 2) | .I => (2, 2)

lemma name_bij : Function.Bijective name :=
  (Fintype.bijective_iff_injective_and_card name).mpr ⟨by decide, by decide⟩

/-- The names as a bijection. -/
noncomputable def names : Player ≃ ZMod 3 × ZMod 3 := Equiv.ofBijective name name_bij

/-- The slope of an evening; Tuesday has the tables `x = c`. -/
def slope : Fin 4 → Option (ZMod 3) := ![some 0, none, some 1, some 2]

/-- The number `b` or `c` in the equation of a table. -/
def number : Fin 4 → Fin 3 → ZMod 3 := ![![0, 1, 2], ![0, 1, 2], ![0, 2, 1], ![0, 1, 2]]

/-- The equation of every table. -/
lemma equation (e : Fin 4) (i : Fin 3) :
    name '' (table e i : Set Player) = tab (slope e) (number e i) := by
  have h : ∀ i p, (p ∈ table 0 i ↔ (name p).2 = 0 * (name p).1 + number 0 i) ∧
      (p ∈ table 1 i ↔ (name p).1 = number 1 i) ∧
      (p ∈ table 2 i ↔ (name p).2 = 1 * (name p).1 + number 2 i) ∧
      (p ∈ table 3 i ↔ (name p).2 = 2 * (name p).1 + number 3 i) := by decide +kernel
  ext x
  obtain ⟨p, rfl⟩ := name_bij.2 x
  rw [name_bij.1.mem_set_image, Finset.mem_coe]
  fin_cases e
  exacts [(h i p).1, (h i p).2.1, (h i p).2.2.1, (h i p).2.2.2]

/-- The tables of one evening are all lines of one slope. -/
lemma evening (e : Fin 4) : {t | ∃ i, t = name '' (table e i : Set Player)} =
    {t | ∃ b, t = tab (slope e) b} := by
  have sur : ∀ e b, ∃ i, number e i = b := by decide
  ext t
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, equation e i⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨i, rfl⟩ := sur e b
    exact ⟨i, (equation e i).symm⟩

/-- The names turn the tables into the lines of the plane over the remainders modulo 3. -/
lemma names_coll : Coll nine (coord (ZMod 3)) names := by
  have slopes : ∀ s, ∃ e, slope e = s := by decide
  intro l
  rw [lines_iff]
  constructor
  · rintro ⟨e, i, rfl⟩; exact ⟨_, _, equation e i⟩
  · rintro ⟨s, b, h⟩
    obtain ⟨e, rfl⟩ := slopes s
    obtain ⟨i, hi⟩ : tab (slope e) b ∈ {t | ∃ i, t = name '' (table e i : Set Player)} :=
      evening e ▸ ⟨b, rfl⟩
    exact ⟨e, i, names.injective.image_injective (h.trans hi)⟩

open Player in
/-- The claim `m6`. -/
theorem certificate :
    -- the names; different players have different names, and all pairs are used
    (name A = (0, 0) ∧ name B = (1, 0) ∧ name C = (2, 0) ∧ name D = (0, 1) ∧ name E = (1, 1) ∧
      name F = (2, 1) ∧ name G = (0, 2) ∧ name H = (1, 2) ∧ name I = (2, 2)) ∧
    Function.Bijective name ∧
    -- Monday's tables are the sets `y = b`
    ({t | ∃ i, t = name '' (table 0 i : Set Player)} =
      {t | ∃ b : ZMod 3, t = {p | p.2 = b}}) ∧
    -- Tuesday's tables are the sets `x = c`
    ({t | ∃ i, t = name '' (table 1 i : Set Player)} =
      {t | ∃ c : ZMod 3, t = {p | p.1 = c}}) ∧
    -- Wednesday's tables are the sets `y = x + b`
    ({t | ∃ i, t = name '' (table 2 i : Set Player)} =
      {t | ∃ b : ZMod 3, t = {p | p.2 = p.1 + b}}) ∧
    -- Thursday's tables are the sets `y = 2 x + b`
    ({t | ∃ i, t = name '' (table 3 i : Set Player)} =
      {t | ∃ b : ZMod 3, t = {p | p.2 = 2 * p.1 + b}}) ∧
    -- so the tables are exactly the lines of the plane over the remainders modulo 3
    ∀ l : Set Player, l ∈ nine.lines ↔ name '' l ∈ (coord (ZMod 3)).lines := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, name_bij, ?_, evening 1, ?_, evening 3,
    names_coll⟩
  · rw [evening 0]
    simp [slope, tab]
  · rw [evening 2]
    simp [slope, tab]

end Arche.Developments.NinePlayers.Claim6
