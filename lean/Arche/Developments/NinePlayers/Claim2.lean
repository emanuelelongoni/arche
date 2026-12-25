import Arche.Developments.NinePlayers.Claim1
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.NinePlayers.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"A shift without vectors".

The plane is `Claim1.nine`. The nine shifts are written down with the places of the players in a
square of three by three, `A B C` in the first row, `D E F` in the second, `G H I` in the third. That
there are no others follows because a shift is known from the image of one point.
-/

open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane Claim1

/-- The map of the page: `A → B → C → A`, `D → E → F → D`, `G → H → I → G`. -/
def shiftAB : Player → Player
  | .A => .B | .B => .C | .C => .A
  | .D => .E | .E => .F | .F => .D
  | .G => .H | .H => .I | .I => .G

/-- A map of the players that sends every table onto a table of the same evening. -/
def KeepsEvenings (f : Player → Player) : Prop :=
  ∀ e i, ∃ j, (table e i).image f = table e j

/-- The column and the row of a player in the square. -/
def place : Player → Fin 3 × Fin 3
  | .A => (0, 0) | .B => (1, 0) | .C => (2, 0)
  | .D => (0, 1) | .E => (1, 1) | .F => (2, 1)
  | .G => (0, 2) | .H => (1, 2) | .I => (2, 2)

/-- The player at a place of the square. -/
def player (x : Fin 3 × Fin 3) : Player :=
  ![![.A, .D, .G], ![.B, .E, .H], ![.C, .F, .I]] x.1 x.2

/-- The map that moves every place as `A` is moved to `q`. -/
def move (q p : Player) : Player := player (place p + place q)

theorem move_keeps (q : Player) : KeepsEvenings (move q) := by
  revert q; unfold KeepsEvenings; decide +kernel
theorem move_free : ∀ q : Player, move q = id ∨ ∀ p, move q p ≠ p := by decide +kernel
theorem move_A : ∀ q : Player, move q .A = q := by decide +kernel
theorem move_three : ∀ q p : Player, move q (move q (move q p)) = p := by decide +kernel
theorem move_onto : ∀ p q : Player, ∃ r, move r p = q := by decide +kernel
theorem move_B : move .B = shiftAB := by decide +kernel

/-- A map that sends every table onto a table is one-to-one, since any two players share a table and
all tables have three players. -/
theorem injective_of_keeps {f : Player → Player} (h : KeepsEvenings f) : Function.Injective f := by
  intro p q e
  by_contra pq
  obtain ⟨x, ⟨hp, hq⟩, -⟩ := rules.1 p q pq
  obtain ⟨j, hj⟩ := h x.1 x.2
  have three : ∀ e i, (table e i).card = 3 := by decide +kernel
  have : Set.InjOn f (table x.1 x.2) := Finset.card_image_iff.mp (by rw [hj, three, three])
  exact pq (this hp hq e)

/-- For a bijection, to send every table to a table of the same evening is to be a dilatation of the
plane. -/
theorem dil_iff (σ : Equiv.Perm Player) : nine.IsDil σ ↔ KeepsEvenings σ := by
  constructor
  · intro h e i
    obtain ⟨⟨e', j, hj⟩, par⟩ := dil_image h (l := (table e i : Set Player)) ⟨e, i, rfl⟩
    rw [hj] at par
    obtain rfl := (par_iff table rules e' e j i table_inj).mp par
    exact ⟨j, Finset.coe_injective (by rw [Finset.coe_image]; exact hj)⟩
  · intro h p q pq
    obtain ⟨x, ⟨hp, hq⟩, -⟩ := rules.1 p q pq
    obtain ⟨j, hj⟩ := h x.1 x.2
    have im : ∀ r ∈ table x.1 x.2, σ r ∈ (table x.1 j : Set Player) := fun r hr => by
      rw [← hj]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem σ hr)
    rw [ln_eq (A := nine) ⟨x.1, x.2, rfl⟩ pq hp hq,
      ln_eq (A := nine) ⟨x.1, j, rfl⟩ (ne_map pq) (im p hp) (im q hq)]
    exact (par_iff table rules _ _ _ _ table_inj).mpr rfl

/-- The shift that takes `A` to `q`. -/
noncomputable def shift (q : Player) : Equiv.Perm Player :=
  Equiv.ofBijective (move q) (Finite.injective_iff_bijective.mp (injective_of_keeps (move_keeps q)))

theorem shift_trans (q : Player) : nine.IsTrans (shift q) :=
  ⟨(dil_iff _).mpr (move_keeps q), (move_free q).imp (fun h => Equiv.ext (congrFun h)) id⟩

/-- Every shift is one of the nine. -/
theorem eq_shift {σ : Equiv.Perm Player} (h : nine.IsTrans σ) : σ = shift (σ .A) :=
  trans_ext (p := .A) h (shift_trans _) (move_A _).symm

theorem shift_inj : Function.Injective shift := fun p q h => by
  rw [← move_A p, ← move_A q]; exact DFunLike.congr_fun h Player.A

theorem shift_cube {σ : Equiv.Perm Player} (h : nine.IsTrans σ) : σ ^ 3 = 1 := by
  rw [eq_shift h]
  exact Equiv.ext fun p => move_three _ p

/-- The claim `m2`. -/
theorem certificate :
    -- the map is a bijection, sends every table to a table of the same evening, has no fixed point,
    -- and its third power is the identity
    (Function.Bijective shiftAB ∧ KeepsEvenings shiftAB ∧ (∀ p, shiftAB p ≠ p) ∧
      shiftAB ∘ shiftAB ∘ shiftAB = id) ∧
    -- it takes `A` to `B`, and no other map with this property does, even if one does not ask in
    -- advance that the map is a bijection
    (shiftAB .A = .B ∧ ∀ f : Player → Player, KeepsEvenings f → (f = id ∨ ∀ p, f p ≠ p) →
      f .A = .B → f = shiftAB) ∧
    -- for a bijection the property says that it is a shift of the affine plane `nine`
    (∀ σ : Equiv.Perm Player, nine.IsTrans σ ↔ KeepsEvenings σ ∧ (σ = 1 ∨ ∀ p, σ p ≠ p)) ∧
    -- there are exactly nine shifts, exactly one from each player to each
    ({σ : Equiv.Perm Player | nine.IsTrans σ}.ncard = 9 ∧
      ∀ p q, ∃! σ : Equiv.Perm Player, nine.IsTrans σ ∧ σ p = q) ∧
    -- each of them, done three times, is the identity
    ∀ σ : Equiv.Perm Player, nine.IsTrans σ → σ ^ 3 = 1 := by
  have iff : ∀ σ : Equiv.Perm Player,
      nine.IsTrans σ ↔ KeepsEvenings σ ∧ (σ = 1 ∨ ∀ p, σ p ≠ p) := fun σ =>
    and_congr_left' (dil_iff σ)
  have keep : KeepsEvenings shiftAB := move_B ▸ move_keeps .B
  refine ⟨⟨Finite.injective_iff_bijective.mp (injective_of_keeps keep), keep, by decide,
    by decide⟩, ⟨rfl, fun f h k e => ?_⟩, iff, ⟨?_, fun p q => ?_⟩, fun _ => shift_cube⟩
  · let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (injective_of_keeps h))
    have t : nine.IsTrans σ := (iff σ).mpr ⟨h, k.imp (fun h => Equiv.ext (congrFun h)) id⟩
    have := eq_shift t
    rw [show σ .A = .B from e] at this
    rw [← move_B]
    exact congrArg (fun ρ : Equiv.Perm Player => (ρ : Player → Player)) this
  · have : {σ : Equiv.Perm Player | nine.IsTrans σ} = Set.range shift := by
      ext σ
      exact ⟨fun h => ⟨_, (eq_shift h).symm⟩, by rintro ⟨q, rfl⟩; exact shift_trans q⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ shift_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    rfl
  · obtain ⟨r, hr⟩ := move_onto p q
    exact ⟨shift r, ⟨shift_trans r, hr⟩, fun ρ h =>
      trans_ext (p := p) h.1 (shift_trans r) (h.2.trans hr.symm)⟩

end Arche.Developments.NinePlayers.Claim2
