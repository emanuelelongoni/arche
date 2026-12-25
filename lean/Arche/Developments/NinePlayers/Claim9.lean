import Arche.Lessons.GeoCoordinates.Numbers
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.geo.affine.coordinates.nine-players`, the problem
"A timetable for sixteen".

The evenings are the elements of `Option K`: the evening `some m` has the tables `y = m x + b`, and
the one more evening `none` has the tables `x = c`.
-/

namespace Arche.Developments.NinePlayers.Claim9
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane

/-- The tables: `y = m x + b` on the evening `some m`, and `x = c` on the evening `none`. -/
def tab {R : Type*} [Ring R] : Option R → R → Set (R × R)
  | some m, b => {p | p.2 = m * p.1 + b}
  | none, c => {p | p.1 = c}

/-- These tables are a timetable for `q ^ 2` players: there are `q + 1` evenings, all their tables
are different, each evening has `q` tables, each table has `q` players, each evening every player has
exactly one table, and any two different players share exactly one table over all evenings. -/
def IsTimetable (K : Type*) [Ring K] (q : ℕ) : Prop :=
  Nat.card (K × K) = q ^ 2 ∧ Nat.card (Option K) = q + 1 ∧
  (∀ e b e' b', tab (R := K) e b = tab e' b' → e = e' ∧ b = b') ∧
  (∀ e : Option K, Nat.card {t // ∃ b, t = tab e b} = q) ∧
  (∀ (e : Option K) (b : K), Nat.card (tab e b) = q) ∧
  (∀ (e : Option K) (p : K × K), ∃! t, (∃ b, t = tab e b) ∧ p ∈ t) ∧
  ∀ p p' : K × K, p ≠ p' → ∃! x : Option K × K, p ∈ tab x.1 x.2 ∧ p' ∈ tab x.1 x.2

section
variable {K : Type*} [Field K]

/-- Two different players meet on exactly one evening. One solves `y - y' = m (x - x')` for `m`. -/
lemma meet_once (p p' : K × K) (h : p ≠ p') :
    ∃! x : Option K × K, p ∈ tab x.1 x.2 ∧ p' ∈ tab x.1 x.2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  by_cases e : x = x'
  · subst e
    refine ⟨(none, x), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_ | m, b⟩ ⟨h1, h2⟩
    · exact Prod.ext rfl (Eq.symm h1)
    · exact (h (Prod.ext rfl (Eq.trans h1 (Eq.symm h2)))).elim
  · have d : x - x' ≠ 0 := sub_ne_zero.mpr e
    refine ⟨(some ((y - y') / (x - x')), y - (y - y') / (x - x') * x), ⟨?_, ?_⟩, ?_⟩
    · change y = _ * x + (y - _ * x); ring
    · change y' = _ * x' + (y - _ * x); field_simp; ring
    · rintro ⟨_ | m, b⟩ ⟨h1, h2⟩
      · exact (e (Eq.trans h1 (Eq.symm h2))).elim
      · change y = m * x + b at h1
        change y' = m * x' + b at h2
        have hm : m = (y - y') / (x - x') := by
          rw [eq_div_iff d, h1, h2]; ring
        refine Prod.ext (congrArg some hm) ?_
        change b = y - _ * x
        rw [← hm, h1]; ring

/-- A table is known from its evening and its number. -/
lemma tab_inj (e : Option K) (b : K) (e' : Option K) (b' : K) (h : tab e b = tab e' b') :
    e = e' ∧ b = b' := by
  have two : ∃ p p' : K × K, p ≠ p' ∧ p ∈ tab e b ∧ p' ∈ tab e b := by
    cases e with
    | none => exact ⟨(b, 0), (b, 1), by simp, rfl, rfl⟩
    | some m => exact ⟨(0, m * 0 + b), (1, m * 1 + b), by simp, rfl, rfl⟩
  obtain ⟨p, p', n, h1, h2⟩ := two
  exact Prod.mk.inj ((meet_once p p' n).unique (y₁ := (e, b)) (y₂ := (e', b')) ⟨h1, h2⟩
    ⟨h ▸ h1, h ▸ h2⟩)

/-- The players at one table are named by one number. -/
def seats (e : Option K) (b : K) : K ≃ tab e b :=
  match e with
  | none => ⟨fun y => ⟨(b, y), rfl⟩, fun p => p.1.2, fun _ => rfl, fun p =>
      Subtype.ext (Prod.ext (Eq.symm p.2) rfl)⟩
  | some m => ⟨fun x => ⟨(x, m * x + b), rfl⟩, fun p => p.1.1, fun _ => rfl, fun p =>
      Subtype.ext (Prod.ext rfl (Eq.symm p.2))⟩

lemma timetable [Finite K] {q : ℕ} (hq : Nat.card K = q) : IsTimetable K q := by
  subst hq
  refine ⟨by rw [Nat.card_prod, sq], Finite.card_option, tab_inj, fun e => ?_,
    fun e b => (Nat.card_congr (seats e b)).symm, fun e p => ?_, meet_once⟩
  · refine (Nat.card_congr (Equiv.ofBijective (fun b => ⟨tab e b, b, rfl⟩) ⟨fun b b' h => ?_, ?_⟩)).symm
    · exact (tab_inj e b e b' (congrArg Subtype.val h)).2
    · rintro ⟨_, b, rfl⟩; exact ⟨b, rfl⟩
  · cases e with
    | none =>
      refine ⟨tab none p.1, ⟨⟨_, rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨⟨b, rfl⟩, h⟩
      rw [show p.1 = b from h]
    | some m =>
      refine ⟨tab (some m) (p.2 - m * p.1), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · change p.2 = m * p.1 + (p.2 - m * p.1); ring
      · rintro _ ⟨⟨b, rfl⟩, h⟩
        rw [show p.2 = m * p.1 + b from h, add_sub_cancel_left]

/-- The tables of all evenings are the lines of the plane `K × K`. -/
lemma lines_iff (l : Set (K × K)) : l ∈ (coord K).lines ↔ ∃ e b, l = tab e b := by
  constructor
  · rintro ⟨p, v, hv, rfl⟩
    have n : p ≠ p + v := fun h => hv (by simpa using h.symm)
    obtain ⟨⟨e, b⟩, ⟨h1, h2⟩, -⟩ := meet_once p (p + v) n
    refine ⟨e, b, Set.ext fun x => ?_⟩
    cases e with
    | none =>
      change p.1 = b at h1
      change p.1 + v.1 = b at h2
      have v1 : v.1 = 0 := by rwa [← h1, add_eq_left] at h2
      have v2 : v.2 ≠ 0 := fun h => hv (Prod.ext v1 h)
      constructor
      · rintro ⟨t, rfl⟩
        change p.1 + t * v.1 = b
        rw [v1, mul_zero, add_zero, h1]
      · intro hx
        change x.1 = b at hx
        refine ⟨(x.2 - p.2) / v.2, Prod.ext ?_ ?_⟩
        · change x.1 = p.1 + _ * v.1
          rw [v1, mul_zero, add_zero, h1, hx]
        · change x.2 = p.2 + _ * v.2
          field_simp; ring
    | some m =>
      change p.2 = m * p.1 + b at h1
      change p.2 + v.2 = m * (p.1 + v.1) + b at h2
      have v2 : v.2 = m * v.1 := by linear_combination h2 - h1
      have v1 : v.1 ≠ 0 := fun h => hv (Prod.ext h (by rw [v2, h, mul_zero]; rfl))
      constructor
      · rintro ⟨t, rfl⟩
        change p.2 + t * v.2 = m * (p.1 + t * v.1) + b
        rw [v2, h1]; ring
      · intro hx
        change x.2 = m * x.1 + b at hx
        refine ⟨(x.1 - p.1) / v.1, Prod.ext ?_ ?_⟩
        · change x.1 = p.1 + _ * v.1
          field_simp; ring
        · change x.2 = p.2 + _ * v.2
          rw [hx, h1, v2]; field_simp; ring
  · rintro ⟨_ | m, b, rfl⟩
    · refine ⟨(b, 0), (0, 1), by simp, Set.ext fun x => ⟨fun h => ⟨x.2, ?_⟩, ?_⟩⟩
      · change x.1 = b at h
        exact Prod.ext (by simp [h]) (by simp)
      · rintro ⟨t, rfl⟩
        change b + t * 0 = b; ring
    · refine ⟨(0, b), (1, m), by simp, Set.ext fun x => ⟨fun h => ⟨x.1, ?_⟩, ?_⟩⟩
      · change x.2 = m * x.1 + b at h
        exact Prod.ext (by simp) (by simp [h]; ring)
      · rintro ⟨t, rfl⟩
        change b + t * m = m * (0 + t * 1) + b; ring

end

/-! The field with the four elements `0`, `1`, `w`, `w + 1`. -/

/-- The pair `(a, b)` stands for `a + b w`. -/
def Four : Type := ZMod 2 × ZMod 2

namespace Four
instance : DecidableEq Four := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))
instance : Fintype Four := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
instance : AddCommGroup Four := inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2))
instance : One Four := ⟨(1, 0)⟩
/-- The product, with `w w = w + 1`. -/
instance : Mul Four := ⟨fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)⟩
/-- The element `w`. -/
def w : Four := (0, 1)

instance : Field Four :=
  { (inferInstance : AddCommGroup Four) with
    left_distrib := by decide
    right_distrib := by decide
    zero_mul := by decide
    mul_zero := by decide
    mul_assoc := by decide
    one_mul := by decide
    mul_one := by decide
    mul_comm := by decide
    inv := fun x => x * x
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := by decide
    inv_zero := by decide
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

end Four

/-- The claim `m9`. -/
theorem certificate :
    -- over a finite field with `q` elements the lines `y = m x + b` and `x = c` are a timetable, and
    -- they are the lines of the plane `K × K`
    (∀ (K : Type*) [Field K] [Finite K] (q : ℕ), Nat.card K = q →
      IsTimetable K q ∧ ∀ l, l ∈ (coord K).lines ↔ ∃ e b, l = tab e b) ∧
    -- the remainders modulo 5 are the case `q = 5`: 25 players and 6 evenings
    IsTimetable (ZMod 5) 5 ∧
    -- modulo 4 the players `(0, 0)` and `(2, 0)` share the two tables `y = 0` and `y = 2 x`
    ((0, 0) : ZMod 4 × ZMod 4) ≠ (2, 0) ∧ tab (some (0 : ZMod 4)) 0 ≠ tab (some 2) 0 ∧
    (∀ m : ZMod 4, m = 0 ∨ m = 2 →
      ((0, 0) : ZMod 4 × ZMod 4) ∈ tab (some m) 0 ∧ ((2, 0) : ZMod 4 × ZMod 4) ∈ tab (some m) 0) ∧
    -- the four elements `0`, `1`, `w`, `w + 1` with `1 + 1 = 0` and `w w = w + 1` form a field, and
    -- it gives a timetable for 16 players
    ∃ (F : Type) (_ : Field F) (w : F),
      (0 : F) ≠ 1 ∧ 0 ≠ w ∧ 0 ≠ w + 1 ∧ 1 ≠ w ∧ 1 ≠ w + 1 ∧ w ≠ w + 1 ∧
      (∀ x : F, x = 0 ∨ x = 1 ∨ x = w ∨ x = w + 1) ∧
      (1 : F) + 1 = 0 ∧ w * w = w + 1 ∧ w * (w + 1) = 1 ∧ IsTimetable F 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨fun K _ _ q h => ⟨timetable h, lines_iff⟩, timetable (Nat.card_zmod 5), by decide, ?_, ?_,
    Four, inferInstance, Four.w, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, timetable ?_⟩
  · intro h
    have : ((1, 0) : ZMod 4 × ZMod 4) ∈ tab (some (2 : ZMod 4)) 0 := h ▸ (by
      change (0 : ZMod 4) = 0 * 1 + 0; decide)
    exact absurd (show (0 : ZMod 4) = 2 * 1 + 0 from this) (by decide)
  · rintro m (rfl | rfl)
    · exact ⟨show (0 : ZMod 4) = 0 * 0 + 0 by decide, show (0 : ZMod 4) = 0 * 2 + 0 by decide⟩
    · exact ⟨show (0 : ZMod 4) = 2 * 0 + 0 by decide, show (0 : ZMod 4) = 2 * 2 + 0 by decide⟩
  · rw [Nat.card_eq_fintype_card]; decide

end Arche.Developments.NinePlayers.Claim9
