import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Arche.Drills.Json

set_option autoImplicit false

namespace Arche.Drills.Missed

open Arche.Drills.Json

/-!
Certificate and rows for the drill family `missed`: a map whose non-empty fibres all have `m`
elements, and the points of its target that it does not reach.
-/

/-- One case: `|X| = m i`, `|Y| = i + r`, fibres of size `m`. -/
structure Row where
  X : ℕ
  Y : ℕ
  m : ℕ
  i : ℕ
  r : ℕ
  key : List ℕ

/-- `m` from 2 to 6, `i` from 3 to 7, `r` from 1 to 4. -/
def rows : List Row :=
  (List.range' 2 5).flatMap fun m => (List.range' 3 5).flatMap fun i =>
    (List.range' 1 4).map fun r => ⟨m * i, i + r, m, i, r, [r]⟩

/-- All fibres of `f` that are not empty have `m` elements. -/
def FibresOfSize {X Y : Type*} (f : X → Y) (m : ℕ) : Prop :=
  ∀ y ∈ Set.range f, (f ⁻¹' {y}).ncard = m

theorem image_card {X Y : Type*} [Finite X] (f : X → Y) (m : ℕ) (h : FibresOfSize f m) :
    Nat.card X = m * (Set.range f).ncard := by
  classical
  have := Fintype.ofFinite X
  have e := Finset.card_eq_sum_card_image f (Finset.univ : Finset X)
  have hs : ∀ y ∈ Finset.univ.image f, (Finset.univ.filter fun x => f x = y).card = m := by
    intro y hy
    rw [← h y (by simpa using hy), ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, Finset.card_univ] at e
  rw [Nat.card_eq_fintype_card, e, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1; ext y; simp

theorem counts {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) {m i r : ℕ} (hm : 0 < m)
    (hX : Nat.card X = m * i) (hY : Nat.card Y = i + r) (h : FibresOfSize f m) :
    (Set.range f).ncard = i ∧ (Set.range f)ᶜ.ncard = r := by
  have h1 : (Set.range f).ncard = i :=
    Nat.eq_of_mul_eq_mul_left hm ((image_card f m h).symm.trans hX)
  refine ⟨h1, ?_⟩
  have := Set.ncard_add_ncard_compl (Set.range f)
  omega

/-- Such a map exists: forget the second coordinate. -/
theorem exists_map (m i r : ℕ) :
    ∃ f : Fin (m * i) → Fin (i + r), FibresOfSize f m := by
  let e : Fin (m * i) ≃ Fin m × Fin i := finProdFinEquiv.symm
  refine ⟨fun x => Fin.castAdd r (e x).2, ?_⟩
  rintro _ ⟨x, rfl⟩
  have : (fun x => Fin.castAdd r (e x).2) ⁻¹' {Fin.castAdd r (e x).2}
      = (fun a : Fin m => e.symm (a, (e x).2)) '' Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.castAdd_inj, Set.image_univ,
      Set.mem_range]
    constructor
    · intro hz
      exact ⟨(e z).1, by rw [← hz]; simp⟩
    · rintro ⟨a, rfl⟩
      simp
  change ((fun x => Fin.castAdd r (e x).2) ⁻¹' {Fin.castAdd r (e x).2}).ncard = m
  rw [this, Set.ncard_image_of_injective _ (fun a b hab => by simpa using hab), Set.ncard_univ]
  simp

theorem rows_ok : ∀ r ∈ rows, 0 < r.m ∧ r.X = r.m * r.i ∧ r.Y = r.i + r.r ∧ r.key = [r.r] ∧
    r.X / r.m = r.i ∧ r.Y - r.i = r.r := by decide +kernel

/-- Certificate of the family `missed`. The rule for all maps between finite sets, and for each row
that the key is the number of points missed by every map as in the question, and that there is one. -/
theorem certificate :
    (∀ (X Y : Type*) [Finite X] [Finite Y] (f : X → Y) (m i r : ℕ), 0 < m →
      Nat.card X = m * i → Nat.card Y = i + r → FibresOfSize f m →
      (Set.range f).ncard = i ∧ (Set.range f)ᶜ.ncard = r) ∧
    (∀ r ∈ rows,
      (∀ (X Y : Type*) [Finite X] [Finite Y] (f : X → Y),
        Nat.card X = r.X → Nat.card Y = r.Y → FibresOfSize f r.m →
        (Set.range f).ncard = r.X / r.m ∧ r.key = [(Set.range f)ᶜ.ncard]) ∧
      ∃ f : Fin r.X → Fin r.Y, FibresOfSize f r.m) := by
  refine ⟨fun X Y _ _ f m i r hm hX hY h => counts f hm hX hY h, fun r hr => ?_⟩
  obtain ⟨hm, hX, hY, hk, hd, -⟩ := rows_ok r hr
  constructor
  · intro X Y _ _ f h1 h2 h
    obtain ⟨a, b⟩ := counts f hm (h1.trans hX) (h2.trans hY) h
    exact ⟨by rw [a, hd], by rw [b, hk]⟩
  · rw [hX, hY]; exact exists_map _ _ _

def Row.json (r : Row) : String :=
  rowObject s!"m{r.m}-i{r.i}-r{r.r}" "any" none
    [("X", toString r.X), ("Y", toString r.Y), ("m", toString r.m), ("i", toString r.i),
     ("r", toString r.r)]
    none (numbers r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Missed
