import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic
import Arche.Drills.Json

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Place

open Arche.Drills.Json

/-!
Certificate and rows for the drill family `place`: writing an integer as `t + h` with `t` in a
transversal `T` of `mℤ` and `h ∈ mℤ`.
-/

/-- The multiples of `m`. -/
abbrev mult (m : ℕ) : AddSubgroup ℤ := AddSubgroup.zmultiples (m : ℤ)

/-- `T` has exactly one element in each coset of `mℤ`. -/
def Transversal (m : ℕ) (T : List ℤ) : Prop :=
  ∀ x : ℤ, ∃! t : ℤ, t ∈ T ∧ t ∈ x +ᵥ (mult m : Set ℤ)

theorem mem_coset (m : ℕ) (x y : ℤ) : y ∈ x +ᵥ (mult m : Set ℤ) ↔ (m : ℤ) ∣ y - x := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff, vadd_eq_add,
    neg_add_eq_sub]

/-- One factorisation, and only one. -/
theorem unique_pair {m : ℕ} {T : List ℤ} (hT : Transversal m T) (g : ℤ) :
    ∃! p : ℤ × ℤ, p.1 ∈ T ∧ p.2 ∈ mult m ∧ p.1 + p.2 = g := by
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := hT g
  rw [mem_coset] at h2
  refine ⟨(t, g - t), ⟨h1, ?_, by simp⟩, ?_⟩
  · rw [Int.mem_zmultiples_iff, ← neg_sub]
    exact (dvd_neg).2 h2
  · rintro ⟨s, h⟩ ⟨a, b, c⟩
    simp only at a b c
    have hs : s = t := h3 s ⟨a, by
      rw [mem_coset, ← c]
      have e : s - (s + h) = -h := by ring
      rw [e]
      exact (dvd_neg).2 (Int.mem_zmultiples_iff.1 b)⟩
    subst hs
    simp [← c]

/-- One case. -/
structure Row where
  T : List ℤ
  m : ℕ
  g : ℤ
  t : ℤ
  h : ℤ
  key : List ℤ

def transversals : List (List ℤ × ℕ) :=
  [([0, 1, -1], 3), ([0, 1, 2, -1], 4), ([5, 1, 3], 3), ([0, 7], 2), ([10, 11, 12, 13, 14], 5)]

def mkRow (T : List ℤ) (m : ℕ) (g : ℤ) : Row :=
  let t := (T.find? fun t => (g - t) % (m : ℤ) = 0).getD 0
  ⟨T, m, g, t, g - t, [t, g - t]⟩

/-- `g` from -20 to 20 outside `T`. -/
def rows : List Row :=
  transversals.flatMap fun p =>
    (((List.range 41).map fun k => (k : ℤ) - 20).filter fun g => g ∉ p.1).map fun g =>
      mkRow p.1 p.2 g

theorem transversals_ok : ∀ p ∈ transversals, 0 < p.2 ∧ ∀ k < p.2,
    ∃ t ∈ p.1, t % (p.2 : ℤ) = k ∧ ∀ s ∈ p.1, s % (p.2 : ℤ) = k → s = t := by decide +kernel

theorem transversals_are : ∀ p ∈ transversals, Transversal p.2 p.1 := by
  intro p hp x
  obtain ⟨hm, h⟩ := transversals_ok p hp
  have hm' : (0 : ℤ) < p.2 := by exact_mod_cast hm
  have n1 := Int.emod_nonneg x hm'.ne'
  have n2 := Int.emod_lt_of_pos x hm'
  obtain ⟨t, ht, e, u⟩ := h (x % p.2).toNat (by omega)
  rw [Int.toNat_of_nonneg n1] at e u
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · rw [mem_coset]; exact Int.ModEq.dvd (Eq.symm e)
  · rintro s ⟨hs, hs'⟩
    rw [mem_coset] at hs'
    exact u s hs ((Int.modEq_iff_dvd.2 hs').symm)

theorem rows_ok : ∀ r ∈ rows, (r.T, r.m) ∈ transversals ∧ r.key = [r.t, r.h] ∧ r.t ∈ r.T ∧
    r.h % (r.m : ℤ) = 0 ∧ r.t + r.h = r.g ∧ r.h = r.g - r.t ∧ r.g ∉ r.T ∧
    -20 ≤ r.g ∧ r.g ≤ 20 := by decide +kernel

/-- Certificate of the family `place`. Whenever `T` has exactly one element in each coset of `mℤ`,
every integer is `t + h` in exactly one way. In each row `T` is such a set, and the pair in the key
is the only one that answers the question. -/
theorem certificate :
    (∀ (m : ℕ) (T : List ℤ), Transversal m T → ∀ g : ℤ,
      ∃! p : ℤ × ℤ, p.1 ∈ T ∧ p.2 ∈ mult m ∧ p.1 + p.2 = g) ∧
    (∀ r ∈ rows, Transversal r.m r.T ∧ r.key = [r.t, r.h] ∧ r.h = r.g - r.t ∧
      r.t ∈ r.g +ᵥ (mult r.m : Set ℤ) ∧
      ∀ t h : ℤ, (t ∈ r.T ∧ h ∈ mult r.m ∧ t + h = r.g) ↔ (t = r.t ∧ h = r.h)) := by
  refine ⟨fun m T hT g => unique_pair hT g, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := rows_ok r hr
  have hT : Transversal r.m r.T := transversals_are _ h1
  have hm : r.h ∈ mult r.m := Int.mem_zmultiples_iff.2 (Int.dvd_of_emod_eq_zero h4)
  refine ⟨hT, h2, h6, ?_, fun t h => ⟨fun w => ?_, ?_⟩⟩
  · rw [mem_coset, ← neg_sub, ← h6]
    exact (dvd_neg).2 (Int.mem_zmultiples_iff.1 hm)
  · have := (unique_pair hT r.g).unique (y₁ := (t, h)) (y₂ := (r.t, r.h)) w ⟨h3, hm, h5⟩
    simpa using this
  · rintro ⟨rfl, rfl⟩
    exact ⟨h3, hm, h5⟩

def Row.json (r : Row) : String :=
  rowObject s!"m{r.m}-T{"_".intercalate (r.T.map toString)}-g{r.g}" "Z" none
    [("m", toString r.m), ("T", elements r.T), ("g", toString r.g), ("t", toString r.t),
     ("h", toString r.h)]
    none (numbers r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Place
