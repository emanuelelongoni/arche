import Arche.Lessons.First.W2Laws.Boolean

set_option autoImplicit false

namespace Arche.Developments.BoxOfGates.Claim3
open Arche.Lessons.First.W2Laws.Boolean

/-!
Certificate for the claim `m3` of `dev.alg.laws.boolean-operations.box-of-gates`, stated in the pause on
maps that respect the order and in the example of the cube.

`{0,1}` is `Fin 2`. Mathlib writes `s.inf' h g` for the minimum and `s.sup' h g` for the maximum of the
`g i` with `i` in the finite set `s`, where `h` says that `s` is not empty.
-/

/-- The switches that are on in the position `u`. -/
def on {n : ℕ} (u : Fin n → Fin 2) : Finset (Fin n) := {i | u i = 1}

/-- The positions at which the lamp burns. -/
def burns {n : ℕ} (f : (Fin n → Fin 2) → Fin 2) : Finset (Fin n → Fin 2) := {u | f u = 1}

/-- If no switch is turned off, the lamp does not go out: `f` is monotone. -/
def Respects {n : ℕ} (f : (Fin n → Fin 2) → Fin 2) : Prop :=
  ∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v

/-- The majority of three: `1` if at least two of the three are `1`. -/
def maj (x : Fin 3 → Fin 2) : Fin 2 := if 2 ≤ (on x).card then 1 else 0

theorem not_one : ∀ {a : Fin 2}, a ≠ 1 → a = 0 := by decide

/-- If `f` respects the order and is not constant, a position at which the lamp burns has a switch that
is on. Otherwise all switches are off there, `f` is `1` at this position and then everywhere. -/
theorem some_on {n : ℕ} {f : (Fin n → Fin 2) → Fin 2} (hf : Respects f) (hc : ¬ ∃ c, ∀ x, f x = c)
    {u : Fin n → Fin 2} (hu : f u = 1) : ∃ i, u i = 1 := by
  by_contra h
  refine hc ⟨1, fun x => (one_le_iff _).1 (hu.symm.le.trans (hf u x fun i => ?_))⟩
  rw [not_one fun hi => h ⟨i, hi⟩]
  exact Fin.zero_le _

/-- The claim `m3`. -/
theorem certificate :
    (∀ (n : ℕ) (f : (Fin n → Fin 2) → Fin 2), Respects f → (¬ ∃ c, ∀ x, f x = c) →
      -- where the lamp burns, a switch is on
      (∀ u, f u = 1 → ∃ i, u i = 1) ∧
      -- `f` is the maximum over the `u` with `f u = 1` of the minimum of the `xᵢ` with `uᵢ = 1`
      ∃ (hb : (burns f).attach.Nonempty) (ho : ∀ u ∈ burns f, (on u).Nonempty),
        ∀ x, f x = (burns f).attach.sup' hb fun u => (on u.1).inf' (ho u.1 u.2) fun i => x i) ∧
    -- the majority respects the order and is not constant
    (Respects maj ∧ ¬ ∃ c, ∀ x, maj x = c) ∧
    -- it is `1` at exactly four positions, and these are the sets of switches in the formula
    ((burns maj).card = 4 ∧ (burns maj).image on = {{0, 1}, {1, 2}, {2, 0}, {0, 1, 2}}) ∧
    -- the formula, first with and then without "x and y and z"
    (∀ x, maj x = max (max (max (min (x 0) (x 1)) (min (x 1) (x 2))) (min (x 2) (x 0)))
      (min (min (x 0) (x 1)) (x 2))) ∧
    ∀ x, maj x = max (max (min (x 0) (x 1)) (min (x 1) (x 2))) (min (x 2) (x 0)) := by
  refine ⟨fun n f hf hc => ⟨fun u => some_on hf hc, ?_⟩, ⟨?_, ?_⟩, by decide, by decide, by decide⟩
  · have ho : ∀ u ∈ burns f, (on u).Nonempty := fun u hu => by
      obtain ⟨i, hi⟩ := some_on hf hc (by simpa [burns] using hu)
      exact ⟨i, by simpa [on] using hi⟩
    have hb : (burns f).Nonempty := by
      by_contra h
      refine hc ⟨0, fun x => not_one fun hx => h ⟨x, by simpa [burns] using hx⟩⟩
    refine ⟨Finset.attach_nonempty_iff.2 hb, ho, congrFun (ext_one fun x => ?_)⟩
    rw [← one_le_iff (Finset.sup' _ _ _), Finset.le_sup'_iff]
    simp only [Finset.le_inf'_iff, one_le_iff]
    constructor
    · exact fun hx => ⟨⟨x, by simpa [burns] using hx⟩, Finset.mem_attach _ _, fun i hi => by
        simpa [on] using hi⟩
    · rintro ⟨⟨u, hu⟩, -, h⟩
      have hu' : f u = 1 := by simpa [burns] using hu
      refine (one_le_iff _).1 (hu'.symm.le.trans (hf u x fun i => ?_))
      by_cases hi : u i = 1
      · rw [hi, h i (by simpa [on] using hi)]
      · rw [not_one hi]
        exact Fin.zero_le _
  · unfold Respects
    decide
  · rintro ⟨c, hc⟩
    exact absurd ((hc fun _ => 0).trans (hc fun _ => 1).symm) (by decide)

end Arche.Developments.BoxOfGates.Claim3
