import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.BelowDecks.Claim1

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The map `(t, x) ↦ (t + a, x + t w + b)` of the events. -/
def change (a : ℝ) (w b : V) (e : ℝ × V) : ℝ × V := (e.1 + a, e.2 + e.1 • w + b)

/-- The line `{(t, p + t v)}` of a uniform motion with the velocity `v`. -/
def line (p v : V) : Set (ℝ × V) := Set.range fun t : ℝ => (t, p + t • v)

/-- First `(a, w, b)`, then `(a', w', b')`. -/
theorem change_comp (a a' : ℝ) (w b w' b' : V) :
    change a' w' b' ∘ change a w b = change (a + a') (w + w') (b + b' + a • w') := by
  funext e
  refine Prod.ext ?_ ?_
  · simp only [change, Function.comp_apply]; ring
  · simp only [change, Function.comp_apply]; module

theorem change_zero : change 0 (0 : V) 0 = id := by
  funext e; simp [change]

theorem change_undo (a : ℝ) (w b : V) :
    change (-a) (-w) (-b + a • w) ∘ change a w b = id ∧
      change a w b ∘ change (-a) (-w) (-b + a • w) = id := by
  constructor <;> rw [change_comp, ← change_zero] <;> congr 1 <;> first | ring1 | module

/-- The map as a permutation of the events. -/
def changePerm (a : ℝ) (w b : V) : Equiv.Perm (ℝ × V) where
  toFun := change a w b
  invFun := change (-a) (-w) (-b + a • w)
  left_inv := congrFun (change_undo a w b).1
  right_inv := congrFun (change_undo a w b).2

/-- Claim m1, in any real vector space `V`. The composition of two maps of the form
`(t, x) ↦ (t + a, x + t w + b)` has this form, the identity has it, and for each of them there is one
that undoes it from both sides. So they are exactly the members of a subgroup of the permutations of
`ℝ × V`. Each of them maps the line of a uniform motion with the velocity `v` onto the line of a uniform
motion with the velocity `v + w`. -/
theorem certificate :
    (∀ (a a' : ℝ) (w b w' b' : V), ∃ (a'' : ℝ) (w'' b'' : V),
      change a' w' b' ∘ change a w b = change a'' w'' b'') ∧
    (∃ (a : ℝ) (w b : V), change a w b = id) ∧
    (∀ (a : ℝ) (w b : V), ∃ (a' : ℝ) (w' b' : V),
      change a' w' b' ∘ change a w b = id ∧ change a w b ∘ change a' w' b' = id) ∧
    (∃ G : Subgroup (Equiv.Perm (ℝ × V)), ∀ f : ℝ × V → ℝ × V,
      (∃ g ∈ G, ⇑g = f) ↔ ∃ (a : ℝ) (w b : V), f = change a w b) ∧
    (∀ (a : ℝ) (w b p v : V), ∃ p' : V, change a w b '' line p v = line p' (v + w)) := by
  refine ⟨fun a a' w b w' b' => ⟨_, _, _, change_comp a a' w b w' b'⟩, ⟨0, 0, 0, change_zero⟩,
    fun a w b => ⟨_, _, _, change_undo a w b⟩, ⟨?_, ?_⟩, fun a w b p v => ?_⟩
  · exact
      { carrier := {g | ∃ (a : ℝ) (w b : V), ⇑g = change a w b}
        one_mem' := ⟨0, 0, 0, change_zero.symm⟩
        mul_mem' := by
          rintro g' g ⟨a', w', b', h'⟩ ⟨a, w, b, h⟩
          exact ⟨_, _, _, by rw [Equiv.Perm.coe_mul, h, h', change_comp]⟩
        inv_mem' := by
          rintro g ⟨a, w, b, h⟩
          have hg : g = changePerm a w b := Equiv.ext fun e => congrFun h e
          exact ⟨-a, -w, -b + a • w, by rw [hg]; rfl⟩ }
  · intro f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · rintro ⟨a, w, b, rfl⟩
      exact ⟨changePerm a w b, ⟨a, w, b, rfl⟩, rfl⟩
  · refine ⟨p + b - a • (v + w), Set.ext fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t + a, Prod.ext rfl ?_⟩
      simp only [change]; module
    · rintro ⟨t, rfl⟩
      refine ⟨_, ⟨t - a, rfl⟩, Prod.ext ?_ ?_⟩
      · simp only [change]; ring
      · simp only [change]; module

end Arche.Developments.BelowDecks.Claim1
