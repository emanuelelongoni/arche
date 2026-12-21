import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Submonoid.MulAction
import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check09

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-09`.

For a monoid action `M ↻ X`, `x : X`, `h : M`: option 0 (`g ∈ h M_x → g • x = h • x`) and
option 3 (each `g` lies in exactly one fibre) hold for all monoid actions; options 1 and 2 hold
for groups; and they fail in the three-element submonoid `M = {1, cq, cr}` of
`Function.End (Fin 3)`, acting on `Fin 3` by `m • i = m i`, with `x = 1`:
option 1 fails for `h = cq`, `g = 1`, and option 2 fails for `h = cr`, `k = 1`, `k' = cq`.
-/

theorem option_0 {M X : Type} [Monoid M] [MulAction M X] (x : X) (h : M) :
    ∀ g : M, (∃ k : M, k • x = x ∧ g = h * k) → g • x = h • x := by
  rintro g ⟨k, hk, rfl⟩
  rw [mul_smul, hk]

theorem option_3 {M X : Type} [Monoid M] [MulAction M X] (x : X) :
    ∀ g : M, ∃! y : X, g • x = y := fun g => ⟨g • x, rfl, fun _ hy => hy.symm⟩

theorem options_1_2_for_groups {G X : Type} [Group G] [MulAction G X] (x : X) (h : G) :
    (∀ g : G, g • x = h • x → ∃ k : G, k • x = x ∧ g = h * k) ∧
    (∀ k k' : G, h * k = h * k' → k = k') := by
  refine ⟨?_, fun k k' hk => mul_left_cancel hk⟩
  intro g hg
  refine ⟨h⁻¹ * g, ?_, by simp⟩
  rw [mul_smul, hg, inv_smul_smul]

def cq : Function.End (Fin 3) := fun _ => 1
def cr : Function.End (Fin 3) := fun _ => 2

/-- The submonoid `{1, cq, cr}`. -/
def M : Submonoid (Function.End (Fin 3)) where
  carrier := {f | f = 1 ∨ f = cq ∨ f = cr}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)

def e1 : M := ⟨1, Or.inl rfl⟩
def mq : M := ⟨cq, Or.inr (Or.inl rfl)⟩
def mr : M := ⟨cr, Or.inr (Or.inr rfl)⟩

/-- The action of the submonoid is application. -/
theorem smul_def (m : M) (i : Fin 3) : m • i = (m : Function.End (Fin 3)) i := rfl

theorem cq_ne_one : (1 : Function.End (Fin 3)) ≠ cq := fun h => by
  have : (0 : Fin 3) = 1 := congrFun h 0
  exact absurd this (by decide)

/-- Option 1 fails. -/
theorem option_1_fails :
    e1 • (1 : Fin 3) = mq • (1 : Fin 3) ∧ ¬ ∃ k : M, k • (1 : Fin 3) = 1 ∧ e1 = mq * k := by
  refine ⟨rfl, ?_⟩
  rintro ⟨⟨k, hk⟩, -, h⟩
  have h' : (1 : Function.End (Fin 3)) = cq * k := congrArg Subtype.val h
  have : (0 : Fin 3) = 1 := congrFun h' 0
  exact absurd this (by decide)

/-- Option 2 fails. -/
theorem option_2_fails :
    e1 • (1 : Fin 3) = 1 ∧ mq • (1 : Fin 3) = 1 ∧ e1 ≠ mq ∧ mr * e1 = mr * mq := by
  refine ⟨rfl, rfl, ?_, Subtype.ext rfl⟩
  intro h
  exact cq_ne_one (congrArg Subtype.val h)

theorem certificate :
    (∀ (M X : Type) [Monoid M] [MulAction M X] (x : X) (h : M),
      ∀ g : M, (∃ k : M, k • x = x ∧ g = h * k) → g • x = h • x) ∧
    (∀ (M X : Type) [Monoid M] [MulAction M X] (x : X), ∀ g : M, ∃! y : X, g • x = y) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (h : G),
      (∀ g : G, g • x = h • x → ∃ k : G, k • x = x ∧ g = h * k) ∧
      (∀ k k' : G, h * k = h * k' → k = k')) ∧
    (∀ (m : M) (i : Fin 3), m • i = (m : Function.End (Fin 3)) i) ∧
    (e1 • (1 : Fin 3) = mq • (1 : Fin 3) ∧
      ¬ ∃ k : M, k • (1 : Fin 3) = 1 ∧ e1 = mq * k) ∧
    (e1 • (1 : Fin 3) = 1 ∧ mq • (1 : Fin 3) = 1 ∧ e1 ≠ mq ∧ mr * e1 = mr * mq) :=
  ⟨fun _ _ _ _ x h => option_0 x h, fun _ _ _ _ x => option_3 x,
    fun _ _ _ _ x h => options_1_2_for_groups x h, smul_def, option_1_fails, option_2_fails⟩

end Arche.Developments.OrbitMapFibres.Check09
