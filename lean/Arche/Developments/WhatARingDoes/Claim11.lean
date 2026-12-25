import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim11

/-!
Certificate for the claim `m11` of `dev.mod.first.action.what-a-ring-does`, stated in the problem
"Without the last law". The action, which need not obey `1a = a`, is a function `act : R → A → A`,
and the other three laws are hypotheses about it.
-/

section

variable {R A : Type*} [Ring R] [AddCommGroup A] (act : R → A → A)

/-- `A₁`, the elements with `1a = a`. -/
def Fixed : Set A := {a | act 1 a = a}

/-- `A₀`, the elements with `1a = 0`. -/
def Killed : Set A := {a | act 1 a = 0}

end

/-- The claim `m11`. -/
theorem certificate (R A : Type*) [Ring R] [AddCommGroup A] (act : R → A → A)
    (act_add : ∀ r a b, act r (a + b) = act r a + act r b)
    (add_act : ∀ r s a, act (r + s) a = act r a + act s a)
    (mul_act : ∀ r s a, act (r * s) a = act r (act s a)) :
    -- every `a` is `b + c` with `b` in `A₁` and `c` in `A₀` in exactly one way
    (∀ a : A, ∃! x : A × A, x.1 ∈ Fixed act ∧ x.2 ∈ Killed act ∧ a = x.1 + x.2) ∧
    -- with `b = 1a`
    (∀ a b c : A, b ∈ Fixed act → c ∈ Killed act → a = b + c → b = act 1 a) ∧
    -- `ra = 0` for all `r` in `R` and `a` in `A₀`
    (∀ (r : R) (a : A), a ∈ Killed act → act r a = 0) ∧
    -- `ra` lies in `A₁` for all `r` in `R` and `a` in `A`
    (∀ (r : R) (a : A), act r a ∈ Fixed act) ∧
    -- `A₁` is a subgroup, and a module with this action; `A₀` is a subgroup too
    (∃ (H : AddSubgroup A) (_ : Module R H), (H : Set A) = Fixed act ∧
      ∀ (r : R) (a : H), ((r • a : H) : A) = act r a) ∧
    (∃ H : AddSubgroup A, (H : Set A) = Killed act) := by
  have act_zero : ∀ r, act r 0 = 0 := fun r => by
    have h := act_add r 0 0
    rwa [add_zero, left_eq_add] at h
  have act_neg : ∀ r a, act r (-a) = -act r a := fun r a => by
    rw [eq_neg_iff_add_eq_zero, ← act_add, neg_add_cancel, act_zero]
  have fixed : ∀ (r : R) (a : A), act 1 (act r a) = act r a := fun r a => by
    rw [← mul_act, one_mul]
  have first : ∀ a b c : A, b ∈ Fixed act → c ∈ Killed act → a = b + c → b = act 1 a := by
    rintro a b c hb hc rfl
    rw [act_add, show act 1 b = b from hb, show act 1 c = 0 from hc, add_zero]
  let H : AddSubgroup A :=
    { carrier := Fixed act
      zero_mem' := act_zero 1
      add_mem' := fun {a b} ha hb => by
        change act 1 (a + b) = a + b
        rw [act_add, show act 1 a = a from ha, show act 1 b = b from hb]
      neg_mem' := fun {a} ha => by
        change act 1 (-a) = -a
        rw [act_neg, show act 1 a = a from ha] }
  let K : AddSubgroup A :=
    { carrier := Killed act
      zero_mem' := act_zero 1
      add_mem' := fun {a b} ha hb => by
        change act 1 (a + b) = 0
        rw [act_add, show act 1 a = 0 from ha, show act 1 b = 0 from hb, add_zero]
      neg_mem' := fun {a} ha => by
        change act 1 (-a) = 0
        rw [act_neg, show act 1 a = 0 from ha, neg_zero] }
  let S : SMul R H := ⟨fun r a => ⟨act r a, fixed r a⟩⟩
  let M : Module R H := Module.ofMinimalAxioms (fun r a b => Subtype.ext (act_add r a b))
    (fun r s a => Subtype.ext (add_act r s a)) (fun r s a => Subtype.ext (mul_act r s a))
    (fun a => Subtype.ext a.2)
  refine ⟨fun a => ⟨(act 1 a, a - act 1 a), ⟨fixed 1 a, ?_, (add_sub_cancel _ _).symm⟩, ?_⟩,
    first, fun r a ha => ?_, fixed, ⟨H, M, rfl, fun _ _ => rfl⟩, ⟨K, rfl⟩⟩
  · change act 1 (a - act 1 a) = 0
    rw [sub_eq_add_neg, act_add, act_neg, fixed, add_neg_cancel]
  · rintro ⟨b, c⟩ ⟨hb, hc, h⟩
    have hb' : b = act 1 a := first a b c hb hc h
    have hc' : a = b + c := h
    refine Prod.ext hb' ?_
    change c = a - act 1 a
    rw [← hb', hc', add_sub_cancel_left]
  · rw [← mul_one r, mul_act, show act 1 a = 0 from ha, act_zero]

end Arche.Developments.WhatARingDoes.Claim11
