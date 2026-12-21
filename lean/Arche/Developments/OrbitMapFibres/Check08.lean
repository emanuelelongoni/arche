import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Arche.Developments.OrbitMapFibres.Check08

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-08`.

The set `X = Fin 3` has points `p, q, r = 0, 1, 2`. The monoid `Function.End (Fin 3)` has
`f * g = f ∘ g` and acts on `Fin 3` by application. With `idm = 1`, `cq` the constant map
to `1` and `cr` the constant map to `2`, the set `M = {idm, cq, cr}` is a submonoid.

Claimed: (a) `M` is a submonoid and its three elements are pairwise distinct; (b) the table:
the Finsets `{m ∈ {idm, cq, cr} | m 1 = i}` have cards `0, 2, 1` for `i = 0, 1, 2`;
(c) for `m ∈ M`, `m 1 = 1 ↔ m = idm ∨ m = cq`; (d) the Finset image of `{idm, cq}` under
`k ↦ cr * k` has exactly one element; (e) for `m ∈ M`, `m 1 ∈ {1, 2}` and both values occur,
the stabiliser `{idm, cq}` has `2` elements, and `2 * 2 ≠ 3`.
-/

instance : DecidableEq (Function.End (Fin 3)) :=
  inferInstanceAs (DecidableEq (Fin 3 → Fin 3))

/-- The identity map. -/
def idm : Function.End (Fin 3) := 1

/-- The constant map with value `q = 1`. -/
def cq : Function.End (Fin 3) := fun _ => 1

/-- The constant map with value `r = 2`. -/
def cr : Function.End (Fin 3) := fun _ => 2

/-- The three elements, as a Finset. -/
def Mset : Finset (Function.End (Fin 3)) := {idm, cq, cr}

/-- The submonoid `M = {idm, cq, cr}`. -/
def M : Submonoid (Function.End (Fin 3)) where
  carrier := {f | f = idm ∨ f = cq ∨ f = cr}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)

theorem idm_ne_cq : idm ≠ cq := fun h => by
  have : (0 : Fin 3) = 1 := congrFun h 0
  exact absurd this (by decide)

theorem idm_ne_cr : idm ≠ cr := fun h => by
  have : (0 : Fin 3) = 2 := congrFun h 0
  exact absurd this (by decide)

theorem cq_ne_cr : cq ≠ cr := fun h => by
  have : (1 : Fin 3) = 2 := congrFun h 0
  exact absurd this (by decide)

theorem idm_apply : (idm : Function.End (Fin 3)) 1 = 1 := rfl
theorem cq_apply : (cq : Function.End (Fin 3)) 1 = 1 := rfl
theorem cr_apply : (cr : Function.End (Fin 3)) 1 = 2 := rfl

/-- Part (a): the three elements are pairwise distinct, so `M` has three elements. -/
theorem part_a :
    idm ≠ cq ∧ idm ≠ cr ∧ cq ≠ cr ∧ Mset.card = 3 := by
  refine ⟨idm_ne_cq, idm_ne_cr, cq_ne_cr, ?_⟩
  simp [Mset, idm_ne_cq, idm_ne_cr, cq_ne_cr]

/-- Part (b): the table, as cards of filtered Finsets of `Function.End (Fin 3)`. -/
theorem part_b :
    (Mset.filter (fun m => m 1 = 0)).card = 0 ∧
    (Mset.filter (fun m => m 1 = 1)).card = 2 ∧
    (Mset.filter (fun m => m 1 = 2)).card = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Mset, Finset.filter_insert, Finset.filter_singleton, idm_apply, cq_apply, cr_apply,
      idm_ne_cq, idm_ne_cr, cq_ne_cr]

/-- Part (c): the stabiliser of `1` in `M` is `{idm, cq}`. -/
theorem part_c (m : Function.End (Fin 3)) (hm : m ∈ M) :
    m 1 = 1 ↔ m = idm ∨ m = cq := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  · constructor
    · intro h
      have : (2 : Fin 3) = 1 := h
      exact absurd this (by decide)
    · rintro (h | h)
      · exact absurd h.symm idm_ne_cr
      · exact absurd h.symm cq_ne_cr

/-- Part (d): the translate `cr · {idm, cq}` has one element. -/
theorem part_d :
    cr * idm = cr ∧ cr * cq = cr ∧
    (({idm, cq} : Finset (Function.End (Fin 3))).image (fun k => cr * k)).card = 1 := by
  have h1 : cr * idm = cr := rfl
  have h2 : cr * cq = cr := rfl
  refine ⟨h1, h2, ?_⟩
  rw [Finset.image_insert, Finset.image_singleton, h1, h2]
  simp

/-- Part (e): the orbit of `1` is `{1, 2}`, of size 2, the stabiliser has size 2, and
`2 * 2 ≠ 3`. -/
theorem part_e :
    (∀ m ∈ M, m 1 = 1 ∨ m 1 = 2) ∧
    (∃ m ∈ M, m 1 = 1) ∧ (∃ m ∈ M, m 1 = 2) ∧
    (Mset.image (fun m => m 1)).card = 2 ∧
    (Mset.filter (fun m => m 1 = 1)).card = 2 ∧
    2 * 2 ≠ Mset.card := by
  refine ⟨?_, ⟨idm, Or.inl rfl, rfl⟩, ⟨cr, Or.inr (Or.inr rfl), rfl⟩, ?_, ?_, ?_⟩
  · rintro m (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [Mset, Finset.image_insert, idm_apply, cq_apply, cr_apply]
  · exact part_b.2.1
  · rw [part_a.2.2.2]
    decide

theorem certificate :
    (idm ≠ cq ∧ idm ≠ cr ∧ cq ≠ cr ∧ Mset.card = 3) ∧
    ((Mset.filter (fun m => m 1 = 0)).card = 0 ∧
      (Mset.filter (fun m => m 1 = 1)).card = 2 ∧
      (Mset.filter (fun m => m 1 = 2)).card = 1) ∧
    (∀ m : Function.End (Fin 3), m ∈ M → (m 1 = 1 ↔ m = idm ∨ m = cq)) ∧
    (cr * idm = cr ∧ cr * cq = cr ∧
      (({idm, cq} : Finset (Function.End (Fin 3))).image (fun k => cr * k)).card = 1) ∧
    ((∀ m ∈ M, m 1 = 1 ∨ m 1 = 2) ∧
      (∃ m ∈ M, m 1 = 1) ∧ (∃ m ∈ M, m 1 = 2) ∧
      (Mset.image (fun m => m 1)).card = 2 ∧
      (Mset.filter (fun m => m 1 = 1)).card = 2 ∧
      2 * 2 ≠ Mset.card) :=
  ⟨part_a, part_b, part_c, part_d, part_e⟩

end Arche.Developments.OrbitMapFibres.Check08
