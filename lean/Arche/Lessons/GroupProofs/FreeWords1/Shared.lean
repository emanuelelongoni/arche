import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group

/-! Facts on reduced and cyclically reduced words that several files of this folder use. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.Shared

open FreeGroup

variable {X : Type*}

/-- The formal inverse of a letter. -/
def bar (y : X × Bool) : X × Bool := (y.1, !y.2)

@[simp] theorem bar_bar (y : X × Bool) : bar (bar y) = y := by simp [bar]

theorem mk_bar (y : X × Bool) : FreeGroup.mk [bar y] = (FreeGroup.mk [y])⁻¹ := rfl

theorem invRev_concat (u : List (X × Bool)) (y : X × Bool) :
    invRev (u ++ [y]) = bar y :: invRev u := by simp [invRev, bar]

theorem invRev_cons' (y : X × Bool) (u : List (X × Bool)) :
    invRev (y :: u) = invRev u ++ [bar y] := by simp [invRev, bar]

/-- Mathlib's condition on two neighbouring letters says that the second is not the inverse of the
first. -/
theorem compatible_iff (a b : X × Bool) : (a.1 = b.1 → a.2 = b.2) ↔ b ≠ bar a := by
  obtain ⟨a, s⟩ := a
  obtain ⟨b, t⟩ := b
  simp only [bar, ne_eq, Prod.mk.injEq, not_and]
  constructor
  · rintro h rfl e
    cases h rfl
    cases s <;> simp at e
  · rintro h rfl
    have := h rfl
    cases s <;> cases t <;> simp_all

/-- A concatenation is reduced iff both factors are and no inverse pair stands at the junction. -/
theorem isReduced_append {u v : List (X × Bool)} : IsReduced (u ++ v) ↔
    IsReduced u ∧ IsReduced v ∧ ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, b ≠ bar a := by
  simp only [FreeGroup.IsReduced, List.isChain_append, compatible_iff]

theorem isReduced_invRev {u : List (X × Bool)} (h : IsReduced u) : IsReduced (invRev u) := by
  classical
  rw [isReduced_iff_reduce_eq] at h ⊢
  rw [reduce_invRev, h]

/-- Reduced words that are equal in the free group are equal as words. -/
theorem eq_of_mk {u v : List (X × Bool)} (hu : IsReduced u) (hv : IsReduced v)
    (h : FreeGroup.mk u = FreeGroup.mk v) : u = v := by
  classical
  have := reduce.sound h
  rwa [hu.reduce_eq, hv.reduce_eq] at this

/-- `w` is cyclically reduced iff `w w` is reduced. -/
theorem cyclic_iff {w : List (X × Bool)} : IsCyclicallyReduced w ↔ IsReduced (w ++ w) := by
  rw [isReduced_append, isCyclicallyReduced_iff]
  simp only [compatible_iff]
  tauto

/-- Rotations of a cyclically reduced word are cyclically reduced. -/
theorem cyclic_rotate {p q : List (X × Bool)} (h : IsCyclicallyReduced (p ++ q)) :
    IsCyclicallyReduced (q ++ p) := by
  rw [cyclic_iff]
  have := (h.flatten_replicate 3).isReduced
  refine this.infix ⟨p, q, ?_⟩
  simp [List.replicate_succ]

/-- The words `p`, `q` and the integer `k` of the description of the conjugators:
`d = pq` and `c = qp` as words, and `g = d ^ k p` in the free group. -/
def Turns (c d : List (X × Bool)) (g : FreeGroup X) : Prop :=
  ∃ (p q : List (X × Bool)) (k : ℤ), d = p ++ q ∧ c = q ++ p ∧
    g = FreeGroup.mk d ^ k * FreeGroup.mk p

/-- If `d = pq`, `c = qp` and `g = d ^ k p`, then `g c g⁻¹ = d`. -/
theorem Turns.conj {c d : List (X × Bool)} {g : FreeGroup X} (h : Turns c d g) :
    g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d := by
  obtain ⟨p, q, k, rfl, rfl, rfl⟩ := h
  rw [← mul_mk, ← mul_mk]
  have comm := ((Commute.refl (FreeGroup.mk p * FreeGroup.mk q)).zpow_left k).eq
  generalize (FreeGroup.mk p * FreeGroup.mk q) ^ k = D at comm
  calc D * FreeGroup.mk p * (FreeGroup.mk q * FreeGroup.mk p) * (D * FreeGroup.mk p)⁻¹
      = D * (FreeGroup.mk p * FreeGroup.mk q) * D⁻¹ := by group
    _ = FreeGroup.mk p * FreeGroup.mk q := by rw [comm, mul_inv_cancel_right]

/-- `c` is a rotation of `d` iff `d = pq` and `c = qp` for some words `p, q`. -/
theorem isRotated_iff_split {A : Type*} {c d : List A} :
    c.IsRotated d ↔ ∃ p q, d = p ++ q ∧ c = q ++ p := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h.symm
    exact ⟨d.take n, d.drop n, (List.take_append_drop n d).symm,
      List.rotate_eq_drop_append_take hn⟩
  · rintro ⟨p, q, rfl, rfl⟩
    exact List.isRotated_append

/-- What the description of the conjugators says about conjugacy. -/
theorem isConj_iff_isRotated {c d : List (X × Bool)}
    (h : ∀ g : FreeGroup X, g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d ↔ Turns c d g) :
    IsConj (FreeGroup.mk c) (FreeGroup.mk d) ↔ c.IsRotated d := by
  rw [isConj_iff, isRotated_iff_split]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨p, q, _, h₁, h₂, _⟩ := (h g).mp hg
    exact ⟨p, q, h₁, h₂⟩
  · rintro ⟨p, q, h₁, h₂⟩
    exact ⟨_, (h _).mpr ⟨p, q, 0, h₁, h₂, rfl⟩⟩

end Arche.Lessons.GroupProofs.FreeWords1.Shared
