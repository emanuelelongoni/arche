import Arche.Lessons.GroupProofs.FreeWords1.Shared
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-! In a product of two reduced words all cancellation happens at the junction. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation

open FreeGroup Shared

variable {X : Type*}

/-- `v` is reached from `u` by exactly `n` removal steps. -/
inductive Steps : ℕ → List (X × Bool) → List (X × Bool) → Prop
  | zero (u : List (X × Bool)) : Steps 0 u u
  | succ {n : ℕ} {u v w : List (X × Bool)} : Red.Step u v → Steps n v w → Steps (n + 1) u w

theorem Steps.red {n : ℕ} {u v : List (X × Bool)} (h : Steps n u v) : Red u v := by
  induction h with
  | zero => exact Red.refl
  | succ s _ ih => exact (Red.Step.to_red s).trans ih

/-- `u` ends with `c` and `v` begins with `c⁻¹`. -/
def Cancels (u v c : List (X × Bool)) : Prop := c <:+ u ∧ invRev c <+: v

/-- `c` is a longest block that cancels at the junction of `u` and `v`. -/
def Longest (u v c : List (X × Bool)) : Prop :=
  Cancels u v c ∧ ∀ c', Cancels u v c' → c'.length ≤ c.length

/-- A longest block exists: the empty word cancels, and no block is longer than `u`. -/
theorem exists_longest (u v : List (X × Bool)) : ∃ c, Longest u v c := by
  let S : Set ℕ := {n | ∃ c, Cancels u v c ∧ c.length = n}
  have ne : S.Nonempty := ⟨0, [], ⟨List.nil_suffix, List.nil_prefix⟩, rfl⟩
  have bdd : BddAbove S := ⟨u.length, by rintro _ ⟨c, hc, rfl⟩; exact hc.1.length_le⟩
  obtain ⟨c, hc, e⟩ := Nat.sSup_mem ne bdd
  exact ⟨c, hc, fun c' hc' => e ▸ le_csSup bdd ⟨c', hc', rfl⟩⟩

/-- A suffix of `u` is fixed by its length, so the longest block is unique. -/
theorem longest_unique {u v c c' : List (X × Bool)} (h : Longest u v c) (h' : Longest u v c') :
    c = c' := by
  have e : c.length = c'.length := le_antisymm (h'.2 c h.1) (h.2 c' h'.1)
  exact (List.suffix_of_suffix_length_le h.1.1 h'.1.1 e.le).eq_of_length e

/-- `u' c c⁻¹ v'` reduces to `u' v'` in `ℓ(c)` steps. -/
theorem steps_middle (u' v' c : List (X × Bool)) :
    Steps c.length (u' ++ c ++ (invRev c ++ v')) (u' ++ v') := by
  induction c using List.reverseRecOn with
  | nil => simpa [invRev] using Steps.zero (u' ++ v')
  | append_singleton d z ih =>
    rw [List.length_append, List.length_singleton]
    refine .succ ?_ ih
    have e₁ : u' ++ (d ++ [z]) ++ (invRev (d ++ [z]) ++ v') =
        (u' ++ d) ++ (z.1, z.2) :: (z.1, !z.2) :: (invRev d ++ v') := by
      rw [invRev_concat]
      simp [bar]
    have e₂ : u' ++ d ++ (invRev d ++ v') = (u' ++ d) ++ (invRev d ++ v') := rfl
    rw [e₁, e₂]
    exact .not

/-- What is left after cancelling the longest block is reduced. -/
theorem isReduced_rest {u' v' c : List (X × Bool)} (hu : IsReduced (u' ++ c))
    (hv : IsReduced (invRev c ++ v')) (h : Longest (u' ++ c) (invRev c ++ v') c) :
    IsReduced (u' ++ v') := by
  rw [isReduced_append]
  refine ⟨(isReduced_append.mp hu).1, (isReduced_append.mp hv).2.1, fun z hz z' hz' e => ?_⟩
  obtain ⟨u'', rfl⟩ := List.getLast?_eq_some_iff.mp hz
  obtain ⟨v'', rfl⟩ := List.head?_eq_some_iff.mp hz'
  subst e
  have longer : Cancels (u'' ++ [z] ++ c) (invRev c ++ bar z :: v'') (z :: c) :=
    ⟨⟨u'', by simp⟩, ⟨v'', by simp [invRev_cons']⟩⟩
  have := h.2 _ longer
  simp at this

/-- `grp.free.reduced-product-length.proof-cancel-at-the-junction`. Let `u` and `v` be reduced. Among
the words `c` such that `u` ends with `c` and `v` begins with `c⁻¹` there is exactly one of greatest
length. If `u = u' c` and `v = c⁻¹ v'`, then `u v` reduces to `u' v'` in `ℓ(c)` removal steps, `u' v'`
is reduced, it is the reduced form of `u v`, and the length of the reduced form is
`ℓ(u) + ℓ(v) - 2 ℓ(c)`. -/
theorem reduced_product [DecidableEq X] (u v : List (X × Bool)) (hu : IsReduced u)
    (hv : IsReduced v) :
    (∃! c, Longest u v c) ∧
    ∀ c, Longest u v c → ∃! s : List (X × Bool) × List (X × Bool),
      (u = s.1 ++ c ∧ v = invRev c ++ s.2) ∧
      Steps c.length (u ++ v) (s.1 ++ s.2) ∧ IsReduced (s.1 ++ s.2) ∧
      reduce (u ++ v) = s.1 ++ s.2 ∧
      ((reduce (u ++ v)).length : ℤ) = u.length + v.length - 2 * c.length := by
  obtain ⟨c₀, h₀⟩ := exists_longest u v
  refine ⟨⟨c₀, h₀, fun c h => longest_unique h h₀⟩, fun c h => ?_⟩
  obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := h.1
  have st := steps_middle u' v' c
  have red := isReduced_rest hu hv h
  have e : reduce (u' ++ c ++ (invRev c ++ v')) = u' ++ v' :=
    (reduce.eq_of_red st.red).trans red.reduce_eq
  refine ⟨(u', v'), ⟨⟨rfl, rfl⟩, st, red, e, ?_⟩, ?_⟩
  · rw [e]
    simp only [List.length_append, invRev_length]
    push_cast
    ring
  · rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, -⟩
    exact Prod.ext (List.append_cancel_right h₁).symm (List.append_cancel_left h₂).symm

end Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation
