import Arche.Lessons.First.W1Numbers.Recursion

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim5

/-!
Certificate for the claim `m5` of `dev.set.numbers.recursion.postman`, the problem "Every order, and no
empty door".
-/

open Arche.Lessons.First.W1Numbers.Recursion

universe u v

/-- In the town `N` every order whose values lie in a set of the universe `v` can be carried out, and
no door stays empty: there is exactly one map with the two equations. -/
def EveryOrder {N : Type u} (zero : N) (s : N → N) : Prop :=
  ∀ (Y : Type v) (c : Y) (g : Y → Y), ∃! r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (r n)

variable {N : Type u} {zero : N} {s : N → N}

/-- A map with the equations of the identity is the identity. -/
theorem eq_self (h : EveryOrder.{u, u} zero s) {a : N → N} (h0 : a zero = zero)
    (hs : ∀ n, a (s n) = s (a n)) (n : N) : a n = n :=
  congrFun ((h N zero s).unique ⟨h0, hs⟩ ⟨rfl, fun _ => rfl⟩ : a = fun n => n) n

/-- The three postulates follow, with the three orders of the solution. -/
theorem postulates (h : EveryOrder.{u, u} zero s) : Postulates zero s where
  succ_ne_zero n e := by
    -- `false` on the first door, `true` on all others
    obtain ⟨r, ⟨h0, hs⟩, -⟩ := h (ULift Bool) ⟨false⟩ fun _ => ⟨true⟩
    have h1 := hs n
    rw [e, h0] at h1
    exact Bool.false_ne_true (congrArg ULift.down h1)
  succ_cancel m n e := by
    -- the postman remembers the last house
    obtain ⟨r, ⟨h0, hs⟩, -⟩ := h (N × N) (zero, zero) fun p => (s p.1, p.1)
    have h1 : ∀ n, (r n).1 = n :=
      eq_self h (congrArg Prod.fst h0) fun n => congrArg Prod.fst (hs n)
    have h2 : ∀ n, (r (s n)).2 = n := fun n => (congrArg Prod.snd (hs n)).trans (h1 n)
    rw [← h2 m, e, h2 n]
  subset_induction A h0 hs := by
    -- the subset itself is the set of the values
    obtain ⟨r, ⟨r0, rs⟩, -⟩ := h A ⟨zero, h0⟩ fun a => ⟨s a.1, hs a.1 a.2⟩
    have h1 : ∀ n, (r n : N) = n :=
      eq_self h (congrArg Subtype.val r0) fun n => congrArg Subtype.val (rs n)
    exact Set.eq_univ_of_forall fun n => h1 n ▸ (r n).2

/-- The claim `m5`. -/
theorem certificate (N : Type u) (zero : N) (s : N → N) :
    -- if every order with values in a set of the universe of `N` has exactly one map, the postulates hold
    ((∀ (Y : Type u) (c : Y) (g : Y → Y), ∃! r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (r n)) →
      (∀ n, s n ≠ zero) ∧ Function.Injective s ∧
        ∀ A : Set N, zero ∈ A → (∀ n, n ∈ A → s n ∈ A) → A = Set.univ) ∧
    -- conversely, with values in a set of any universe
    ((∀ n, s n ≠ zero) ∧ Function.Injective s ∧
        (∀ A : Set N, zero ∈ A → (∀ n, n ∈ A → s n ∈ A) → A = Set.univ) →
      ∀ (Y : Type v) (c : Y) (g : Y → Y), ∃! r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (r n)) := by
  refine ⟨fun h => ?_, fun h Y c g => iteration ⟨h.1, fun _ _ e => h.2.1 e, h.2.2⟩ c g⟩
  have p := postulates h
  exact ⟨p.1, fun m n => p.2 m n, p.3⟩

end Arche.Developments.Postman.Claim5
