import Arche.Lessons.First.W2Structures.Clock

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim6
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.IrreducibleGroups Arche.Lessons.First.W2Structures.Clock

/-!
Certificate for the claim `m6` of `dev.alg.structures.first.once-for-all`, stated for the clock in the
section "Dividing twice". `abAlg (ZMod n)` is the group `ℤ/n` with the keys `0`, change of sign and
`+`. `α ≤ β` says that `β` contains `α`.
-/

/-- "Same modulo `d`" on the hours `0, ..., n - 1`. -/
def Same (n d : ℕ) (a b : ZMod n) : Prop := a.val % d = b.val % d

/-- The argument of the page. The heap of `0` is a subgroup. If it contains the multiples of `3` and
one more hour, it contains `1`, and so everything. -/
theorem above_three (β : Cong (abAlg (ZMod 12))) (h : diff (3 : ZMod 12) ≤ β) :
    β = diff (3 : ZMod 12) ∨ β = diff (1 : ZMod 12) := by
  by_cases k : β ≤ diff (3 : ZMod 12)
  · exact Or.inl (cong_le_antisymm k h)
  right
  have key (d : ZMod 12) (e : congSubgroup β = AddSubgroup.zmultiples d) : β = diff d :=
    congSubgroup.injective (e.trans (congSubgroup_diff d).symm)
  refine key 1 (le_antisymm (fun x _ => (mem_iff_dvd 1 x).2 (one_dvd x)) ?_)
  rw [AddSubgroup.zmultiples_le]
  have m (c : ZMod 12) : 3 * c ∈ congSubgroup β :=
    h (3 * c : ZMod 12) (0 : ZMod 12) ⟨c, sub_zero _⟩
  obtain ⟨x, hx, nx⟩ : ∃ x ∈ congSubgroup β, ¬ ∃ c : ZMod 12, x = 3 * c := by
    by_contra t
    push Not at t
    exact k (congSubgroup.le_iff_le.1 fun x hx => by
      rw [congSubgroup_diff, mem_iff_dvd]
      exact t x hx)
  obtain ⟨c, e | e⟩ := (by decide : ∀ x : ZMod 12, (¬ ∃ c, x = 3 * c) →
    ∃ c, 1 = x + 3 * c ∨ 1 = -x + 3 * c) x nx
  · exact e ▸ (congSubgroup β).add_mem hx (m c)
  · exact e ▸ (congSubgroup β).add_mem ((congSubgroup β).neg_mem hx) (m c)

/-- "Same modulo 3" and "all related" are different. -/
theorem three_ne_one : diff (3 : ZMod 12) ≠ diff (1 : ZMod 12) := fun e => by
  have h := diff_one (n := 12) 1 0
  rw [← e] at h
  exact (by decide : ¬ ∃ c : ZMod 12, 1 - 0 = 3 * c) h

/-- The two congruences that contain "same modulo 3". -/
theorem two_above : {β | diff (3 : ZMod 12) ≤ β}.ncard = 2 := by
  refine Set.ncard_eq_two.2 ⟨_, _, three_ne_one, Set.ext fun β => ⟨above_three β, ?_⟩⟩
  rintro (rfl | rfl)
  · exact cong_le_refl _
  · exact le_one _

/-- The congruences of `ℤ/3`: a subgroup of `ℤ/3` is `0` or everything. -/
theorem congruences_three (γ : Cong (abAlg (ZMod 3))) :
    γ = diff (0 : ZMod 3) ∨ γ = diff (1 : ZMod 3) := by
  have key (d : ZMod 3) (e : congSubgroup γ = AddSubgroup.zmultiples d) : γ = diff d :=
    congSubgroup.injective (e.trans (congSubgroup_diff d).symm)
  obtain ⟨j, hj, e⟩ := subgroups_zmod (p := 3) (k := 1) Nat.prime_three (congSubgroup γ)
  interval_cases j
  · exact Or.inr (key 1 e)
  · exact Or.inl (key 0 e)

/-- The two congruences of `ℤ/3` are different. -/
theorem two_three : Nat.card (Cong (abAlg (ZMod 3))) = 2 := by
  have h01 : diff (0 : ZMod 3) ≠ diff (1 : ZMod 3) := fun e => by
    have h := diff_one (n := 3) 1 0
    rw [← e] at h
    exact (by decide : ¬ ∃ c : ZMod 3, 1 - 0 = 0 * c) h
  rw [← Set.ncard_univ]
  exact Set.ncard_eq_two.2 ⟨_, _, h01, (Set.eq_univ_of_forall congruences_three).symm⟩

/-- The claim `m6`. -/
theorem certificate :
    ∃ α : Cong (abAlg (ZMod 12)), (∀ a b : ZMod 12, α.rel a b ↔ Same 12 3 a b) ∧
      -- "same modulo 3" and "all related" are congruences that contain `α`, and every congruence
      -- that contains `α` is one of them
      (∀ r : ZMod 12 → ZMod 12 → Prop,
        (∃ β : Cong (abAlg (ZMod 12)), α ≤ β ∧ β.rel = r) ↔ r = Same 12 3 ∨ r = fun _ _ => True) ∧
      -- these are two different ones
      {β | α ≤ β}.ncard = 2 ∧
      -- the heap of `0` in such a congruence is `{0, 3, 6, 9}` or everything
      (∀ β : Cong (abAlg (ZMod 12)), α ≤ β →
        {x : ZMod 12 | β.rel x (0 : ZMod 12)} = {0, 3, 6, 9} ∨
          {x : ZMod 12 | β.rel x (0 : ZMod 12)} = Set.univ) ∧
      -- the group of the three classes is `ℤ/3`, and it has exactly two congruences
      Isomorphic α.quotient (abAlg (ZMod 3)) ∧ Nat.card (Cong α.quotient) = 2 ∧
      Nat.card (Cong (abAlg (ZMod 3))) = 2 ∧
      -- on `ℤ/3` they are equality and "all related"
      ∀ r : ZMod 3 → ZMod 3 → Prop, (∃ γ : Cong (abAlg (ZMod 3)), γ.rel = r) ↔
        r = Eq ∨ r = fun _ _ => True := by
  have r3 : (diff (3 : ZMod 12)).rel = Same 12 3 := funext fun a => funext fun b => propext
    ((by unfold Same; decide : ∀ a b : ZMod 12, (∃ c, a - b = 3 * c) ↔ Same 12 3 a b) a b)
  have r1 : (diff (1 : ZMod 12)).rel = fun _ _ => True := funext fun a => funext fun b =>
    propext (iff_true_intro (diff_one (n := 12) a b))
  have s0 : (diff (0 : ZMod 3)).rel = Eq := funext fun a => funext fun b => propext
    ((by decide : ∀ a b : ZMod 3, (∃ c, a - b = 0 * c) ↔ a = b) a b)
  have s1 : (diff (1 : ZMod 3)).rel = fun _ _ => True := funext fun a => funext fun b =>
    propext (iff_true_intro (diff_one (n := 3) a b))
  refine ⟨diff (3 : ZMod 12), fun a b => iff_of_eq (congrFun (congrFun r3 a) b), fun r => ⟨?_, ?_⟩,
    two_above, fun β h => ?_, ?_, ?_, two_three, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨β, h, rfl⟩
    rcases above_three β h with rfl | rfl
    · exact Or.inl r3
    · exact Or.inr r1
  · rintro (rfl | rfl)
    · exact ⟨_, cong_le_refl _, r3⟩
    · exact ⟨_, le_one _, r1⟩
  · rcases above_three β h with rfl | rfl
    · left
      ext x
      change (∃ c : ZMod 12, x - 0 = 3 * c) ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9
      revert x; decide
    · exact Or.inr (Set.eq_univ_of_forall fun x => diff_one (n := 12) x 0)
  · obtain ⟨E, hE, -⟩ := quotient_iso _ three_ker
    exact ⟨E, hE⟩
  · -- the theorem on the congruences of a quotient
    rw [← Nat.card_congr (Equiv.ofBijective _ (over_bijective (diff (3 : ZMod 12))))]
    exact two_above
  · rintro ⟨γ, rfl⟩
    rcases congruences_three γ with rfl | rfl
    · exact Or.inl s0
    · exact Or.inr s1
  · rintro (rfl | rfl)
    · exact ⟨_, s0⟩
    · exact ⟨_, s1⟩

end Arche.Developments.OnceForAll.Claim6
