import Arche.Lessons.Depth.Associated
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Does one element kill the whole ideal?

Certificate for `ring.climb.false-common-partner.witness`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.CommonPartner

/-- All sequences of elements of `ℤ/2`, with sums and products entry by entry. -/
abbrev Seq : Type := ℕ → ZMod 2

/-- The sequences with only finitely many entries `1`. -/
def I : Ideal Seq where
  carrier := {a | {n | a n = 1}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset fun n hn => ?_
    have two : ∀ x y : ZMod 2, x + y = 1 → x = 1 ∨ y = 1 := by decide
    exact two (a n) (b n) hn
  smul_mem' := by
    intro c a ha
    refine Set.Finite.subset ha fun n hn => ?_
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Pi.mul_apply] at hn ⊢
    generalize a n = x at *
    generalize c n = y at *
    revert x y
    decide

theorem mem_I {a : Seq} : a ∈ I ↔ {n | a n = 1}.Finite := Iff.rfl

/-- Step 1. `1 - a` has infinitely many entries `1`. -/
theorem infinite_partner {a : Seq} (ha : a ∈ I) : {n | (1 - a) n = 1}.Infinite := by
  refine (Set.Finite.infinite_compl ha).mono fun n hn => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.sub_apply, Pi.one_apply] at hn ⊢
  generalize a n = x at *
  revert x
  decide

/-- Step 1. Each `a ∈ I` is killed by `1 - a ≠ 0`. -/
theorem killed {a : Seq} (ha : a ∈ I) : 1 - a ≠ 0 ∧ a * (1 - a) = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (infinite_partner ha).nonempty
    rw [Set.mem_ofPred_eq, h] at hn
    exact zero_ne_one hn
  · funext n
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply]
    generalize a n = x
    revert x
    decide

/-- The sequence whose only entry `1` is at the place `n`. -/
theorem single_mem (n : ℕ) : (Pi.single n 1 : Seq) ∈ I := by
  refine (Set.finite_singleton n).subset fun m hm => ?_
  by_contra h
  rw [Set.mem_ofPred_eq, Pi.single_eq_of_ne h] at hm
  exact zero_ne_one hm

/-- Step 2. Only `0` kills all of `I`. -/
theorem kills_all {b : Seq} (h : ∀ a ∈ I, a * b = 0) : b = 0 := by
  funext n
  have := congrFun (h _ (single_mem n)) n
  simpa using this

/-- `I` has no finite list of generators: the generators are all `0` at some place `n`. -/
theorem not_fg : ¬ I.FG := by
  rintro ⟨S, hS⟩
  have fin : (⋃ s ∈ S, {n | s n = 1}).Finite :=
    S.finite_toSet.biUnion fun s hs => mem_I.mp (hS ▸ Ideal.subset_span hs)
  obtain ⟨n, hn⟩ := fin.exists_notMem
  have zero : I ≤ RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ZMod 2) n) := by
    rw [← hS]
    refine Ideal.span_le.mpr fun s hs => ?_
    have h1 : s n ≠ 1 := fun h => hn (Set.mem_biUnion hs h)
    change s n = 0
    generalize s n = x at *
    revert x
    decide
  have := zero (single_mem n)
  simp [RingHom.mem_ker] at this

universe u v

/-- The claim holds for ideals that act on a finitely generated module over a Noetherian ring, by
part (c) of `ring.depth.associated`. -/
theorem noetherian_claim {R : Type u} {M : Type v} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (J : Ideal R)
    (h : ∀ a ∈ J, ∃ z : M, z ≠ 0 ∧ a • z = 0) : ∃ z : M, z ≠ 0 ∧ ∀ a ∈ J, a • z = 0 := by
  obtain ⟨z, hz, -⟩ := h 0 J.zero_mem
  have : Nontrivial M := ⟨z, 0, hz⟩
  refine (Depth.Associated.associated (R := R) (M := M)).2.2.1 J fun a ha reg => ?_
  obtain ⟨y, hy, hay⟩ := h a ha
  exact hy (reg (hay.trans (smul_zero a).symm))

/-- Certificate for `ring.climb.false-common-partner.witness`: the claim is false; the ring of the
sequences and its ideal `I` with the two steps; the ideal is not finitely generated, so the ring is
not Noetherian; and the claim holds for Noetherian rings, also for ideals that act on a finitely
generated module. -/
theorem false_common_partner :
    (¬ ∀ (R : Type) [CommRing R] (J : Ideal R), (∀ a ∈ J, ∃ b : R, b ≠ 0 ∧ a * b = 0) →
      ∃ b : R, b ≠ 0 ∧ ∀ a ∈ J, a * b = 0) ∧
    (∀ a ∈ I, 1 - a ≠ 0 ∧ a * (1 - a) = 0) ∧
    (∀ b : Seq, (∀ a ∈ I, a * b = 0) → b = 0) ∧
    ¬ I.FG ∧ ¬ IsNoetherianRing Seq ∧
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (J : Ideal R),
      (∀ a ∈ J, ∃ b : R, b ≠ 0 ∧ a * b = 0) → ∃ b : R, b ≠ 0 ∧ ∀ a ∈ J, a * b = 0) ∧
    (∀ (R : Type u) (M : Type v) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
      [Module.Finite R M] (J : Ideal R),
      (∀ a ∈ J, ∃ z : M, z ≠ 0 ∧ a • z = 0) → ∃ z : M, z ≠ 0 ∧ ∀ a ∈ J, a • z = 0) := by
  refine ⟨fun claim => ?_, fun a => killed, fun b => kills_all, not_fg,
    fun h => not_fg (h.noetherian I), fun R _ _ J h => ?_, fun R M _ _ _ _ _ => noetherian_claim⟩
  · obtain ⟨b, hb, h⟩ := claim Seq I fun a ha => ⟨1 - a, killed ha⟩
    exact hb (kills_all h)
  · exact noetherian_claim J h

end Arche.Lessons.Next.N9Climb.CommonPartner
