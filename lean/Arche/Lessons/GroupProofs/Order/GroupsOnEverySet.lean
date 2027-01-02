import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# With choice, every non-empty set carries a group: finite subsets under symmetric difference
-/

namespace Arche.Lessons.GroupProofs.Order.GroupsOnEverySet

open scoped symmDiff

universe u

section Transport

variable {X : Type u} {G : Type*} [Group G]

/-- Transport of structure: `x * y = β⁻¹(β(x)β(y))` makes `X` a group. -/
@[instance_reducible]
def transport (β : X ≃ G) : Group X where
  mul x y := β.symm (β x * β y)
  one := β.symm 1
  inv x := β.symm (β x)⁻¹
  mul_assoc x y z := by
    change β.symm (β (β.symm (β x * β y)) * β z) = β.symm (β x * β (β.symm (β y * β z)))
    rw [β.apply_symm_apply, β.apply_symm_apply, mul_assoc]
  one_mul x := by
    change β.symm (β (β.symm 1) * β x) = x
    rw [β.apply_symm_apply, one_mul, β.symm_apply_apply]
  mul_one x := by
    change β.symm (β x * β (β.symm 1)) = x
    rw [β.apply_symm_apply, mul_one, β.symm_apply_apply]
  inv_mul_cancel x := by
    change β.symm (β (β.symm (β x)⁻¹) * β x) = β.symm 1
    rw [β.apply_symm_apply, inv_mul_cancel]

end Transport

section FiniteSubsets

variable (X : Type u)

open Classical in
/-- Associativity: both sides hold the elements of an odd number of the three sets. -/
theorem symmDiff_assoc' (A B C : Finset X) : (A ∆ B) ∆ C = A ∆ (B ∆ C) := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

open Classical in
/-- `Fin(X)` is a group under symmetric difference, with `∅` as identity and `A ∆ A = ∅`. -/
@[instance_reducible]
noncomputable def finiteSubsets : Group (Finset X) where
  mul A B := A ∆ B
  one := ∅
  inv A := A
  mul_assoc := symmDiff_assoc' X
  one_mul A := by
    change ∅ ∆ A = A
    ext x; simp [Finset.mem_symmDiff]
  mul_one A := by
    change A ∆ ∅ = A
    ext x; simp [Finset.mem_symmDiff]
  inv_mul_cancel A := by
    change A ∆ A = ∅
    ext x; simp

end FiniteSubsets

section Injection

variable {X : Type u}

/-- The maps `ι_n : X^n → X`: `ι_1(x) = x`, and each further entry is absorbed by `b`. A tuple is a
list; the value at the empty list plays no part. -/
def absorb (b : X × X → X) (x₀ : X) : List X → X
  | [] => x₀
  | [x] => x
  | x :: y :: l => b (absorb b x₀ (y :: l), x)

/-- `ι_n` is injective, by induction on `n`. -/
theorem absorb_injective {b : X × X → X} (hb : Function.Injective b) (x₀ : X) :
    ∀ l l' : List X, l.length = l'.length → absorb b x₀ l = absorb b x₀ l' → l = l'
  | [], [], _, _ => rfl
  | [x], [x'], _, h => congrArg (fun t => [t]) h
  | x :: y :: l, x' :: y' :: l', len, h => by
    have e := Prod.ext_iff.mp (hb h)
    have tail := absorb_injective hb x₀ (y :: l) (y' :: l') (Nat.succ.inj len) e.1
    rw [tail, show x = x' from e.2]
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | [_], _ :: _ :: _, len, _ => by simp at len
  | _ :: _ :: _, [_], len, _ => by simp at len

/-- An injection `Fin(X) → X`: list every finite subset, send `A` to `(|A|, ι(t(A)))`, and inject
`ℕ × X` into `X` by a countable subset of `X` and `b`. -/
theorem finset_injects {b : X × X → X} (hb : Function.Injective b) {e : ℕ → X}
    (he : Function.Injective e) :
    ∃ f : Finset X → X, Function.Injective f := by
  -- the choice of a listing `t(A)` for every `A` at once
  have listing : ∀ A : Finset X, ∃ l : List X, l.length = A.card ∧ ∀ x, x ∈ l ↔ x ∈ A := fun A =>
    ⟨A.toList, A.length_toList, fun _ => Finset.mem_toList⟩
  choose t len mem using listing
  refine ⟨fun A => b (e A.card, absorb b (e 0) (t A)), fun A B h => ?_⟩
  have h' := Prod.ext_iff.mp (hb h)
  have card : A.card = B.card := he h'.1
  have same : t A = t B :=
    absorb_injective hb (e 0) _ _ (by rw [len, len, card]) h'.2
  ext x
  rw [← mem A, ← mem B, same]

end Injection

/-- `grp.order.every-set-a-group.proof-finite-subsets-under-symmetric-difference`. A finite set is in
bijection with `ℤ/n`; an infinite one with the group of its finite subsets, by two injections and the
Schröder–Bernstein theorem. The bijection `X × X → X` is Mathlib's, as the prose quotes it. -/
theorem every_set_a_group (X : Type u) (ne : Nonempty X) : Nonempty (Group X) := by
  rcases finite_or_infinite X with fin | inf
  · obtain ⟨n, ⟨list⟩⟩ := Finite.exists_equiv_fin X
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      refine ⟨n - 1, (Nat.succ_pred_eq_of_pos ?_).symm⟩
      exact (Nat.zero_le _).trans_lt (list ne.some).2
    exact ⟨transport (G := Multiplicative (ZMod (m + 1))) (list.trans Multiplicative.ofAdd)⟩
  · -- (C1)
    obtain ⟨b⟩ : Nonempty (X × X ≃ X) := by
      apply Cardinal.eq.mp
      rw [← Cardinal.mul_def]
      exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)
    obtain ⟨g, hg⟩ := finset_injects b.injective (Infinite.natEmbedding X).injective
    -- (C2)
    obtain ⟨β, hβ⟩ := Function.Embedding.schroeder_bernstein
      (f := fun x : X => ({x} : Finset X)) Finset.singleton_injective hg
    let _ := finiteSubsets X
    exact ⟨transport (Equiv.ofBijective β hβ)⟩

end Arche.Lessons.GroupProofs.Order.GroupsOnEverySet
