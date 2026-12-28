import Arche.Lessons.Next.N9Scalars.NearMisses

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Misses

open Arche.Lessons.Next.N9Scalars
open Arche.Lessons.Next.N9Scalars.Watts
open Arche.Lessons.Next.N9Scalars.NearMisses
open TensorProduct DirectSum

attribute [local instance 10] AddCommGroup.toIntModule

/-- Write out the three map laws bundled in the definition of a construction. -/
def Laws (F : Construction.{0, 0} ℤ) : Prop :=
  (∀ (M : Type) [AddCommGroup M] [Module ℤ M],
    F.map (LinearMap.id : M →ₗ[ℤ] M) = AddMonoidHom.id (F.obj M)) ∧
  (∀ (M N L : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    [AddCommGroup L] [Module ℤ L] (g : N →ₗ[ℤ] L) (f : M →ₗ[ℤ] N),
    F.map (g.comp f) = (F.map g).comp (F.map f)) ∧
  (∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f g : M →ₗ[ℤ] N), F.map (f + g) = F.map f + F.map g)

private theorem laws (F : Construction.{0, 0} ℤ) : Laws F :=
  ⟨F.map_id, fun _ _ _ _ _ _ _ _ _ => F.map_comp, fun _ _ _ _ _ _ => F.map_add⟩

/-- The restriction to elements killed by two preserves sums but loses
surjectivity on reduction modulo two. -/
theorem torsion :
    (∀ (M : Type) [AddCommGroup M] [Module ℤ M], Killed.obj M = {x : M // 2 • x = 0}) ∧
    (∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
      (f : M →ₗ[ℤ] N) (x : Killed.obj M), (Killed.map f x).1 = f x.1) ∧
    Laws Killed ∧ Killed.KeepsSums ∧ Subsingleton (Killed.obj ℤ) ∧
    Nat.card (Killed.obj (ZMod 2)) = 2 ∧
    (Function.Exact two mod2 ∧ Function.Surjective mod2 ∧ ¬ Function.Surjective (Killed.map mod2)) ∧
    ¬ Killed.KeepsCokernels ∧ ¬ IsTensor Killed := by
  obtain ⟨obj,act,sums,ints,_,_,nt,seq,nc⟩ := near_misses.1
  let e : Killed.obj (ZMod 2) ≃ ZMod 2 :=
    ⟨fun x => x.val, fun y => ⟨y,killed_mod2 y⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨obj,act,laws _,sums,ints,?_,seq,nc,nt⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]


/-- Sequences preserve cokernels. The harmonic sequence witnesses failure
of surjectivity for the comparison map, and the sequence of coordinate
vectors witnesses failure to preserve countable direct sums. -/
theorem sequences :
    (∀ (M : Type) [AddCommGroup M] [Module ℤ M], NearMisses.Seq.obj M = (ℕ → M)) ∧
    (∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
      (f : M →ₗ[ℤ] N) (x : ℕ → M), NearMisses.Seq.map f x = fun k => f (x k)) ∧
    Laws NearMisses.Seq ∧ NearMisses.Seq.KeepsCokernels ∧
    (∀ (x : ℕ → ℤ) (q : ℚ), comparison (x ⊗ₜ[ℤ] q) = fun k => (x k : ℚ) * q) ∧
    (∀ t, ∃ d : ℕ, 0 < d ∧ ∀ k, ∃ z : ℤ, (d : ℚ) * comparison t k = z) ∧
    (∀ t, comparison t ≠ fun k : ℕ => 1 / ((k : ℚ) + 1)) ∧
    ¬ Function.Surjective comparison ∧
    (∀ s : Finset ℕ, basis ∉ ⨆ k ∈ s, (NearMisses.Seq.map (DirectSum.lof ℤ ℕ (fun _ => ℤ) k)).range) ∧
    ¬ Function.Surjective (NearMisses.Seq.sumMap fun _ : ℕ => ℤ) ∧ ¬ NearMisses.Seq.KeepsSums := by
  obtain ⟨obj,act,_,cok,cmp,den,miss,ns,_,fail,_⟩ := near_misses.2
  exact ⟨obj,act,laws _,cok,fun x q => (cmp x q).2,den,miss,ns,basis_notMem,seq_sums_fail,fail⟩

end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Misses

