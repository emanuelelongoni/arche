import Arche.Lessons.First.W7Embeddings.Perfect
import Arche.Lessons.First.W7Embeddings.SeparableTower

/-!
# Perfect fields and their algebraic extensions and subfields

Certifies `x.fld.embeddings.perfect-up.solution`.
-/

namespace Arche.Lessons.First.W7Embeddings.PerfectUp

open Polynomial SharedCount

universe u

/-- Step 1. An algebraic extension `E` of `L` is one of `K`, so `E/K` is separable, and `E/L` is the
upper step of a separable tower. -/
theorem step1 {K L : Type u} [Field K] [Field L] [Algebra K L] (hK : SharedCount.Perfect K)
    (hL : ∀ x : L, IsAlgebraic K x) : SharedCount.Perfect L := by
  intro E _ _ hE
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic K L := ⟨hL⟩
  have : Algebra.IsAlgebraic L E := ⟨hE⟩
  have hKE : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.trans K L E
  exact (SeparableTower.step2 (K := K) (M := L) (hK E hKE.isAlgebraic)).2

section
variable (p : ℕ) [hp : Fact p.Prime]

/-- Step 2. The field `𝔽_p(t)`. -/
abbrev Base : Type := RatFunc (ZMod p)

/-- Step 2. An algebraic closure of `𝔽_p(t)`. -/
abbrev Big : Type := AlgebraicClosure (Base p)

instance : CharP (Big p) p := charP_of_injective_algebraMap (algebraMap (Base p) (Big p)).injective p

/-- Step 2. `X^p - c` has a root in `Ω`, so `Ω` is perfect. -/
theorem big_perfect : SharedCount.Perfect (Big p) := by
  refine (Perfect.perfect.2.1 (Big p) p).mpr fun c => ?_
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root (X ^ p - C c : (Big p)[X]) (by
    rw [degree_X_pow_sub_C hp.out.pos]
    exact_mod_cast hp.out.ne_zero)
  exact ⟨d, by simpa [IsRoot, sub_eq_zero] using hd⟩

/-- Step 2. The copy of `𝔽_p(t)` in `Ω`, as a subfield. -/
noncomputable abbrev copy : Subfield (Big p) := (algebraMap (Base p) (Big p)).fieldRange

/-- Step 2. The copy is not perfect, because `t` is not a `p`th power in it. -/
theorem copy_not_perfect : ¬ SharedCount.Perfect (copy p) := by
  have : CharP (copy p) p := ((copy p).subtype.charP_iff (copy p).subtype.injective p).mpr inferInstance
  intro h
  obtain ⟨⟨_, y, rfl⟩, hd⟩ := (Perfect.perfect.2.1 (copy p) p).mp h
    ⟨algebraMap (Base p) (Big p) RatFunc.X, RatFunc.X, rfl⟩
  refine no_root p y ((algebraMap (Base p) (Big p)).injective ?_)
  rw [map_pow]
  exact congrArg Subtype.val hd

end

/-- `x.fld.embeddings.perfect-up.solution`. (a) An algebraic extension of a perfect field is
perfect. (b) For every prime `p` the field `𝔽_p(t)` is not perfect, but its algebraic closure is, and
so not every subfield of a perfect field is perfect. -/
theorem perfect_up :
    (∀ (K L : Type u) [Field K] [Field L] [Algebra K L], SharedCount.Perfect K →
      (∀ x : L, IsAlgebraic K x) → SharedCount.Perfect L) ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ SharedCount.Perfect (Base p) ∧ SharedCount.Perfect (Big p) ∧
      ¬ SharedCount.Perfect (copy p)) ∧
    ¬ ∀ (Ω : Type) [Field Ω], SharedCount.Perfect Ω → ∀ S : Subfield Ω, SharedCount.Perfect S := by
  refine ⟨fun K L _ _ _ => step1, fun p _ => ⟨(Perfect.perfect.{0}.2.2.2 p).2, big_perfect p,
    copy_not_perfect p⟩, fun h => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact copy_not_perfect 2 (h (Big 2) (big_perfect 2) (copy 2))

end Arche.Lessons.First.W7Embeddings.PerfectUp
