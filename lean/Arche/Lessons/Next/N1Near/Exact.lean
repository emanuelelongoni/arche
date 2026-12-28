import Arche.Lessons.CommutativeRings.FractionsExact
import Arche.Lessons.CommutativeRings.LocalZero

/-!
# Exactness can be checked near each point

`A_P` is `LocalizedModule P.primeCompl A`, and `f_P` is `LocalizedModule.map P.primeCompl f`.
Mathlib's `exact_of_localized_maximal` is not used.
-/

namespace Arche.Lessons.Next.N1Near.Exact

open LocalizedModule Arche.Lessons.CommutativeRings

variable {R : Type*} [CommRing R] {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- The cited theorem on fractions: `im f = ker g` gives `im S⁻¹f = ker S⁻¹g`. -/
theorem fractions (S : Submonoid R) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (map S f) = LinearMap.ker (map S g) :=
  (FractionsExact.fractions S f g (LinearMap.exact_iff.mpr h.symm)).1.linearMap_ker_eq.symm

/-- Step 3, first part: `S⁻¹(im f) = im S⁻¹f` inside `S⁻¹B`. Both are the kernel of
`S⁻¹B → S⁻¹(B / im f)`. -/
theorem range_near (S : Submonoid R) (f : A →ₗ[R] B) :
    LinearMap.range (map S (LinearMap.range f).subtype) = LinearMap.range (map S f) :=
  (fractions S _ (LinearMap.range f).mkQ (by simp)).trans (fractions S f _ (by simp)).symm

/-- Step 3, first part: `S⁻¹(ker g) = ker S⁻¹g` inside `S⁻¹B`. -/
theorem ker_near (S : Submonoid R) (g : B →ₗ[R] C) :
    LinearMap.range (map S (LinearMap.ker g).subtype) = LinearMap.ker (map S g) :=
  fractions S _ g (by simp)

/-- Step 2: if the composite is `0` near every maximal ideal, it is `0`. -/
theorem composite (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      LinearMap.range (map P.primeCompl f) = LinearMap.ker (map P.primeCompl g)) :
    LinearMap.range f ≤ LinearMap.ker g := by
  rintro _ ⟨a, rfl⟩
  refine LinearMap.mem_ker.mpr ((LocalZero.element R (g (f a))).mpr fun P _ => ?_)
  have e : map P.primeCompl g (map P.primeCompl f (mk a 1)) = mk (g (f a)) 1 := by
    rw [map_mk, map_mk]
  rw [← e, ← LinearMap.mem_ker, ← h P]
  exact ⟨_, rfl⟩

/-- Certifies `ring.near.exact.proof`. The sequence `A → B → C` is exact at `B` if and only if it
is so near every maximal ideal; and then it is so near every prime ideal. -/
theorem exact_iff_near (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    (LinearMap.range f = LinearMap.ker g ↔ ∀ (P : Ideal R) [P.IsMaximal],
      LinearMap.range (map P.primeCompl f) = LinearMap.ker (map P.primeCompl g)) ∧
    (LinearMap.range f = LinearMap.ker g → ∀ (P : Ideal R) [P.IsPrime],
      LinearMap.range (map P.primeCompl f) = LinearMap.ker (map P.primeCompl g)) := by
  -- Step 1
  have one (h : LinearMap.range f = LinearMap.ker g) (P : Ideal R) [P.IsPrime] :
      LinearMap.range (map P.primeCompl f) = LinearMap.ker (map P.primeCompl g) :=
    fractions _ f g h
  refine ⟨⟨fun h P _ => one h P, fun h => ?_⟩, fun h P _ => one h P⟩
  -- Step 2
  have inside := composite f g h
  -- Step 3
  refine inside.antisymm (ge_of_eq ((LocalZero.equal _ _).mpr fun P _ => ?_))
  rw [range_near, ker_near, h P]

end Arche.Lessons.Next.N1Near.Exact
