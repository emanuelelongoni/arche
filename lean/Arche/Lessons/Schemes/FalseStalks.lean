import Arche.Lessons.Schemes.Reduced
import Mathlib.Algebra.Field.ULift

/-!
The spectrum of `K × K`, for the atom `geo.schemes.false-stalks.witness`.
-/

namespace Arche.Lessons.Schemes.FalseStalks

open AlgebraicGeometry CategoryTheory TopologicalSpace SharedB

universe u

/-- The claim `geo.schemes.false-stalks`. -/
def Claim : Prop := ∀ X : Scheme.{u}, Nonempty X → (∀ x : X, IsDomain (X.presheaf.stalk x)) →
  Integral X

variable (K : Type u) [Field K]

/-- The scheme `Spec (K × K)`. -/
noncomputable abbrev X : Scheme.{u} := Spec (.of (K × K))

/-- The maximal ideal `0 × K`. -/
def left : PrimeSpectrum (K × K) := ⟨RingHom.ker (RingHom.fst K K), RingHom.ker_isPrime _⟩

/-- The maximal ideal `K × 0`. -/
def right : PrimeSpectrum (K × K) := ⟨RingHom.ker (RingHom.snd K K), RingHom.ker_isPrime _⟩

theorem left_maximal : (left K).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (RingHom.fst K K) fun a => ⟨(a, 0), rfl⟩

theorem right_maximal : (right K).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (RingHom.snd K K) fun a => ⟨(0, a), rfl⟩

/-- A prime ideal contains `(1,0)` or `(0,1)`, so it is one of the two maximal ideals. -/
theorem two_points (p : PrimeSpectrum (K × K)) : p = left K ∨ p = right K := by
  have mem : ((1, 0) : K × K) * (0, 1) ∈ p.asIdeal := by
    have : ((1, 0) : K × K) * (0, 1) = 0 := by simp
    rw [this]; exact zero_mem _
  rcases p.isPrime.mem_or_mem mem with h | h
  · right
    apply PrimeSpectrum.ext
    refine ((right_maximal K).eq_of_le p.isPrime.ne_top fun z hz => ?_).symm
    have : z = z * (1, 0) := Prod.ext (by simp) (by simpa using (show z.2 = 0 from hz))
    rw [this]; exact Ideal.mul_mem_left _ _ h
  · left
    apply PrimeSpectrum.ext
    refine ((left_maximal K).eq_of_le p.isPrime.ne_top fun z hz => ?_).symm
    have : z = z * (0, 1) := Prod.ext (by simpa using (show z.1 = 0 from hz)) (by simp)
    rw [this]; exact Ideal.mul_mem_left _ _ h

theorem left_ne_right : left K ≠ right K := by
  intro h
  have : ((0, 1) : K × K) ∈ (right K).asIdeal := h ▸ (show (0, 1) ∈ (left K).asIdeal from rfl)
  exact one_ne_zero (show (1 : K) = 0 from this)

/-- If `(1,0)` is made invertible, the second factor becomes `0`. -/
theorem stalk_left : Nonempty ((X K).presheaf.stalk (left K) ≃+* K) := by
  let _ : Algebra (K × K) K := (RingHom.fst K K).toAlgebra
  have : IsLocalization.AtPrime K (left K).asIdeal :=
    { map_units := fun s => IsUnit.mk0 _ s.2
      surj := fun z => ⟨((z, 0), 1), by
        change z * (1 : K) = z; exact mul_one z⟩
      exists_of_eq := fun {a b} h => ⟨⟨(1, 0), fun e => one_ne_zero (show (1 : K) = 0 from e)⟩,
        Prod.ext (by simpa using (show a.1 = b.1 from h)) (by simp)⟩ }
  exact ⟨(Spec.stalkIso (.of (K × K)) (left K)).commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (left K).asIdeal.primeCompl
      (Localization.AtPrime (left K).asIdeal) K).toRingEquiv⟩

/-- If `(0,1)` is made invertible, the first factor becomes `0`. -/
theorem stalk_right : Nonempty ((X K).presheaf.stalk (right K) ≃+* K) := by
  let _ : Algebra (K × K) K := (RingHom.snd K K).toAlgebra
  have : IsLocalization.AtPrime K (right K).asIdeal :=
    { map_units := fun s => IsUnit.mk0 _ s.2
      surj := fun z => ⟨((0, z), 1), by
        change z * (1 : K) = z; exact mul_one z⟩
      exists_of_eq := fun {a b} h => ⟨⟨(0, 1), fun e => one_ne_zero (show (1 : K) = 0 from e)⟩,
        Prod.ext (by simp) (by simpa using (show a.2 = b.2 from h))⟩ }
  exact ⟨(Spec.stalkIso (.of (K × K)) (right K)).commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (right K).asIdeal.primeCompl
      (Localization.AtPrime (right K).asIdeal) K).toRingEquiv⟩

theorem stalk_field (x : X K) : Nonempty ((X K).presheaf.stalk x ≃+* K) := by
  rcases two_points K x with h | h
  · subst h; exact stalk_left K
  · subst h; exact stalk_right K

/-- `Γ(X) = K × K` has the zero divisor `(1,0)`. -/
theorem not_integral : ¬ Integral (X K) := by
  rintro ⟨-, dom⟩
  have := dom ⊤ ⟨left K, trivial⟩
  let e := globalSections (.of (K × K))
  have zero : e.symm ((1, 0) : K × K) * e.symm ((0, 1) : K × K) = 0 := by
    rw [← map_mul, ← map_zero e.symm]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rcases mul_eq_zero.mp zero with z | z
  · exact one_ne_zero (congrArg Prod.fst ((map_eq_zero_iff e.symm e.symm.injective).mp z) :
      (1 : K) = 0)
  · exact one_ne_zero (congrArg Prod.snd ((map_eq_zero_iff e.symm e.symm.injective).mp z) :
      (1 : K) = 0)

/-- What is true. -/
theorem what_is_true (X : Scheme.{u}) (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    Reduced X ∧ (Irreducible X → Integral X) := by
  have red : Reduced X := (Reduced.partA X).1.mpr fun x g ⟨_, e⟩ => by
    have := h x
    exact eq_zero_of_pow_eq_zero e
  exact ⟨red, fun irr => (Reduced.partB X).mpr ⟨red, irr⟩⟩

/-- geo.schemes.false-stalks.witness. For every field `K` the scheme `Spec (K × K)` has exactly
two points, its stalks are `K`, and it is not integral. So the claim is false. -/
theorem witness :
    (∀ (K : Type u) [Field K],
      (left K ≠ right K ∧ ∀ x : X K, x = left K ∨ x = right K) ∧
      (∀ x : X K, Nonempty ((X K).presheaf.stalk x ≃+* K) ∧ IsDomain ((X K).presheaf.stalk x)) ∧
      ¬ Integral (X K)) ∧
    ¬ Claim.{u} ∧
    ∀ X : Scheme.{u}, (∀ x : X, IsDomain (X.presheaf.stalk x)) →
      Reduced X ∧ (Irreducible X → Integral X) := by
  have dom (K : Type u) [Field K] (x : X K) : IsDomain ((X K).presheaf.stalk x) :=
    (stalk_field K x).some.toMulEquiv.isDomain K
  refine ⟨fun K _ => ⟨⟨left_ne_right K, two_points K⟩, fun x => ⟨stalk_field K x, dom K x⟩,
    not_integral K⟩, fun claim => ?_, what_is_true⟩
  exact not_integral (ULift.{u} ℚ) (claim (X _) ⟨left _⟩ (dom _))

end Arche.Lessons.Schemes.FalseStalks
