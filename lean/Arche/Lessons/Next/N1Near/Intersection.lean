import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic

/-!
# A domain is the intersection of its local rings

`R_P` is the subring of the fractions `a / s` with `s ∉ P` of the field of fractions `K`.
-/

namespace Arche.Lessons.Next.N1Near.Intersection

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

omit [IsDomain R] in
/-- An element outside a prime ideal is not `0` in `K`. -/
theorem den_ne {P : Ideal R} {s : R} (hs : s ∉ P) : algebraMap R K s ≠ 0 := fun h =>
  hs ((IsFractionRing.injective R K (h.trans (map_zero _).symm)) ▸ P.zero_mem)

/-- `R_P = {a / s : s ∉ P}` as a subring of `K` that contains `R`. -/
def near (P : Ideal R) [P.IsPrime] : Subalgebra R K where
  carrier := {x | ∃ a s : R, s ∉ P ∧ x = algebraMap R K a / algebraMap R K s}
  mul_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨b, t, ht, rfl⟩
    exact ⟨a * b, s * t, P.primeCompl.mul_mem hs ht, by simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨b, t, ht, rfl⟩
    refine ⟨a * t + s * b, s * t, P.primeCompl.mul_mem hs ht, ?_⟩
    rw [div_add_div _ _ (den_ne K hs) (den_ne K ht)]
    simp
  algebraMap_mem' r := ⟨r, 1, P.primeCompl.one_mem, by simp⟩

variable {K}

omit [IsDomain R] in
theorem mem_near {P : Ideal R} [P.IsPrime] {x : K} :
    x ∈ near K P ↔ ∃ a s : R, s ∉ P ∧ x = algebraMap R K a / algebraMap R K s := Iff.rfl

variable (K) in
/-- This subring is the ring of fractions of `R` with denominators outside `P`. -/
instance isLocalization (P : Ideal R) [P.IsPrime] : IsLocalization.AtPrime (near K P) P where
  map_units s := by
    refine IsUnit.of_mul_eq_one ⟨1 / algebraMap R K s, 1, s, s.2, by simp⟩ (Subtype.ext ?_)
    exact mul_one_div_cancel (den_ne K s.2)
  surj := by
    rintro ⟨_, a, s, hs, rfl⟩
    exact ⟨(a, ⟨s, hs⟩), Subtype.ext (div_mul_cancel₀ _ (den_ne K hs))⟩
  exists_of_eq {a b} h := by
    have : algebraMap R K a = algebraMap R K b := congrArg Subtype.val h
    exact ⟨1, by rw [IsFractionRing.injective R K this]⟩

variable (K) in
/-- `K` is the field of fractions of `R_P` too. -/
instance isFractionRing (P : Ideal R) [P.IsPrime] : IsFractionRing (near K P) K :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ _

/-- The ideal `I = {r : r x ∈ R}` of the possible denominators of `x`. -/
def denominators (x : K) : Ideal R where
  carrier := {r | algebraMap R K r * x ∈ Set.range (algebraMap R K)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro r t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, add_mul]⟩
  smul_mem' := by
    rintro c r ⟨a, ha⟩
    exact ⟨c * a, by rw [map_mul, ha, smul_eq_mul, map_mul, mul_assoc]⟩

omit [IsDomain R] in
/-- Step 1, part (a). -/
theorem intersection (x : K) : x ∈ Set.range (algebraMap R K) ↔
    ∀ (P : Ideal R) [P.IsMaximal], x ∈ near K P := by
  refine ⟨by rintro ⟨r, rfl⟩ P _; exact (near K P).algebraMap_mem r, fun h => ?_⟩
  have full : denominators (R := R) x = ⊤ := by
    by_contra hn
    obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨a, s, hs, e⟩ := h P
    exact hs (le ⟨a, by rw [e, mul_div_cancel₀ _ (den_ne K hs)]⟩)
  have one : (1 : R) ∈ denominators x := full ▸ Submodule.mem_top
  change algebraMap R K 1 * x ∈ Set.range (algebraMap R K) at one
  rwa [map_one, one_mul] at one

/-- Step 2: if all `R_P` are integrally closed, so is `R`. -/
theorem closed_of_near (h : ∀ (P : Ideal R) [P.IsMaximal], IsIntegrallyClosed (near K P)) :
    IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => (intersection x).mpr fun P _ => ?_
  -- the same equation, over `R_P`
  have hx' : IsIntegral (near K P) x := by
    obtain ⟨p, hp, e⟩ := hx
    refine ⟨p.map (algebraMap R (near K P)), hp.map _, ?_⟩
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
    exact e
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp (h P) hx'
  exact hy ▸ y.2

omit [IsDomain R] [IsFractionRing R K] in
/-- Step 3, the calculation: from `xⁿ + ∑ (aᵢ/s) xⁱ = 0` one gets a monic equation for `s x` with
the coefficients `aᵢ s^(n-1-i)` in `R`. -/
theorem scaled {x : K} {n : ℕ} {s : R} (hs : algebraMap R K s ≠ 0) (a : ℕ → R)
    (e : x ^ n + ∑ i ∈ Finset.range n, algebraMap R K (a i) / algebraMap R K s * x ^ i = 0) :
    (algebraMap R K s * x) ^ n + ∑ i ∈ Finset.range n,
      algebraMap R K (a i * s ^ (n - 1 - i)) * (algebraMap R K s * x) ^ i = 0 := by
  have : (algebraMap R K s) ^ n * (x ^ n +
      ∑ i ∈ Finset.range n, algebraMap R K (a i) / algebraMap R K s * x ^ i) = 0 := by
    rw [e, mul_zero]
  rw [← this, mul_add, mul_pow, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : n = (n - 1 - i) + i + 1 := by have := Finset.mem_range.mp hi; omega
  have hp : algebraMap R K s ^ n =
      algebraMap R K s ^ (n - 1 - i) * algebraMap R K s ^ i * algebraMap R K s := by
    rw [← pow_add, ← pow_succ, ← hn]
  rw [hp, map_mul, map_pow, mul_pow]
  field_simp

/-- Step 3: if `R` is integrally closed, so is each `R_P`. -/
theorem near_of_closed [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime] :
    IsIntegrallyClosed (near K P) := by
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  obtain ⟨p, hp, e⟩ := hx
  classical
  -- one denominator `s` for all coefficients
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset P.primeCompl
    ((Finset.range p.natDegree).image p.coeff)
  have coeffs : ∀ i, ∃ a : R, i ∈ Finset.range p.natDegree →
      (algebraMap (near K P) K (p.coeff i)) = algebraMap R K a / algebraMap R K s := by
    intro i
    by_cases hi : i ∈ Finset.range p.natDegree
    · obtain ⟨a, ha⟩ := hs _ (Finset.mem_image_of_mem _ hi)
      refine ⟨a, fun _ => ?_⟩
      have := congrArg (algebraMap (near K P) K) ha
      rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply] at this
      rw [this, mul_div_cancel_left₀ _ (den_ne K s.2)]
    · exact ⟨0, fun h => absurd h hi⟩
  choose a ha using coeffs
  have eq : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      algebraMap R K (a i) / algebraMap R K s * x ^ i = 0 := by
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
      add_comm] at e
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [ha i hi]
  -- so `s x` is integral over `R`
  have int : IsIntegral R (algebraMap R K s * x) := by
    refine ⟨X ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      C (a i * (s : R) ^ (p.natDegree - 1 - i)) * X ^ i, monic_X_pow_add ?_, ?_⟩
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
      exact fun i hi => (degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    · have := scaled (den_ne K s.2) a eq
      change aeval (algebraMap R K s * x) _ = 0
      simpa [map_sum] using this
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp ‹_› int
  exact ⟨⟨x, r, s, s.2, by rw [hr, mul_div_cancel_left₀ _ (den_ne K s.2)]⟩, rfl⟩

variable (R K) in
/-- Certifies `ring.near.intersection.proof`. (a) `R` is the intersection of the subrings `R_P` of
`K`, for the maximal ideals `P`. (b) `R` is integrally closed if and only if all these `R_P` are.
The last two parts say that `IsIntegrallyClosed` is the definition in the statement, for `R` and
for `R_P`. -/
theorem domain_near :
    Set.range (algebraMap R K) = ⋂ (P : Ideal R) (_ : P.IsMaximal),
      {x | ∃ a s : R, s ∉ P ∧ x = algebraMap R K a / algebraMap R K s} ∧
    (IsIntegrallyClosed R ↔ ∀ (P : Ideal R) [P.IsMaximal], IsIntegrallyClosed (near K P)) ∧
    (IsIntegrallyClosed R ↔ ∀ x : K, IsIntegral R x → x ∈ Set.range (algebraMap R K)) ∧
    ∀ (P : Ideal R) [P.IsMaximal], IsFractionRing (near K P) K ∧
      (IsIntegrallyClosed (near K P) ↔ ∀ x : K, IsIntegral (near K P) x → x ∈ near K P) := by
  refine ⟨?_, ⟨fun _ P _ => near_of_closed P, closed_of_near⟩, ?_, fun P _ => ⟨inferInstance, ?_⟩⟩
  · ext x
    rw [intersection x]
    simp only [Set.mem_iInter]
    exact Iff.rfl
  · rw [isIntegrallyClosed_iff K]; rfl
  · rw [isIntegrallyClosed_iff K]
    exact forall_congr' fun x => imp_congr_right fun _ =>
      ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

end Arche.Lessons.Next.N1Near.Intersection
