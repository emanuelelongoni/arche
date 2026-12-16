import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Ring

/-! Recover equations from the dots, keeping the coefficient and point fields visible. -/
namespace Arche.Vanishing

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- On the affine line use ordinary polynomial evaluation throughout. -/
def vanish (S : Set K) : Ideal K[X] where
  carrier := {f | ∀ z ∈ S, f.eval z = 0}
  zero_mem' := by intro z _; exact eval_zero
  add_mem' := by
    intro f g hf hg z hz
    rw [eval_add, hf z hz, hg z hz, add_zero]
  smul_mem' := by
    intro h f hf z hz
    rw [smul_eq_mul, eval_mul, hf z hz, mul_zero]

def points (J : Ideal K[X]) : Set K := {z | ∀ f ∈ J, eval z f = 0}

theorem generator (g : K[X]) (z : K) :
    z ∈ points (Ideal.span {g}) ↔ g.eval z = 0 := by
  refine ⟨fun hz => hz g (Ideal.subset_span rfl), ?_⟩
  intro h f hf
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [eval_mul, h, zero_mul]

def ink (K : Type*) [Field K] : K[X] := X ^ 2 + 1
def dots : Set ℂ := {Complex.I, -Complex.I}
def thick := Ideal.span {(ink ℂ)^2}

theorem splitInk : ink ℂ = (X - C Complex.I) * (X - C (-Complex.I)) := by
  rw [ink, map_neg, sub_neg_eq_add, mul_comm, ← sq_sub_sq, ← map_pow, Complex.I_sq]
  simp

theorem roots (z : ℂ) : (ink ℂ).eval z = 0 ↔ z ∈ dots := by
  rw [splitInk, eval_mul, mul_eq_zero]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, dots, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem removeFirst {f : ℂ[X]} (hi : f.eval Complex.I = 0) (hn : f.eval (-Complex.I) = 0) :
    ∃ h : ℂ[X], f = (X - C Complex.I) * h ∧
      -2 * Complex.I * h.eval (-Complex.I) = 0 ∧ h.eval (-Complex.I) = 0 := by
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr (show f.IsRoot Complex.I from hi)
  rw [eval_mul, eval_sub, eval_X, eval_C,
    show -Complex.I - Complex.I = -2 * Complex.I by ring] at hn
  exact ⟨h, rfl, hn, (mul_eq_zero.mp hn).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)⟩

theorem twoDots : vanish dots = Ideal.span {ink ℂ} := by
  have multiples : Ideal.span {ink ℂ} ≤ vanish dots := by
    intro f hf z hz
    exact (generator _ z).mpr ((roots z).mpr hz) f hf
  refine le_antisymm ?_ multiples
  intro f hf
  obtain ⟨h, eq, _, hh⟩ := removeFirst (f := f) (hf _ (by simp [dots])) (hf _ (by simp [dots]))
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show h.IsRoot (-Complex.I) from hh)
  exact Ideal.mem_span_singleton.mpr ⟨q, by rw [eq, hq, splitInk, mul_assoc]⟩

theorem draw : points (Ideal.span {ink ℂ}) = dots ∧ points thick = dots := by
  constructor
  · ext z
    exact (generator _ z).trans (roots z)
  · ext z
    rw [thick, generator, eval_pow, sq_eq_zero_iff, roots]

theorem easy (J : Ideal K[X]) : J.radical ≤ vanish (points J) := by
  intro f hf z hz
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
  by_contra h
  have he := hz _ hn
  rw [eval_pow] at he
  exact pow_ne_zero n h he

theorem powerTest : thick.radical = Ideal.span {ink ℂ} := by
  apply le_antisymm
  · exact (easy thick).trans (by rw [draw.2, twoDots])
  intro f hf
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hf
  exact Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨h ^ 2, mul_pow _ _ _⟩⟩

theorem missing : ink ℂ ∉ thick := by
  intro h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h
  have ne : ink ℂ ≠ 0 := by
    intro eq
    have test : (ink ℂ).eval 0 = 1 := by simp [ink]
    rw [eq, eval_zero] at test
    exact zero_ne_one test
  have cancel : 1 = ink ℂ * g := mul_left_cancel₀ ne (by rw [mul_one, ← mul_assoc, ← sq]; exact hg)
  have impossible := congrArg (eval Complex.I) cancel
  rw [eval_one, eval_mul, (roots _).mpr (by simp [dots]), zero_mul] at impossible
  exact one_ne_zero impossible

theorem comparison : vanish (points thick) = Ideal.span {ink ℂ} ∧
    thick.radical = Ideal.span {ink ℂ} ∧ ink ℂ ∈ thick.radical ∧ ink ℂ ∉ thick ∧
    thick < thick.radical := by
  have inside : ink ℂ ∈ thick.radical := by rw [powerTest]; exact Ideal.subset_span rfl
  exact ⟨by rw [draw.2, twoDots], powerTest, inside, missing,
    lt_of_le_not_ge Ideal.le_radical (fun h => missing (h inside))⟩

def realIdeal := Ideal.span {ink ℝ}

theorem lower (x : ℝ) : 1 ≤ (ink ℝ).eval x := by
  rw [ink, eval_add, eval_pow, eval_X, eval_one]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem noRoot (x : ℝ) : 0 < (ink ℝ).eval x := one_pos.trans_le (lower x)

theorem irreducibleInk : (ink ℝ).natDegree = 2 ∧ Irreducible (ink ℝ) := by
  have degree : (ink ℝ).natDegree = 2 := by
    simp [ink]
  exact ⟨degree, irreducible_of_degree_le_three_of_not_isRoot (by simp [degree])
    (fun x => (noRoot x).ne')⟩

theorem realFailure : (∀ x : ℝ, 0 < (ink ℝ).eval x) ∧ (ink ℝ).natDegree = 2 ∧
    Irreducible (ink ℝ) ∧ realIdeal.IsPrime ∧ realIdeal.radical = realIdeal ∧
    points realIdeal = ∅ ∧ vanish (points realIdeal) = ⊤ ∧
    realIdeal.radical < vanish (points realIdeal) := by
  have empty : points realIdeal = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun x h => (noRoot x).ne' ((generator _ x).mp h)
  have vacuous : vanish (points realIdeal) = ⊤ := by
    rw [empty]
    exact top_unique fun _ _ _ h => False.elim h
  obtain ⟨deg, irr⟩ := irreducibleInk
  have prime : realIdeal.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  refine ⟨noRoot, deg, irr, prime, prime.radical, empty, vacuous, ?_⟩
  rw [prime.radical, vacuous]
  exact lt_top_iff_ne_top.mpr prime.ne_top

theorem changeInk : (ink ℝ).map (algebraMap ℝ ℂ) = ink ℂ := by simp [ink]

theorem sameTests (f : ℝ[X]) : aeval Complex.I f = 0 ↔ aeval (-Complex.I) f = 0 := by
  have commute : aeval (-Complex.I) f = Complex.conjAe (aeval Complex.I f) := by
    simpa only [Complex.conjAe_coe, Complex.conj_I] using
      aeval_algHom_apply Complex.conjAe Complex.I f
  rw [commute, map_eq_zero_iff _ Complex.conjAe.injective]

theorem orbit : (ink ℝ).map (algebraMap ℝ ℂ) = ink ℂ ∧
    (∀ z : ℂ, (ink ℂ).eval z = 0 ↔ z ∈ dots) ∧
    Complex.conjAe Complex.I = -Complex.I ∧ Complex.conjAe (-Complex.I) = Complex.I ∧
    minpoly ℝ Complex.I = ink ℝ ∧ minpoly ℝ (-Complex.I) = ink ℝ ∧
    (∀ f : ℝ[X], aeval Complex.I f = 0 ↔ aeval (-Complex.I) f = 0) ∧
    eval Complex.I (X - C Complex.I) = 0 ∧ eval (-Complex.I) (X - C Complex.I) =
      -2 * Complex.I ∧ -2 * Complex.I ≠ 0 := by
  have monic : (ink ℝ).Monic := by
    simpa [ink] using monic_X_pow_add_C (1:ℝ) (n:=2) (by decide)
  have hi : aeval Complex.I (ink ℝ) = 0 := by
    rw [← eval_map_algebraMap, changeInk, roots]
    simp [dots]
  have hn : aeval (-Complex.I) (ink ℝ) = 0 := by
    rw [← eval_map_algebraMap, changeInk, roots]
    simp [dots]
  refine ⟨changeInk, roots, Complex.conj_I, ?_,
    (minpoly.eq_of_irreducible_of_monic irreducibleInk.2 hi monic).symm,
    (minpoly.eq_of_irreducible_of_monic irreducibleInk.2 hn monic).symm,
    sameTests, by simp, ?_, mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero⟩
  · rw [map_neg, Complex.conjAe_coe, Complex.conj_I, neg_neg]
  · rw [eval_sub, eval_X, eval_C]
    ring

/-- All three parts of the change of field, with the separating polynomial exhibited. -/
theorem fieldAnswer :
    (∀ x : ℝ, 1 ≤ (ink ℝ).eval x) ∧
    points realIdeal = ∅ ∧ vanish (points realIdeal) = ⊤ ∧
    realIdeal.radical = realIdeal ∧ realIdeal.radical < vanish (points realIdeal) ∧
    (ink ℝ).map (algebraMap ℝ ℂ) = ink ℂ ∧
    (∀ z : ℂ, (ink ℂ).eval z = 0 ↔ z ∈ dots) ∧
    minpoly ℝ Complex.I = ink ℝ ∧ minpoly ℝ (-Complex.I) = ink ℝ ∧
    (∀ f : ℝ[X], aeval Complex.I f = 0 ↔ aeval (-Complex.I) f = 0) ∧
    Complex.conjAe Complex.I = -Complex.I ∧ Complex.conjAe (-Complex.I) = Complex.I ∧
    (∃ f : ℂ[X], eval Complex.I f = 0 ∧ eval (-Complex.I) f ≠ 0) := by
  obtain ⟨_, _, _, _, rad, empty, all, strict⟩ := realFailure
  obtain ⟨change, both, ci, cn, mi, mn, tests, atI, atNeg, nz⟩ := orbit
  exact ⟨lower, empty, all, rad, strict, change, both, mi, mn, tests, ci, cn,
    X - C Complex.I, atI, atNeg.symm ▸ nz⟩

section
open MvPolynomial
variable {σ : Type*}

/-- Perform all three checks pointwise, just as on the line. -/
theorem idealLaws (S : Set (σ → K)) (f g : MvPolynomial σ K) (hf : f ∈ vanishingIdeal K S)
    (hg : g ∈ vanishingIdeal K S) :
    0 ∈ vanishingIdeal K S ∧ f + g ∈ vanishingIdeal K S ∧
      ∀ p : MvPolynomial σ K, p * f ∈ vanishingIdeal K S := by
  refine ⟨fun _ _ => map_zero _, ?_, ?_⟩
  · intro x hx
    rw [map_add, hf x hx, hg x hx, add_zero]
  · intro p x hx
    rw [map_mul, hf x hx, mul_zero]

theorem pointTest (S : Set (σ → K)) :
    (vanishingIdeal K S).radical = vanishingIdeal K S := by
  refine le_antisymm ?_ Ideal.le_radical
  intro f hf x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
  have he := hn x hx
  rw [map_pow] at he
  exact by_contra fun h => pow_ne_zero n h he

theorem forward (J : Ideal (MvPolynomial σ K)) :
    J.radical ≤ vanishingIdeal K (zeroLocus K J) := by
  have start : J ≤ vanishingIdeal K (zeroLocus K J) := fun p hp _ hx => hx p hp
  exact (Ideal.radical_mono start).trans (pointTest _).le

/-- Quote the strong theorem for the reverse inclusion only. -/
theorem strong [Finite σ] [IsAlgClosed K] (J : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K J) = J.radical :=
  le_antisymm (vanishingIdeal_zeroLocus_eq_radical J).le (forward J)

theorem separator {S : Set (σ → K)} (h : S.Finite) (x : σ → K) (hx : x ∉ S) :
    ∃ f ∈ vanishingIdeal K S, MvPolynomial.aeval x f ≠ 0 := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨1, fun _ ha => False.elim ha, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨hne, hout⟩ := not_or.mp (mt Set.mem_insert_iff.mpr hx)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    obtain ⟨g, hg, live⟩ := ih hout
    refine ⟨g * (MvPolynomial.X j - MvPolynomial.C (a j)), ?_, ?_⟩
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · simp
      · rw [map_mul, hg z hz, zero_mul]
    · rw [map_mul]
      exact mul_ne_zero live (by simpa using sub_ne_zero.mpr hj)

theorem finiteReturn {S : Set (σ → K)} (h : S.Finite) :
    zeroLocus K (vanishingIdeal K S) = S := by
  have includeAll : S ⊆ zeroLocus K (vanishingIdeal K S) := fun _ hx _ hf => hf _ hx
  refine Set.Subset.antisymm ?_ includeAll
  intro x hx
  by_contra hout
  obtain ⟨f, hf, live⟩ := separator h x hout
  exact live (hx f hf)

end
end
end Arche.Vanishing
