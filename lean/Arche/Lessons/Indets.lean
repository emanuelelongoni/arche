import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Roman IV 9–10. Two variables, their sum and a change of coefficients. -/

noncomputable section
namespace Arche.Indets
open MvPolynomial IntermediateField

variable (k : Type*) [Field k]

abbrev Plane := MvPolynomial (Fin 2) k
abbrev E := FractionRing (Plane k)
def x : E k := algebraMap (Plane k) (E k) (X 0)
def y : E k := algebraMap (Plane k) (E k) (X 1)
def s := x k + y k

theorem readBack :
    aeval ![x k, y k] = IsScalarTower.toAlgHom k (Plane k) (E k) := by
  ext i
  fin_cases i <;> simp [x, y]

theorem original : AlgebraicIndependent k ![x k, y k] := by
  rw [AlgebraicIndependent, readBack]
  exact IsFractionRing.injective (Plane k) (E k)

/-- Read the zero polynomial back and undo the change in its two slots. -/
theorem undo (f g : Fin 2 → Plane k) (z : Fin 2 → E k)
    (sub : (aeval ![x k, y k]).comp (aeval f) = aeval z)
    (back : (aeval g).comp (aeval f) = AlgHom.id k (Plane k)) :
    AlgebraicIndependent k z := by
  refine algebraicIndependent_iff.mpr fun p hp => ?_
  rw [← sub] at hp
  have hz : aeval f p = 0 := (original k).eq_zero_of_aeval_eq_zero _ hp
  calc
    p = (aeval g).comp (aeval f) p := by rw [back]; rfl
    _ = 0 := by rw [AlgHom.comp_apply, hz, map_zero]

theorem keepFirst : AlgebraicIndependent k ![x k, s k] := by
  apply undo k ![X 0, X 0 + X 1] ![X 0, X 1 - X 0]
  · ext i
    fin_cases i <;> simp [s]
  · ext i
    fin_cases i <;> simp

theorem keepSecond : AlgebraicIndependent k ![y k, s k] := by
  apply undo k ![X 1, X 0 + X 1] ![X 1 - X 0, X 0]
  · ext i
    fin_cases i <;> simp [s]
  · ext i
    fin_cases i <;> simp

def difference : MvPolynomial (Fin 3) k := X 2 - X 0 - X 1

theorem relation : difference k ≠ 0 ∧
    aeval ![x k, y k, s k] (difference k) = 0 := by
  constructor
  · intro h
    have test := congrArg (aeval ![(0 : k), 0, 1]) h
    simp [difference] at test
  · simp [difference, s]

theorem counterexample : AlgebraicIndependent k ![x k, y k] ∧
    AlgebraicIndependent k ![x k, s k] ∧ AlgebraicIndependent k ![y k, s k] ∧
    ¬ AlgebraicIndependent k ![x k, y k, s k] :=
  ⟨original k, keepFirst k, keepSecond k,
    fun h => (relation k).1 (h.eq_zero_of_aeval_eq_zero _ (relation k).2)⟩

theorem fractions : adjoin k {x k, y k} = ⊤ := by
  rw [← Matrix.range_cons_cons_empty _ _ ![]]
  apply top_unique
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Plane k) z
  rw [mem_adjoin_iff_div, ← aeval_range, readBack]
  exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩

theorem basisOfGeneration {ι L : Type*} [Field L] [Algebra k L] (v : ι → L)
    (hi : AlgebraicIndependent k v) (hg : adjoin k (Set.range v) = ⊤) :
    IsTranscendenceBasis k v := by
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hg]
  exact ⟨fun a => isAlgebraic_algebraMap (⟨a, trivial⟩ : (⊤ : IntermediateField k L))⟩

theorem basis : IsTranscendenceBasis k ![x k, y k] ∧
    adjoin k {x k, y k} = ⊤ ∧ Transcendental k (x k) ∧
    Transcendental k (y k) ∧ Transcendental k (s k) := by
  refine ⟨basisOfGeneration k _ (original k) ?_, fractions k, (original k).transcendental 0,
    (original k).transcendental 1, (keepFirst k).transcendental 1⟩
  rw [Matrix.range_cons_cons_empty, fractions]

abbrev K := adjoin k {x k}
def c : K k := AdjoinSimple.gen k (x k)
def shift : MvPolynomial (Fin 2) (K k) := X 1 - X 0 - C (c k)

theorem newEquation : shift k ≠ 0 ∧ aeval ![y k, s k] (shift k) = 0 := by
  constructor
  · intro h
    have test := congrArg (aeval ![(0 : K k), 1 + c k]) h
    simp [shift] at test
  · have hc : algebraMap (K k) (E k) (c k) = x k := rfl
    simp [shift, s, hc]

theorem paid : IsAlgebraic (K k) (x k) :=
  ⟨Polynomial.X - Polynomial.C (c k), Polynomial.X_sub_C_ne_zero _, by
    have hc : algebraMap (K k) (E k) (c k) = x k := rfl
    simp [hc]⟩

/-- Use the two-slot criterion, first over the polynomial ring then its fractions. -/
theorem oneLeft {L : Type*} [Field L] [Algebra k L] (a b : L)
    (hi : AlgebraicIndependent k ![a, b]) :
    Transcendental (adjoin k {a}) b := by
  apply IntermediateField.transcendental_adjoin_iff.mpr
  have h := hi.transcendental_adjoin (i := 1) (s := {0}) (by decide)
  rw [Set.image_singleton] at h
  exact h

theorem remaining : Transcendental (K k) (y k) ∧ Transcendental (K k) (s k) :=
  ⟨oneLeft k _ _ (original k), oneLeft k _ _ (keepFirst k)⟩

theorem tower : adjoin (K k) {y k} = ⊤ := by
  apply restrictScalars_injective k
  rw [K, adjoin_simple_adjoin_simple, fractions, restrictScalars_top]

theorem changeBase : IsAlgebraic (K k) (x k) ∧
    Transcendental (K k) (y k) ∧ Transcendental (K k) (s k) ∧
    ¬ AlgebraicIndependent (K k) ![y k, s k] ∧
    adjoin (K k) {y k} = ⊤ ∧ IsTranscendenceBasis (K k) ![y k] := by
  refine ⟨paid k, (remaining k).1, (remaining k).2,
    fun h => (newEquation k).1 (h.eq_zero_of_aeval_eq_zero _ (newEquation k).2), tower k, ?_⟩
  apply basisOfGeneration _ _ (algebraicIndependent_iff_transcendental.mpr (remaining k).1)
  rw [Matrix.range_cons_empty, tower]

def p := x k * y k
abbrev D := adjoin k {s k, p k}
def total : D k := ⟨s k, subset_adjoin _ _ (by simp)⟩
def product : D k := ⟨p k, subset_adjoin _ _ (by simp)⟩

def constraint : MvPolynomial (Fin 3) k := X 0 ^ 2 - X 1 * X 0 + X 2
def quadratic : Polynomial (D k) :=
  Polynomial.X ^ 2 - Polynomial.C (total k) * Polynomial.X + Polynomial.C (product k)

theorem eliminateY : x k * (s k - x k) = p k := by
  have recover : s k - x k = y k := by simp [s]
  exact congrArg (x k * ·) recover

theorem firstRoot : (x k)^2 - s k * x k + p k = 0 := by
  rw [← eliminateY k]
  ring

theorem constraintTest : constraint k ≠ 0 ∧
    aeval ![x k, s k, p k] (constraint k) = 0 := by
  constructor
  · intro h
    have test := congrArg (aeval ![(0 : k), 0, 1]) h
    simp [constraint] at test
  · simpa [constraint] using firstRoot k

theorem rootIdentities : (x k)^2 - s k * x k + p k = 0 ∧
    (y k)^2 - s k * y k + p k = 0 := by
  refine ⟨firstRoot k, ?_⟩
  unfold p s
  ring

theorem quadraticTest : quadratic k ≠ 0 ∧
    Polynomial.aeval (x k) (quadratic k) = 0 ∧
    Polynomial.aeval (y k) (quadratic k) = 0 := by
  constructor
  · intro h
    have test := congrArg (fun q : Polynomial (D k) => q.coeff 2) h
    simp [quadratic, Polynomial.coeff_X_pow] at test
  · have hs : algebraMap (D k) (E k) (total k) = s k := rfl
    have hp : algebraMap (D k) (E k) (product k) = p k := rfl
    simpa [quadratic, hs, hp] using rootIdentities k

theorem sumProduct : ¬ AlgebraicIndependent k ![x k, s k, p k] ∧
    IsAlgebraic (D k) (x k) ∧ IsAlgebraic (D k) (y k) := by
  obtain ⟨ne, hx, hy⟩ := quadraticTest k
  exact ⟨fun h => (constraintTest k).1 (h.eq_zero_of_aeval_eq_zero _ (constraintTest k).2),
    ⟨quadratic k, ne, hx⟩, ⟨quadratic k, ne, hy⟩⟩

theorem separate : Transcendental k (x k) ∧ Transcendental k (y k) ∧
    Transcendental k (s k) ∧ adjoin k {x k, y k, s k} = ⊤ ∧
    ¬ IsTranscendenceBasis k ![x k, y k, s k] := by
  obtain ⟨_, hf, hx, hy, hs⟩ := basis k
  refine ⟨hx, hy, hs, top_unique ?_, fun h => (counterexample k).2.2.2 h.1⟩
  rw [← hf]
  exact adjoin.mono _ _ _ (Set.insert_subset_insert (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

theorem pairs : AlgebraicIndependent k ![x k, y k] ∧
    AlgebraicIndependent k ![x k, s k] ∧ AlgebraicIndependent k ![y k, s k] ∧
    ¬ AlgebraicIndependent k ![x k, y k, s k] ∧
    IsTranscendenceBasis k ![x k, y k] ∧ adjoin k {x k, y k} = ⊤ := by
  obtain ⟨hxy, hxs, hys, h₃⟩ := counterexample k
  exact ⟨hxy, hxs, hys, h₃, (basis k).1, fractions k⟩

theorem contrast : x k ∉ Set.range (algebraMap k (E k)) ∧
    AlgebraicIndependent k ![y k, s k] ∧ IsAlgebraic (K k) (x k) ∧
    Transcendental (K k) (y k) ∧ Transcendental (K k) (s k) ∧
    ¬ AlgebraicIndependent (K k) ![y k, s k] ∧
    adjoin (K k) {y k} = ⊤ ∧ IsTranscendenceBasis (K k) ![y k] := by
  refine ⟨?_, keepSecond k, changeBase k⟩
  rintro ⟨a, ha⟩
  apply (basis k).2.2.1
  rw [← ha]
  exact isAlgebraic_algebraMap a

end Arche.Indets
