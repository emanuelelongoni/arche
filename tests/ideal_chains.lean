import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.IdealChains TwoSidedIdeal

variable {R : Type*} [Ring R]

example : (∀ c : ℕ → TwoSidedIdeal R, Monotone c → ∃ n, ∀ m ≥ n, c m = c n) ↔
    ∀ I : TwoSidedIdeal R, ∃ s : Finset R, span (s : Set R) = I :=
  finiteCriterion

example : ACC R ↔ ∀ F : Set (TwoSidedIdeal R), F.Nonempty →
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J → J = I := maximalCriterion

example : ACC ℤ ∧ ∀ L : ℕ, ∃ c : ℕ → TwoSidedIdeal ℤ, Monotone c ∧
    (∀ n < L, c n < c (n+1)) ∧ ∀ n ≥ L, c n = span {1} := noBound

variable (K : Type*) [Field K]
open MvPolynomial

example : (∀ n, initial K n < initial K (n+1)) ∧ (∀ n, tail K (n+1) < tail K n) ∧
    ¬ ACC (MvPolynomial ℕ K) ∧ ¬ DCC (MvPolynomial ℕ K) ∧
    ¬ Generated (gather (initial K) (initialStrict K).monotone) := bothFailures K

example (h : ACC R) (I : TwoSidedIdeal R) :
    ∃ s : Finset R, span (s : Set R) = I := finish h I

example (c : ℕ → TwoSidedIdeal R) (h : Monotone c) (x : R) :
    x ∈ gather c h ↔ ∃ n, x ∈ c n := gathered h x

example (c : ℕ → TwoSidedIdeal R) (h : Monotone c) (fg : Generated (gather c h)) :
    ∃ n, ∀ m ≥ n, c m = c n := settle h fg

example (fg : ∀ I : TwoSidedIdeal R, Generated I) : ACC R := reverseChain fg

example : HasMax pair (span {2}) ∧ HasMax pair (span {3}) ∧
    ¬ ∃ I ∈ pair, ∀ J ∈ pair, J ≤ I := twoMaxima

example (s : Set ℕ) (j : ℕ) (hj : j ∉ s) : (X j : MvPolynomial ℕ K) ∉ span (X '' s) :=
  separate K s j hj

example : (ACC R ↔ ∀ F : Set (TwoSidedIdeal R), F.Nonempty →
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J → J = I) ∧
    (HasMax pair (span {2}) ∧ HasMax pair (span {3}) ∧ ¬ ∃ I ∈ pair, ∀ J ∈ pair, J ≤ I) ∧
    (ACC ℤ ∧ ∀ L : ℕ, ∃ c : ℕ → TwoSidedIdeal ℤ, Monotone c ∧
      (∀ n < L, c n < c (n+1)) ∧ ∀ n ≥ L, c n = span {1}) := Arche.IdealChains.count

example : ACC ℤ := integers

example (a x : ℤ) : x ∈ span ({a} : Set ℤ) ↔ a ∣ x := multiples a x

example (n : ℕ) : initial K n = span (X '' {i | i ≤ n}) := rfl
example (n : ℕ) : tail K n = span (X '' {i | n ≤ i}) := rfl

example : ¬ ACC (MvPolynomial ℕ K) ∧
    ¬ (∀ c : ℕ → TwoSidedIdeal (MvPolynomial ℕ K), Antitone c → ∃ n, ∀ m ≥ n, c m = c n) :=
  chainFailures K

example : ¬ Generated (gather (initial K) (initialStrict K).monotone) := unfinished K

example : pair = ({span {2}, span {3}} : Set (TwoSidedIdeal ℤ)) := rfl

example (I : TwoSidedIdeal ℤ) :
    HasMax pair I ↔ I ∈ pair ∧ ∀ J ∈ pair, I ≤ J → J = I := Iff.rfl

open Lean in
run_cmd do
  for (decl, steps) in [
      (``climb, [``strictMono_nat_of_lt_succ]),
      (``enlarge, [``span_mono, ``subset_span]),
      (``finish, [``climb, ``enlarge]),
      (``gathered, [``gather, ``mem_mk']),
      (``commonStage, [``gathered, ``Finset.induction_on]),
      (``settle, [``commonStage, ``gathered, ``span_le]),
      (``reverseChain, [``settle]),
      (``finiteCriterion, [``finish, ``reverseChain]),
      (``maximalCriterion, [``climb, ``Set.range]),
      (``multiples, [``Ideal.mem_span_singleton]),
      (``incomparable, [``multiples]),
      (``twoMaxima, [``incomparable]),
      (``integers, [``Ideal.span_singleton_generator, ``reverseChain]),
      (``powers, [``pow_dvd_pow, ``Int.le_of_dvd]),
      (``noBound, [``integers, ``powers]),
      (``Arche.IdealChains.count, [``twoMaxima, ``maximalCriterion, ``noBound]),
      (``separate, [``MvPolynomial.eval_X, ``TwoSidedIdeal.mem_ker, ``span_le]),
      (``Arche.IdealChains.change, [``span_mono, ``separate]),
      (``initialStrict, [``Arche.IdealChains.change]),
      (``tailStrict, [``Arche.IdealChains.change]),
      (``chainFailures, [``initialStrict, ``tailStrict]),
      (``unfinished, [``settle]),
      (``bothFailures, [``chainFailures, ``unfinished])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
