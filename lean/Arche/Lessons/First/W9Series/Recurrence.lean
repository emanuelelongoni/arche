import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# All solutions of a linear recurrence

The first `r` terms determine a solution, and combinations of `r` different geometric solutions
match every choice of the first `r` terms.
-/

namespace Arche.Lessons.First.W9Series.Recurrence

open Finset Polynomial

section Ring

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The homogeneous recurrence `a_n = c₁ a_{n-1} + ⋯ + c_r a_{n-r}` for `n ≥ r`.
The coefficient `c_{i+1}` of the text is `c i`. -/
def Homogeneous (c : Fin r → R) (a : ℕ → R) : Prop :=
  ∀ n, r ≤ n → a n = ∑ i : Fin r, c i * a (n - (i + 1))

/-- The recurrence with the right side `d`. The values `d n` with `n < r` play no role. -/
def WithRightSide (c : Fin r → R) (d : ℕ → R) (a : ℕ → R) : Prop :=
  ∀ n, r ≤ n → a n = ∑ i : Fin r, c i * a (n - (i + 1)) + d n

/-- The characteristic polynomial `T^r - c₁ T^{r-1} - ⋯ - c_r`. -/
noncomputable def charPoly (c : Fin r → R) : R[X] :=
  X ^ r - ∑ i : Fin r, C (c i) * X ^ (r - (i + 1))

theorem homogeneous_iff (c : Fin r → R) (a : ℕ → R) :
    Homogeneous c a ↔ WithRightSide c (fun _ => 0) a := by
  simp [Homogeneous, WithRightSide]

/-! ### Step 1: initial values determine the solution -/

/-- The sequence computed from the initial values `b` by the recurrence. -/
def computed (c : Fin r → R) (d : ℕ → R) (b : Fin r → R) (n : ℕ) : R :=
  if h : n < r then b ⟨n, h⟩
  else ∑ i : Fin r, c i * computed c d b (n - (i + 1)) + d n
termination_by n
decreasing_by have := i.2; omega

theorem computed_initial (c : Fin r → R) (d : ℕ → R) (b : Fin r → R) (i : Fin r) :
    computed c d b i = b i := by
  rw [computed, dite_eq_left i.2]

theorem computed_solution (c : Fin r → R) (d : ℕ → R) (b : Fin r → R) :
    WithRightSide c d (computed c d b) := by
  intro n hn
  rw [computed, dite_eq_right (by omega)]

/-- The recurrence leaves no choice: two solutions with the same first `r` terms are equal. -/
theorem eq_of_initial {c : Fin r → R} {d a a' : ℕ → R} (ha : WithRightSide c d a)
    (ha' : WithRightSide c d a') (h : ∀ i : Fin r, a i = a' i) : a = a' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n r with hn | hn
    · exact h ⟨n, hn⟩
    · rw [ha n hn, ha' n hn]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [ih _ (by have := i.2; omega)]

theorem part_a (c : Fin r → R) (d : ℕ → R) (b : Fin r → R) :
    ∃! a : ℕ → R, WithRightSide c d a ∧ ∀ i : Fin r, a i = b i :=
  ⟨computed c d b, ⟨computed_solution c d b, computed_initial c d b⟩, fun a ha =>
    eq_of_initial ha.1 (computed_solution c d b) fun i => by
      rw [ha.2 i, computed_initial]⟩

/-! ### Step 2: differences are homogeneous -/

theorem add_solution {c : Fin r → R} {a b : ℕ → R} (ha : Homogeneous c a)
    (hb : Homogeneous c b) : Homogeneous c (a + b) := by
  intro n hn
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  rw [← ha n hn, ← hb n hn]

theorem smul_solution {c : Fin r → R} (s : R) {a : ℕ → R} (ha : Homogeneous c a) :
    Homogeneous c (s • a) := by
  intro n hn
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha n hn, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Subtract the equations: the right sides cancel. -/
theorem sub_solution {c : Fin r → R} {d a p : ℕ → R} (ha : WithRightSide c d a)
    (hp : WithRightSide c d p) : Homogeneous c (a - p) := by
  intro n hn
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [ha n hn, hp n hn]
  ring

theorem add_homogeneous {c : Fin r → R} {d p h : ℕ → R} (hp : WithRightSide c d p)
    (hh : Homogeneous c h) : WithRightSide c d (p + h) := by
  intro n hn
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  rw [hp n hn, hh n hn]
  ring

theorem part_b {c : Fin r → R} {d p : ℕ → R} (hp : WithRightSide c d p) (a : ℕ → R) :
    WithRightSide c d a ↔ ∃! h : ℕ → R, Homogeneous c h ∧ a = p + h := by
  constructor
  · intro ha
    refine ⟨a - p, ⟨sub_solution ha hp, by abel⟩, ?_⟩
    rintro h ⟨-, rfl⟩
    abel
  · rintro ⟨h, ⟨hh, rfl⟩, -⟩
    exact add_homogeneous hp hh

/-! ### Step 3: geometric sequences are solutions -/

theorem root_iff (c : Fin r → R) (l : R) :
    (charPoly c).IsRoot l ↔ l ^ r = ∑ i : Fin r, c i * l ^ (r - (i + 1)) := by
  simp [charPoly, IsRoot, eval_finsetSum, sub_eq_zero]

/-- Multiply the equation of the root by `l ^ (n - r)`. -/
theorem geometric_solution {c : Fin r → R} {l : R} (hl : (charPoly c).IsRoot l) :
    Homogeneous c (fun n => l ^ n) := by
  intro n hn
  have h := congrArg (· * l ^ (n - r)) ((root_iff c l).1 hl)
  simp only [sum_mul] at h
  rw [← pow_add, Nat.add_sub_cancel' hn] at h
  change l ^ n = ∑ i : Fin r, c i * l ^ (n - (i + 1))
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pow_add]
  congr 2
  have := i.2
  omega

theorem combination_solution {c : Fin r → R} {ι : Type*} (s : Finset ι) (l u : ι → R)
    (hl : ∀ i, (charPoly c).IsRoot (l i)) :
    Homogeneous c (fun n => ∑ i ∈ s, u i * l i ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n _; simp
  | insert j s hj ih =>
    have := add_solution (smul_solution (u j) (geometric_solution (hl j))) ih
    convert this using 2 with n
    simp [sum_insert hj]

end Ring

section Field

variable {K : Type*} [Field K] {r : ℕ}

/-! ### Step 4: the first terms can be matched -/

/-- The linear map from the constants to the first `r` terms. -/
def firstTerms (l : Fin r → K) : (Fin r → K) →ₗ[K] (Fin r → K) where
  toFun u n := ∑ i, u i * l i ^ (n : ℕ)
  map_add' u v := by funext n; simp [add_mul, sum_add_distrib]
  map_smul' s u := by funext n; simp [mul_sum, mul_assoc]

/-- If the first `r` terms vanish, then `∑ uᵢ q(λᵢ) = 0` for every `q` of degree less than `r`. -/
theorem sum_eval_eq_zero {l u : Fin r → K} (h : firstTerms l u = 0) (q : K[X])
    (hq : q.natDegree < r) : ∑ i, u i * q.eval (l i) = 0 := by
  simp only [eval_eq_sum_range' hq, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have hk' : ∑ i, u i * l i ^ k = 0 := congrFun h ⟨k, mem_range.1 hk⟩
  calc ∑ i, u i * (q.coeff k * l i ^ k) = q.coeff k * ∑ i, u i * l i ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hk', mul_zero]

/-- The polynomial `∏_{i ≠ j} (T - λᵢ)` leaves only the term with `i = j`. -/
theorem firstTerms_injective {l : Fin r → K} (hl : Function.Injective l) :
    Function.Injective (firstTerms l) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  funext j
  let q : K[X] := ∏ i ∈ univ.erase j, (X - C (l i))
  have hdeg : q.natDegree < r := by
    have : q.natDegree = r - 1 := by
      simp [q, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (l i)]
    have := j.2
    omega
  have h := sum_eval_eq_zero hu q hdeg
  have hother : ∀ i ∈ univ, i ≠ j → u i * q.eval (l i) = 0 := by
    intro i _ hij
    have : q.eval (l i) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_erase.2 ⟨hij, mem_univ i⟩) (by simp)
    rw [this, mul_zero]
  rw [sum_eq_single_of_mem j (mem_univ j) hother] at h
  have hne : q.eval (l j) ≠ 0 := by
    rw [eval_prod]
    refine prod_ne_zero_iff.2 fun i hi => ?_
    simpa [sub_eq_zero] using fun e => (mem_erase.1 hi).1 (hl e).symm
  exact (mul_eq_zero.1 h).resolve_right hne

theorem match_initial {l : Fin r → K} (hl : Function.Injective l) (b : Fin r → K) :
    ∃! u : Fin r → K, ∀ n : Fin r, ∑ i, u i * l i ^ (n : ℕ) = b n := by
  have hinj := firstTerms_injective hl
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj b
  exact ⟨u, fun n => congrFun hu n, fun v hv => hinj ((funext hv).trans hu.symm)⟩

/-! ### Step 5: the formula -/

theorem part_c {c l : Fin r → K} (hl : Function.Injective l)
    (hroot : ∀ i, (charPoly c).IsRoot (l i)) {a : ℕ → K} (ha : Homogeneous c a) :
    ∃! u : Fin r → K, ∀ n, a n = ∑ i, u i * l i ^ n := by
  obtain ⟨u, hu, huniq⟩ := match_initial hl fun n => a n
  refine ⟨u, fun n => ?_, fun v hv => huniq v fun n => (hv n).symm⟩
  exact congrFun (eq_of_initial ((homogeneous_iff c a).1 ha)
    ((homogeneous_iff c _).1 (combination_solution univ l u hroot)) fun i => (hu i).symm) n

end Field

/-- comb.genfun.solutions.proof. All three parts; in (c) the converse is the last clause.
The order `r = 0` is allowed too. -/
theorem solutions :
    (∀ (R : Type*) [CommRing R] (r : ℕ) (c : Fin r → R) (d : ℕ → R),
      (∀ b : Fin r → R, ∃! a : ℕ → R, WithRightSide c d a ∧ ∀ i : Fin r, a i = b i) ∧
      (∀ a b : ℕ → R, Homogeneous c a → Homogeneous c b → Homogeneous c (a + b)) ∧
      (∀ (s : R) (a : ℕ → R), Homogeneous c a → Homogeneous c (s • a)) ∧
      (∀ p : ℕ → R, WithRightSide c d p → ∀ a : ℕ → R,
        WithRightSide c d a ↔ ∃! h : ℕ → R, Homogeneous c h ∧ a = p + h)) ∧
    (∀ (K : Type*) [Field K] (r : ℕ) (c l : Fin r → K), Function.Injective l →
      (∀ i, (charPoly c).IsRoot (l i)) →
      (∀ a : ℕ → K, Homogeneous c a → ∃! u : Fin r → K, ∀ n, a n = ∑ i, u i * l i ^ n) ∧
      (∀ u : Fin r → K, Homogeneous c fun n => ∑ i, u i * l i ^ n)) :=
  ⟨fun _ _ _ c d => ⟨part_a c d, fun _ _ => add_solution, fun s _ => smul_solution s,
      fun _ hp => part_b hp⟩,
    fun _ _ _ _ l hl hroot => ⟨fun _ => part_c hl hroot,
      fun u => combination_solution univ l u hroot⟩⟩

end Arche.Lessons.First.W9Series.Recurrence
