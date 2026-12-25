import Arche.Lessons.First.L1Bases.Selection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AlwaysABasis

/-!
Certificates for the drills of `library/drills/dev.lin.bases.existence.always-a-basis.yaml`.

A list of vectors is a map `v : Fin n → V`, so its places are counted from `0`. The rule
`Kept K v k` of `Arche.Lessons.First.L1Bases.Selection` says that `v k` is not a combination of the
vectors at the places before `k`. What a set `J` reaches is `span K J`, and `J` is independent if
`LinearIndepOn K id J`.
-/

open Submodule Set Polynomial
open Arche.Lessons.First.L1Bases.Selection

universe u v

section General
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A vector is kept if some linear map to the scalars is `0` on all vectors before it, and not `0` on
the vector itself. -/
lemma kept_of_functional {n : ℕ} {w : Fin n → V} {k : Fin n} (f : V →ₗ[K] K)
    (h : ∀ i, i < k → f (w i) = 0) (hk : f (w k) ≠ 0) : Kept K w k := by
  intro hmem
  have hle : span K (w '' {i | i < k}) ≤ LinearMap.ker f := by
    rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  exact hk (hle hmem)

variable (K) in
/-- The set of the vectors that are kept when one goes through the list from the first to the last. -/
def keptVectors {n : ℕ} (w : Fin n → V) : Set V := w '' {i | Kept K w i}

/-- The kept vectors are independent, and they reach what the whole list reaches. -/
lemma keptVectors_basis {n : ℕ} (w : Fin n → V) :
    LinearIndepOn K id (keptVectors K w) ∧ span K (keptVectors K w) = span K (range w) := by
  have e : keptVectors K w = keptSet K w n := by
    ext x; simp [keptVectors, keptSet]
  have e' : w '' {i : Fin n | (i : ℕ) < n} = range w := by
    ext x; simp
  exact ⟨e ▸ (keptSet_independent w n).1, by rw [e, span_keptSet, e']⟩

end General

/-! ### Which are new? -/

/-- The list of the drill `go-through-a-list`. -/
def sixVectors : Fin 6 → ℚ × ℚ × ℚ :=
  ![(0, 0, 0), (1, 2, 0), (2, 4, 0), (0, 1, 1), (1, 0, 0), (1, 3, 1)]

/-- Drill `dev.lin.bases.existence.always-a-basis/go-through-a-list`. The vectors at the places `1`,
`3` and `4` (counted from `0`) are kept, and the ones at `0`, `2` and `5` are not. The other parts are
the reasons of the explanation: `(2, 4, 0)` is twice `(1, 2, 0)`; `(0, 1, 1)` is not a multiple of
`(1, 2, 0)`; `(1, 0, 0)` is not a combination of these two, since the entries would give `b = 0`,
`a = 1` and `2a = 0`; and `(1, 3, 1)` is the sum of two kept vectors. The last part is the note: the
kept vectors reach what the whole list reaches. -/
theorem go_through_a_list :
    (¬ Kept ℚ sixVectors 0 ∧ Kept ℚ sixVectors 1 ∧ ¬ Kept ℚ sixVectors 2 ∧ Kept ℚ sixVectors 3 ∧
      Kept ℚ sixVectors 4 ∧ ¬ Kept ℚ sixVectors 5) ∧
    ((2, 4, 0) : ℚ × ℚ × ℚ) = (2 : ℚ) • ((1, 2, 0) : ℚ × ℚ × ℚ) ∧
    (∀ a : ℚ, ((0, 1, 1) : ℚ × ℚ × ℚ) ≠ a • ((1, 2, 0) : ℚ × ℚ × ℚ)) ∧
    (∀ a b : ℚ, ((1, 0, 0) : ℚ × ℚ × ℚ) = a • ((1, 2, 0) : ℚ × ℚ × ℚ) + b • ((0, 1, 1) : ℚ × ℚ × ℚ) →
      b = 0 ∧ a = 1 ∧ 2 * a = 0) ∧
    (∀ a b : ℚ, ((1, 0, 0) : ℚ × ℚ × ℚ) ≠
      a • ((1, 2, 0) : ℚ × ℚ × ℚ) + b • ((0, 1, 1) : ℚ × ℚ × ℚ)) ∧
    ((1, 3, 1) : ℚ × ℚ × ℚ) = (1, 2, 0) + (0, 1, 1) ∧
    span ℚ {((1, 2, 0) : ℚ × ℚ × ℚ), (0, 1, 1), (1, 0, 0)} = span ℚ (range sixVectors) := by
  have h4 : ∀ a b : ℚ, ((1, 0, 0) : ℚ × ℚ × ℚ) =
      a • ((1, 2, 0) : ℚ × ℚ × ℚ) + b • ((0, 1, 1) : ℚ × ℚ × ℚ) → b = 0 ∧ a = 1 ∧ 2 * a = 0 := by
    intro a b h
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hb : b = 0 := by linarith
    exact ⟨hb, by linarith, by rw [hb] at h2; linarith⟩
  have k0 : ¬ Kept ℚ sixVectors 0 := fun h => h (by
    rw [show sixVectors 0 = 0 from rfl]; exact zero_mem _)
  have k1 : Kept ℚ sixVectors 1 := by
    refine kept_of_functional (LinearMap.fst ℚ ℚ (ℚ × ℚ)) (fun i hi => ?_) (by simp [sixVectors])
    fin_cases i <;> first | (exfalso; revert hi; decide) | simp [sixVectors]
  have k2 : ¬ Kept ℚ sixVectors 2 := fun h => h (by
    rw [show sixVectors 2 = (2 : ℚ) • sixVectors 1 by simp [sixVectors]; norm_num]
    exact smul_mem _ _ (subset_span ⟨1, by decide, rfl⟩))
  have k3 : Kept ℚ sixVectors 3 := by
    refine kept_of_functional ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
      (fun i hi => ?_) (by simp [sixVectors])
    fin_cases i <;> first | (exfalso; revert hi; decide) | simp [sixVectors]
  have k4 : Kept ℚ sixVectors 4 := by
    refine kept_of_functional ((2 : ℚ) • LinearMap.fst ℚ ℚ (ℚ × ℚ) -
      (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)) +
      (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))) (fun i hi => ?_)
      (by simp [sixVectors])
    fin_cases i <;> first | (exfalso; revert hi; decide) | norm_num [sixVectors]
  have k5 : ¬ Kept ℚ sixVectors 5 := fun h => h (by
    rw [show sixVectors 5 = sixVectors 1 + sixVectors 3 by simp [sixVectors]; norm_num]
    exact add_mem (subset_span ⟨1, by decide, rfl⟩) (subset_span ⟨3, by decide, rfl⟩))
  refine ⟨⟨k0, k1, k2, k3, k4, k5⟩, by norm_num, fun a h => ?_, h4, fun a b h => ?_, by norm_num, ?_⟩
  · simp at h
  · obtain ⟨-, h1, h2⟩ := h4 a b h
    rw [h1] at h2
    norm_num at h2
  · rw [← (keptVectors_basis sixVectors).2]
    congr 1
    have : {i | Kept ℚ sixVectors i} = {1, 3, 4} := by
      ext i
      fin_cases i <;> simp [k0, k1, k2, k3, k4, k5]
    rw [keptVectors, this, image_insert_eq, image_pair]
    rfl

/-- Drill `dev.lin.bases.existence.always-a-basis/other-order`. From the list `(1, 0), (2, 0)` one keeps
`(1, 0)`, and in the opposite order one keeps `(2, 0)`, and these are not the same vectors. So the same
vectors are not always kept. For some lists they are: from `(1, 0), (0, 1)` both are kept both times.
The last part holds for every finite list over every field: both times the kept vectors are independent
and reach what the list reaches, so both times one gets a basis of the same space. -/
theorem other_order :
    (keptVectors ℚ ![((1, 0) : ℚ × ℚ), (2, 0)] = {(1, 0)} ∧
      keptVectors ℚ (![((1, 0) : ℚ × ℚ), (2, 0)] ∘ Fin.rev) = {(2, 0)} ∧
      ({(1, 0)} : Set (ℚ × ℚ)) ≠ {(2, 0)}) ∧
    (keptVectors ℚ ![((1, 0) : ℚ × ℚ), (0, 1)] = {(1, 0), (0, 1)} ∧
      keptVectors ℚ (![((1, 0) : ℚ × ℚ), (0, 1)] ∘ Fin.rev) = {(1, 0), (0, 1)}) ∧
    ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) (w : Fin n → V),
      (LinearIndepOn K id (keptVectors K w) ∧ span K (keptVectors K w) = span K (range w)) ∧
      LinearIndepOn K id (keptVectors K (w ∘ Fin.rev)) ∧
        span K (keptVectors K (w ∘ Fin.rev)) = span K (range w) := by
  -- the first of two vectors is kept if it is not zero
  have first : ∀ w : Fin 2 → ℚ × ℚ, w 0 ≠ 0 → Kept ℚ w 0 := fun w h hm => by
    have : w '' {i : Fin 2 | i < 0} = ∅ := by simp
    rw [this, span_empty, mem_bot] at hm
    exact h hm
  have one : ∀ (w : Fin 2 → ℚ × ℚ), w 0 ≠ 0 → (∃ c : ℚ, w 1 = c • w 0) →
      keptVectors ℚ w = {w 0} := by
    rintro w h ⟨c, hc⟩
    have h1 : ¬ Kept ℚ w 1 := fun hk => hk (by
      rw [hc]; exact smul_mem _ _ (subset_span ⟨0, by decide, rfl⟩))
    have : {i | Kept ℚ w i} = {0} := by
      ext i; fin_cases i <;> simp [first w h, h1]
    rw [keptVectors, this, image_singleton]
  have two : ∀ (w : Fin 2 → ℚ × ℚ) (f : ℚ × ℚ →ₗ[ℚ] ℚ), w 0 ≠ 0 → f (w 0) = 0 → f (w 1) ≠ 0 →
      keptVectors ℚ w = {w 0, w 1} := by
    intro w f h h0 hf
    have h1 : Kept ℚ w 1 := kept_of_functional f (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h0) hf
    have : {i | Kept ℚ w i} = {0, 1} := by
      ext i; fin_cases i <;> simp [first w h, h1]
    rw [keptVectors, this, image_pair]
  refine ⟨⟨?_, ?_, by simp⟩, ⟨?_, ?_⟩, fun K V _ _ _ n w => ⟨keptVectors_basis w, ?_⟩⟩
  · exact one _ (by simp) ⟨2, by simp⟩
  · exact one _ (by simp [Fin.rev]) ⟨1 / 2, by simp [Fin.rev]⟩
  · exact two _ (LinearMap.snd ℚ ℚ ℚ) (by simp) (by simp) (by simp)
  · rw [two _ (LinearMap.fst ℚ ℚ ℚ) (by simp [Fin.rev]) (by simp [Fin.rev]) (by simp [Fin.rev])]
    exact Set.pair_comm _ _
  · have h := keptVectors_basis (K := K) (w ∘ Fin.rev)
    rwa [Fin.rev_surjective.range_comp] at h

/-! ### Can it be enlarged? -/

/-- Drill `dev.lin.bases.existence.always-a-basis/one-value-is-different`. For a rational number `t` the
three vectors are dependent exactly when `t = 2`. The other parts are the explanation: the first two
are independent; the three are dependent exactly when the third is a combination of the first two; and
the first two entries allow only the numbers `1` and `t`, which give `(1, t, 1 + t)`. -/
theorem one_value_is_different :
    (∀ t : ℚ, ¬ LinearIndependent ℚ ![((1, 0, 1) : ℚ × ℚ × ℚ), (0, 1, 1), (1, t, 3)] ↔ t = 2) ∧
    LinearIndependent ℚ ![((1, 0, 1) : ℚ × ℚ × ℚ), (0, 1, 1)] ∧
    (∀ t : ℚ, ¬ LinearIndependent ℚ ![((1, 0, 1) : ℚ × ℚ × ℚ), (0, 1, 1), (1, t, 3)] ↔
      ∃ a b : ℚ, a • ((1, 0, 1) : ℚ × ℚ × ℚ) + b • ((0, 1, 1) : ℚ × ℚ × ℚ) = (1, t, 3)) ∧
    (∀ t z a b : ℚ, a • ((1, 0, 1) : ℚ × ℚ × ℚ) + b • ((0, 1, 1) : ℚ × ℚ × ℚ) = (1, t, z) →
      a = 1 ∧ b = t) ∧
    ∀ t : ℚ, (1 : ℚ) • ((1, 0, 1) : ℚ × ℚ × ℚ) + t • ((0, 1, 1) : ℚ × ℚ × ℚ) = (1, t, 1 + t) := by
  have comb : ∀ t : ℚ, (∃ a b : ℚ, a • ((1, 0, 1) : ℚ × ℚ × ℚ) + b • ((0, 1, 1) : ℚ × ℚ × ℚ) =
      (1, t, 3)) ↔ t = 2 := by
    intro t
    constructor
    · rintro ⟨a, b, h⟩
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
      linarith [h.1, h.2.1, h.2.2]
    · rintro rfl
      exact ⟨1, 2, by norm_num⟩
  have main : ∀ t : ℚ,
      ¬ LinearIndependent ℚ ![((1, 0, 1) : ℚ × ℚ × ℚ), (0, 1, 1), (1, t, 3)] ↔ t = 2 := by
    intro t
    rw [← not_iff_not, not_not, Fintype.linearIndependent_iff]
    simp only [Fin.sum_univ_three, Matrix.cons_val, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk_eq_zero]
    constructor
    · rintro h rfl
      have := h ![1, 2, -1] (by simp; norm_num) 0
      simp at this
    · rintro ht g ⟨h1, h2, h3⟩
      have hg : g 2 * (2 - t) = 0 := by linear_combination h3 - h1 - h2
      have g2 : g 2 = 0 := (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 (Ne.symm ht))
      rw [g2] at h1 h2
      intro i
      fin_cases i
      · simpa using h1
      · simpa using h2
      · exact g2
  refine ⟨main, ?_, fun t => (main t).trans (comb t).symm, fun t z a b h => ?_, fun t => by simp⟩
  · rw [LinearIndependent.pair_iff]
    intro a b h
    simpa using And.intro (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
  · simpa using And.intro (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)

/-- No vector can be added to the set `J` so that it stays independent. -/
def CannotBeEnlarged (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (J : Set V) : Prop := ∀ p, p ∉ J → ¬ LinearIndepOn K id (insert p J)

/-- An independent set cannot be enlarged exactly when it reaches every vector. -/
lemma cannotBeEnlarged_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {J : Set V} (hJ : LinearIndepOn K id J) : CannotBeEnlarged K J ↔ span K J = ⊤ := by
  rw [eq_top_iff']
  constructor
  · intro h p
    by_contra hp
    exact h p (fun hm => hp (subset_span hm)) (hJ.id_insert hp)
  · intro h p hp hi
    exact ((linearIndepOn_id_insert hp).1 hi).2 (h p)

/-- The powers `1, x, x², …`, one polynomial of each degree. -/
noncomputable def powers (K : Type u) [Field K] : Polynomial.Sequence K where
  elems' n := X ^ n
  degree_eq' n := degree_X_pow n

/-- The sums `1, 1 + x, 1 + x + x², …`, one polynomial of each degree. -/
noncomputable def sums : Polynomial.Sequence ℚ where
  elems' n := ∑ i ∈ Finset.range (n + 1), X ^ i
  degree_eq' n := by
    rw [Finset.sum_range_succ, degree_add_eq_right_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_)
    rw [degree_X_pow]
    exact Nat.cast_lt.2 (Finset.mem_range.1 hi)

/-- A set with one polynomial of each degree is independent and reaches every polynomial. -/
lemma sequence_basis {K : Type u} [Field K] (S : Polynomial.Sequence K) :
    LinearIndepOn K id (range S) ∧ span K (range S) = ⊤ :=
  ⟨S.linearIndependent.linearIndepOn_id,
    S.span fun i => (leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit⟩

/-- The powers up to `xⁿ` reach exactly the polynomials of degree at most `n`. -/
lemma span_powers_le (K : Type u) [Field K] (n : ℕ) :
    span K ((fun i : ℕ => (X : K[X]) ^ i) '' Iic n) = degreeLE K n :=
  (powers K).span_degreeLE fun i _ => (leadingCoeff_ne_zero.2 ((powers K).ne_zero i)).isUnit

/-- If all polynomials of a set have the coefficient `0` at `xᵏ`, then `xᵏ` cannot be reached. -/
lemma power_notMem {K : Type u} [Field K] {J : Set K[X]} (k : ℕ) (h : ∀ p ∈ J, p.coeff k = 0) :
    X ^ k ∉ span K J := by
  intro hm
  have hle : span K J ≤ LinearMap.ker (lcoeff K k) := span_le.2 fun p hp => h p hp
  have := hle hm
  simp [LinearMap.mem_ker] at this

/-- Drill `dev.lin.bases.existence.always-a-basis/cannot-be-enlarged`. The five sets are independent; no
polynomial can be added to the first and to the third, and one can be added to the second, the fourth
and the fifth. The other parts are the explanation: in every vector space an independent set cannot be
enlarged exactly when it reaches every vector; the polynomials of the first and the third set have the
degrees `0, 1, 2, …`; the missing polynomials are `1`, `x` and `x¹⁰¹`; and the last set reaches exactly
the polynomials of degree at most `100`. -/
theorem cannot_be_enlarged :
    (LinearIndepOn ℚ id (range fun n : ℕ => (X : ℚ[X]) ^ n) ∧
      LinearIndepOn ℚ id (range fun n : ℕ => (X : ℚ[X]) ^ (n + 1)) ∧
      LinearIndepOn ℚ id (range fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (X : ℚ[X]) ^ i) ∧
      LinearIndepOn ℚ id (range fun n : ℕ => (X : ℚ[X]) ^ (2 * n)) ∧
      LinearIndepOn ℚ id ((fun n : ℕ => (X : ℚ[X]) ^ n) '' Iic 100)) ∧
    (CannotBeEnlarged ℚ (range fun n : ℕ => (X : ℚ[X]) ^ n) ∧
      ¬ CannotBeEnlarged ℚ (range fun n : ℕ => (X : ℚ[X]) ^ (n + 1)) ∧
      CannotBeEnlarged ℚ (range fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (X : ℚ[X]) ^ i) ∧
      ¬ CannotBeEnlarged ℚ (range fun n : ℕ => (X : ℚ[X]) ^ (2 * n)) ∧
      ¬ CannotBeEnlarged ℚ ((fun n : ℕ => (X : ℚ[X]) ^ n) '' Iic 100)) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (J : Set V),
      LinearIndepOn K id J → (CannotBeEnlarged K J ↔ span K J = ⊤)) ∧
    (∀ n : ℕ, ((X : ℚ[X]) ^ n).degree = n ∧
      (∑ i ∈ Finset.range (n + 1), (X : ℚ[X]) ^ i).degree = n) ∧
    (1 : ℚ[X]) ∉ span ℚ (range fun n : ℕ => (X : ℚ[X]) ^ (n + 1)) ∧
    (X : ℚ[X]) ∉ span ℚ (range fun n : ℕ => (X : ℚ[X]) ^ (2 * n)) ∧
    (∀ p : ℚ[X], p ∈ span ℚ ((fun n : ℕ => (X : ℚ[X]) ^ n) '' Iic 100) ↔ p.degree ≤ 100) ∧
    LinearIndepOn ℚ id (insert (X ^ 101) ((fun n : ℕ => (X : ℚ[X]) ^ n) '' Iic 100)) := by
  have b0 : LinearIndepOn ℚ id (range fun n : ℕ => (X : ℚ[X]) ^ n) ∧
    span ℚ (range fun n : ℕ => (X : ℚ[X]) ^ n) = ⊤ := sequence_basis (powers ℚ)
  have b2 : LinearIndepOn ℚ id (range fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (X : ℚ[X]) ^ i) ∧
    span ℚ (range fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (X : ℚ[X]) ^ i) = ⊤ := sequence_basis sums
  have i1 := b0.1.mono (t := range fun n : ℕ => (X : ℚ[X]) ^ (n + 1))
    (range_subset_iff.2 fun n => ⟨n + 1, rfl⟩)
  have i3 := b0.1.mono (t := range fun n : ℕ => (X : ℚ[X]) ^ (2 * n))
    (range_subset_iff.2 fun n => ⟨2 * n, rfl⟩)
  have i4 := b0.1.mono (image_subset_range (fun n : ℕ => (X : ℚ[X]) ^ n) (Iic 100))
  have n1 : (1 : ℚ[X]) ∉ span ℚ (range fun n : ℕ => (X : ℚ[X]) ^ (n + 1)) := by
    rw [← pow_zero (X : ℚ[X])]
    refine power_notMem 0 ?_
    rintro _ ⟨n, rfl⟩
    simp
  have n3 : (X : ℚ[X]) ∉ span ℚ (range fun n : ℕ => (X : ℚ[X]) ^ (2 * n)) := by
    have := power_notMem (K := ℚ) (J := range fun n : ℕ => (X : ℚ[X]) ^ (2 * n)) 1 (by
      rintro _ ⟨n, rfl⟩
      rw [coeff_X_pow, ite_eq_right (by omega)])
    rwa [pow_one] at this
  have n4 : (X : ℚ[X]) ^ 101 ∉ span ℚ ((fun n : ℕ => (X : ℚ[X]) ^ n) '' Iic 100) := by
    refine power_notMem 101 ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [mem_Iic] at hn
    exact (coeff_X_pow n 101).trans (ite_eq_right (by omega))
  refine ⟨⟨b0.1, i1, b2.1, i3, i4⟩,
    ⟨(cannotBeEnlarged_iff b0.1).2 b0.2, fun h => n1 ?_, (cannotBeEnlarged_iff b2.1).2 b2.2,
      fun h => n3 ?_, fun h => n4 ?_⟩,
    fun K V _ _ _ J hJ => cannotBeEnlarged_iff hJ,
    fun n => ⟨(powers ℚ).degree_eq n, sums.degree_eq n⟩, n1, n3, fun p => ?_, i4.id_insert n4⟩
  · rw [(cannotBeEnlarged_iff i1).1 h]; trivial
  · rw [(cannotBeEnlarged_iff i3).1 h]; trivial
  · rw [(cannotBeEnlarged_iff i4).1 h]; trivial
  · rw [span_powers_le, mem_degreeLE]; rfl

/-! ### What the union inherits -/

/-- Drill `dev.lin.bases.existence.always-a-basis/union-that-spans`. Over every field, the sets
`Jₙ = {1, x, …, xⁿ}` of polynomials are each contained in the next, `Jₙ` reaches exactly the
polynomials of degree at most `n` and so does not span, and the union spans. So the answer is yes. The
other parts hold for all sets `J₀ ⊆ J₁ ⊆ …` in every vector space: finitely many vectors of the union
lie together in one of the sets (the note), and if all the sets are independent, so is the union. -/
theorem union_that_spans :
    (∀ (K : Type u) [Field K],
      (∀ n : ℕ, (fun i : ℕ => (X : K[X]) ^ i) '' Iic n ⊆
        (fun i : ℕ => (X : K[X]) ^ i) '' Iic (n + 1)) ∧
      (∀ (n : ℕ) (p : K[X]), p ∈ span K ((fun i : ℕ => (X : K[X]) ^ i) '' Iic n) ↔ p.degree ≤ n) ∧
      (∀ n : ℕ, span K ((fun i : ℕ => (X : K[X]) ^ i) '' Iic n) ≠ ⊤) ∧
      span K (⋃ n : ℕ, (fun i : ℕ => (X : K[X]) ^ i) '' Iic n) = ⊤) ∧
    ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (J : ℕ → Set V),
      (∀ n, J n ⊆ J (n + 1)) →
      (∀ t : Finset V, (t : Set V) ⊆ ⋃ n, J n → ∃ n, (t : Set V) ⊆ J n) ∧
      ((∀ n, LinearIndepOn K id (J n)) → LinearIndepOn K id (⋃ n, J n)) := by
  refine ⟨fun K _ => ⟨fun n => image_mono (Iic_subset_Iic.2 n.le_succ), fun n p => ?_,
    fun n h => ?_, ?_⟩, fun K V _ _ _ J hJ => ?_⟩
  · rw [span_powers_le, mem_degreeLE]
  · have : (X : K[X]) ^ (n + 1) ∈ degreeLE K n := by
      rw [← span_powers_le, h]; trivial
    rw [mem_degreeLE, degree_X_pow] at this
    have : n + 1 ≤ n := by exact_mod_cast this
    omega
  · rw [← image_iUnion, iUnion_Iic, image_univ]
    exact (sequence_basis (powers K)).2
  · have hd : Directed (· ⊆ ·) J := (monotone_nat_of_le_succ hJ).directed_le
    exact ⟨fun t ht => hd.exists_mem_subset_of_finset_subset_biUnion ht,
      linearIndepOn_iUnion_of_directed hd⟩

/-! ### Leaving out -/

/-- Drill `dev.lin.bases.existence.always-a-basis/finite-space`. Let `V` have finitely many vectors, and
let `S₀ ⊇ S₁ ⊇ …` all span `V` (the drill counts from `1`). From some place on all the sets are the
same, this set is what they have in common, and it spans `V`. The second part shows that such sets
exist which really become smaller: all of the field with three elements, and then `{1}`. The last part
shows that finiteness is needed: in the rational numbers the sets `{n, n + 1, …}` with `n ≥ 1` all span,
and they have nothing in common. -/
theorem finite_space :
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [Finite V] (S : ℕ → Set V),
      (∀ n, S (n + 1) ⊆ S n) → (∀ n, span K (S n) = ⊤) →
      (∃ N, (∀ n, N ≤ n → S n = S N) ∧ ⋂ n, S n = S N) ∧ span K (⋂ n, S n) = ⊤) ∧
    (∃ S : ℕ → Set (ZMod 3), (∀ n, S (n + 1) ⊆ S n) ∧ (∀ n, span (ZMod 3) (S n) = ⊤) ∧
      S 1 ≠ S 0) ∧
    ((∀ n, endPiece (n + 1 + 1) ⊆ endPiece (n + 1)) ∧ (∀ n, span ℚ (endPiece (n + 1)) = ⊤) ∧
      ⋂ n, endPiece (n + 1) = ∅ ∧ span ℚ (⋂ n, endPiece (n + 1)) ≠ ⊤) := by
  refine ⟨fun K V _ _ _ _ S hS hspan => ?_, ?_, ?_⟩
  · have ha : Antitone S := antitone_nat_of_succ_le hS
    let N := Function.argmin fun n => (S n).ncard
    have hN : ∀ n, N ≤ n → S n = S N := fun n hn =>
      Set.eq_of_subset_of_ncard_le (ha hn) (Function.argmin_le (fun n => (S n).ncard) n)
        (Set.toFinite _)
    have hI : ⋂ n, S n = S N := by
      refine (iInter_subset S N).antisymm (subset_iInter fun n => ?_)
      rcases le_total N n with h | h
      · exact (hN n h).ge
      · exact ha h
    exact ⟨⟨N, hN, hI⟩, hI ▸ hspan N⟩
  · have h1 : span (ZMod 3) ({1} : Set (ZMod 3)) = ⊤ := Ideal.span_singleton_one
    refine ⟨fun n => if n = 0 then univ else {1}, fun n => by simp, fun n => ?_, fun h => ?_⟩
    · by_cases hn : n = 0 <;> simp [hn, h1]
    · have : (0 : ZMod 3) ∈ ({1} : Set (ZMod 3)) := by
        simp only [one_ne_zero, ite_false, ite_true] at h
        rw [h]; trivial
      exact absurd this (by decide)
  · obtain ⟨h1, h2, h3, -⟩ := false_descending (K := ℚ) (V := ℚ)
    have e : ⋂ n, endPiece (n + 1) = ∅ := by
      rw [← h3]
      ext q
      simp only [mem_iInter, mem_sInter, mem_ofPred_eq]
      constructor
      · rintro h _ ⟨n, hn, rfl⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact h m
      · exact fun h n => h _ ⟨n + 1, by omega, rfl⟩
    refine ⟨fun n => h2 (n + 1), fun n => (h1 (n + 1) (by omega)).2.2, e, ?_⟩
    rw [e, span_empty]
    exact bot_ne_top

end Arche.Drills.Items.AlwaysABasis
