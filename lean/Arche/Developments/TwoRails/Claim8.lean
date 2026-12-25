import Arche.Lessons.First.G1Infinity.Dimension
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.infinity.height.two-rails`, stated in the problem
"One sum, counted twice".

The projective space of `K^(n+1)` is Mathlib's `ℙ K (Fin (n + 1) → K)`. The height of a vector is
its coordinate with the number 0. The proof counts twice, as the page does, and gets the formula for
all real `q` from the two counts at the prime numbers.
-/

namespace Arche.Developments.TwoRails.Claim8

open LinearAlgebra.Projectivization Arche.Lessons.First.G1Infinity.Dimension
open Filter Topology

section Count
variable (K : Type*) [Field K] (n : ℕ)

/-- The points of height 0: the flat of the vectors whose first coordinate is 0. -/
def atInfinity : Set (ℙ K (Fin (n + 1) → K)) :=
  projFlat (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin (n + 1) => K) 0))

/-- The linear map `(x_1, ..., x_n) ↦ (0, x_1, ..., x_n)`. -/
def zeroCons : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem zeroCons_injective : Function.Injective (zeroCons K n) :=
  fun x y h => (Fin.cons_injective2 (α := fun _ => K) (show Fin.cons 0 x = Fin.cons 0 y from h)).2

/-- The vector `(1, x_1, ..., x_n)` is not 0. -/
theorem oneCons_ne (x : Fin n → K) : (Fin.cons 1 x : Fin (n + 1) → K) ≠ 0 :=
  fun h => one_ne_zero (congrFun h 0)

/-- The point `[1 : x_1 : ... : x_n]`. -/
def finitePoint (x : Fin n → K) : ℙ K (Fin (n + 1) → K) :=
  Projectivization.mk K (Fin.cons 1 x) (oneCons_ne K n x)

variable {K n}

theorem mk_mem_atInfinity {w : Fin (n + 1) → K} (hw : w ≠ 0) :
    Projectivization.mk K w hw ∈ atInfinity K n ↔ w 0 = 0 := by
  rw [atInfinity, mk_mem hw]; simp

theorem finitePoint_injective : Function.Injective (finitePoint K n) := by
  intro x y h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have a1 : a = 1 := by simpa using congrFun ha 0
  subst a1
  rw [one_smul] at ha
  exact (Fin.cons_injective2 ha).2.symm

/-- The points of height different from 0 are the points `[1 : x_1 : ... : x_n]`. -/
theorem range_finitePoint : Set.range (finitePoint K n) = (atInfinity K n)ᶜ := by
  ext p
  induction p using Projectivization.ind with
  | h w hw =>
    rw [Set.mem_compl_iff, mk_mem_atInfinity]
    constructor
    · rintro ⟨x, h⟩ h0
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
      have := congrFun ha 0
      simp [h0] at this
    · intro h0
      refine ⟨fun i => (w 0)⁻¹ * w i.succ, (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
        ⟨(w 0)⁻¹, ?_⟩⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [h0]

/-- The points of height 0 are the points `[0 : x_1 : ... : x_n]`. -/
theorem range_map : Set.range (Projectivization.map (zeroCons K n) (zeroCons_injective K n)) =
    atInfinity K n := by
  ext p
  induction p using Projectivization.ind with
  | h w hw =>
    rw [mk_mem_atInfinity]
    constructor
    · rintro ⟨q, h⟩
      induction q using Projectivization.ind with
      | h x hx =>
        rw [Projectivization.map_mk] at h
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h.symm
        simpa [zeroCons] using (congrFun ha 0).symm
    · intro h0
      have e : zeroCons K n (fun i => w i.succ) = w := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [zeroCons, h0]
      refine ⟨Projectivization.mk K (fun i => w i.succ) fun h => hw ?_, ?_⟩
      · rw [← e, h, map_zero]
      · rw [Projectivization.map_mk]; congr 1

theorem card_finite : Nat.card ↥(atInfinity K n)ᶜ = Nat.card K ^ n := by
  rw [← range_finitePoint, Nat.card_range_of_injective finitePoint_injective, Nat.card_fun]
  simp

theorem card_atInfinity : Nat.card (atInfinity K n) = Nat.card (ℙ K (Fin n → K)) := by
  rw [← range_map, Nat.card_range_of_injective (Projectivization.map_injective _ _)]

/-- The first count: every point is given by `q - 1` of the `q^(n+1) - 1` vectors. -/
theorem first_count :
    Nat.card (ℙ K (Fin (n + 1) → K)) * (Nat.card K - 1) = Nat.card K ^ (n + 1) - 1 := by
  rw [← Projectivization.card, Nat.card_fun]; simp

/-- The second count, by induction along the points of height 0. -/
theorem second_count [Finite K] (n : ℕ) :
    Nat.card (ℙ K (Fin n → K)) = ∑ i ∈ Finset.range n, Nat.card K ^ i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have a := (Nat.card_congr (Equiv.Set.sumCompl (atInfinity K n))).symm.trans Nat.card_sum
    rw [card_atInfinity, card_finite, ih] at a
    rw [Finset.sum_range_succ]
    exact a

end Count

/-- Two real polynomials that agree at all prime numbers are equal. -/
theorem poly_eq (f g : Polynomial ℝ) (h : ∀ q : ℕ, q.Prime → f.eval (q : ℝ) = g.eval (q : ℝ)) :
    f = g := by
  refine Polynomial.eq_of_infinite_eval_eq f g
    ((Nat.infinite_setOfPred_prime.image Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- The two counts give the formula at the prime numbers, and so for all real numbers. -/
theorem formula (n : ℕ) (q : ℝ) :
    (q - 1) * ∑ i ∈ Finset.range (n + 1), q ^ i = q ^ (n + 1) - 1 := by
  have key : (Polynomial.X - 1) * ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i =
      (Polynomial.X ^ (n + 1) - 1 : Polynomial ℝ) := by
    refine poly_eq _ _ fun p hp => ?_
    have : Fact p.Prime := ⟨hp⟩
    have a := first_count (K := ZMod p) (n := n)
    rw [second_count, Nat.card_zmod] at a
    have b := congrArg (Nat.cast : ℕ → ℝ) a
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)] at b
    push_cast at b
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_pow]
    rw [mul_comm]; exact b
  simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval q) key

theorem quotient (n : ℕ) {q : ℝ} (h : q ≠ 1) :
    ∑ i ∈ Finset.range (n + 1), q ^ i = (q ^ (n + 1) - 1) / (q - 1) := by
  rw [eq_div_iff (sub_ne_zero.2 h), mul_comm, formula]

/-- The claim `m8`. The sum `1 + q + ... + q^n` is `∑ i ∈ range (n + 1), q ^ i`. -/
theorem certificate :
    (∀ (K : Type*) [Field K] [Finite K] (n : ℕ),
      -- the first count, without and with a fraction
      Nat.card (ℙ K (Fin (n + 1) → K)) * (Nat.card K - 1) = Nat.card K ^ (n + 1) - 1 ∧
      (Nat.card (ℙ K (Fin (n + 1) → K)) : ℝ) =
        ((Nat.card K : ℝ) ^ (n + 1) - 1) / ((Nat.card K : ℝ) - 1) ∧
      -- `atInfinity` consists of the points of height 0
      (∀ (w : Fin (n + 1) → K) (hw : w ≠ 0),
        Projectivization.mk K w hw ∈ atInfinity K n ↔ w 0 = 0) ∧
      -- each point of another height is given by exactly one vector `(1, x_1, ..., x_n)`, and
      -- there are `q^n` such points
      (∀ p : ℙ K (Fin (n + 1) → K), p ∉ atInfinity K n ↔ ∃! x, finitePoint K n x = p) ∧
      Nat.card ↥(atInfinity K n)ᶜ = Nat.card K ^ n ∧
      -- `[x_1 : ... : x_n] ↦ [0 : x_1 : ... : x_n]` is a bijection from the projective space of
      -- `K^n` onto the points of height 0
      (Function.Injective (Projectivization.map (zeroCons K n) (zeroCons_injective K n)) ∧
        Set.range (Projectivization.map (zeroCons K n) (zeroCons_injective K n)) =
          atInfinity K n) ∧
      -- the second count
      Nat.card (ℙ K (Fin (n + 1) → K)) = ∑ i ∈ Finset.range (n + 1), Nat.card K ^ i) ∧
    -- two real polynomials that agree at all prime numbers are equal
    (∀ f g : Polynomial ℝ, (∀ q : ℕ, q.Prime → f.eval (q : ℝ) = g.eval (q : ℝ)) → f = g) ∧
    -- the formula for all real numbers
    (∀ (n : ℕ) (q : ℝ), (q - 1) * ∑ i ∈ Finset.range (n + 1), q ^ i = q ^ (n + 1) - 1) ∧
    (∀ (n : ℕ) (q : ℝ), q ≠ 1 →
      ∑ i ∈ Finset.range (n + 1), q ^ i = (q ^ (n + 1) - 1) / (q - 1)) ∧
    -- for `q = 1` the sum is `n + 1`, and this is the limit of the quotient
    (∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i = n + 1) ∧
    ∀ n : ℕ, Tendsto (fun q : ℝ => (q ^ (n + 1) - 1) / (q - 1)) (𝓝[≠] 1) (𝓝 (n + 1)) := by
  refine ⟨fun K _ _ n => ⟨first_count, ?_, fun _ => mk_mem_atInfinity, fun p => ?_, card_finite,
    ⟨Projectivization.map_injective _ _, range_map⟩, second_count _⟩, poly_eq, formula,
    fun n q => quotient n, fun n => by simp, fun n => ?_⟩
  · have h : (Nat.card K : ℝ) ≠ 1 := by exact_mod_cast (Finite.one_lt_card (α := K)).ne'
    rw [second_count, ← quotient n h]; push_cast; rfl
  · rw [← Set.mem_compl_iff, ← range_finitePoint]
    exact ⟨fun ⟨x, h⟩ => ⟨x, h, fun y k => finitePoint_injective (k.trans h.symm)⟩,
      fun h => h.exists⟩
  · have c : Continuous fun q : ℝ => ∑ i ∈ Finset.range (n + 1), q ^ i := by fun_prop
    have t := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact quotient n hq

end Arche.Developments.TwoRails.Claim8
