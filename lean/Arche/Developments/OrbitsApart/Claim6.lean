import Arche.Developments.OrbitsApart.Claim5
import Arche.Lessons.First.W4Topology.Signs
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.OrbitsApart.Claim6

/-!
Certificate for the claim `m6` of `dev.top.built.orbit-space.when-orbits-stay-apart`: the three
problems. For the first, `Signs.S` is the space of the orbits of the positive real numbers on the
line, and `Signs.m`, `Signs.o`, `Signs.p` are the orbits of -1, 0 and 1.
-/

open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.OrbitSpaces
open Arche.Developments.OrbitsApart.Claim2
open Arche.Developments.OrbitsApart.Claim5

/-! ### Steps of one and steps of the square root of two -/

/-- The group of all numbers `m + n√2` with integers `m` and `n`. -/
noncomputable def steps : AddSubgroup ℝ := AddSubgroup.closure {√2, 1}

theorem mem_steps (x : ℝ) : x ∈ steps ↔ ∃ m n : ℤ, x = m + n * √2 := by
  rw [steps, AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨n, m, h⟩
    exact ⟨m, n, by rw [← h]; simp [add_comm]⟩
  · rintro ⟨m, n, h⟩
    exact ⟨n, m, by rw [h]; simp [add_comm]⟩

theorem dense_steps : Dense (steps : Set ℝ) :=
  dense_addSubgroupClosure_pair_iff.2 (by rw [div_one]; exact irrational_sqrt_two)

/-- A function that repeats after 1 and after `√2` does not change under the group. -/
theorem repeats {f : ℝ → ℝ} (h1 : ∀ x, f (x + 1) = f x) (h2 : ∀ x, f (x + √2) = f x) :
    ∀ h ∈ steps, ∀ x, f (x + h) = f x := by
  intro h hh
  induction hh using AddSubgroup.closure_induction with
  | mem y hy => rcases hy with rfl | rfl <;> assumption
  | zero => simp
  | add a b _ _ ha hb => intro x; rw [← add_assoc, hb, ha]
  | neg a _ ha => intro x; rw [← ha (x + -a), neg_add_cancel_right]

/-! ### Half a turn -/

/-- Half a turn of the plane: `(x, y)` goes to `(-x, -y)`. -/
def halfTurn : Equiv.Perm (ℝ × ℝ) := Equiv.neg (ℝ × ℝ)

/-- The square of `x + iy`. -/
noncomputable def square (p : ℝ × ℝ) : ℂ := (p.1 + p.2 * Complex.I) ^ 2

theorem isClosedMap_sq : IsClosedMap fun z : ℂ => z ^ 2 := by
  have h : Filter.Tendsto (fun z : ℂ => z ^ 2) (Filter.cocompact ℂ) (Filter.cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_pow]
    exact (Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_pow 2, h⟩).isClosedMap

theorem isQuotientMap_sq : IsQuotientMap fun z : ℂ => z ^ 2 :=
  isClosedMap_sq.isQuotientMap (continuous_pow 2) fun w =>
    IsAlgClosed.exists_pow_nat_eq w two_pos

theorem isQuotientMap_square : IsQuotientMap square := by
  have := isQuotientMap_sq.comp Complex.equivRealProdCLM.symm.toHomeomorph.isQuotientMap
  convert this using 1
  funext p
  simp [square, Complex.equivRealProdCLM_symm_apply]

theorem square_iff (p r : ℝ × ℝ) :
    q (Two halfTurn) p = q (Two halfTurn) r ↔ square p = square r := by
  rw [two_iff (σ := halfTurn) (fun x => neg_neg x), square, square, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [Complex.ext_iff, Prod.ext_iff, halfTurn, Equiv.neg_apply]
  simp
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨by linarith, by linarith⟩

/-- The claim `m6`. -/
theorem certificate :
    -- (1) the orbits of the positive real numbers on the line
    ((∀ x y : ℝ, Signs.q x = Signs.q y ↔ ∃ g : ℝ, 0 < g ∧ g * y = x) ∧
      -- there are three: the negative numbers, 0 alone, the positive numbers
      (∀ s, s = Signs.m ∨ s = Signs.o ∨ s = Signs.p) ∧
      Signs.m ≠ Signs.o ∧ Signs.p ≠ Signs.o ∧ Signs.m ≠ Signs.p ∧
      Signs.q ⁻¹' {Signs.m} = Iio 0 ∧ Signs.q ⁻¹' {Signs.o} = {0} ∧
      Signs.q ⁻¹' {Signs.p} = Ioi 0 ∧
      -- the open sets
      (∀ U : Set Signs.S, IsOpen U ↔ IsOpen (Signs.q ⁻¹' U)) ∧
      (∀ U : Set Signs.S, IsOpen U ↔
        U = ∅ ∨ U = {Signs.m} ∨ U = {Signs.p} ∨ U = {Signs.m, Signs.p} ∨ U = univ) ∧
      -- the arrows between different orbits are those that begin at `o`
      (∀ a b : Signs.S, a ≠ b →
        ((∀ U : Set Signs.S, IsOpen U → a ∈ U → b ∈ U) ↔ a = Signs.o)) ∧
      -- the continuous functions that do not change are the constant functions
      ∀ f : ℝ → ℝ, (Continuous f ∧ ∀ g > 0, ∀ x, f (g * x) = f x) ↔ ∃ c, ∀ x, f x = c) ∧
    -- (2) the shifts by the numbers `m + n√2`
    ((∀ x : ℝ, x ∈ steps ↔ ∃ m n : ℤ, x = m + n * √2) ∧
      (∀ x y : ℝ, q (Shifts steps) x = q (Shifts steps) y ↔ ∃ h ∈ steps, y = x + h) ∧
      -- every open interval contains one of them
      (∀ a b : ℝ, a < b → ∃ m n : ℤ, a < m + n * √2 ∧ m + n * √2 < b) ∧
      -- the space of orbits has only two open sets
      (∀ V : Set (Orbits (Shifts steps) ℝ), IsOpen V ↔ V = ∅ ∨ V = univ) ∧
      -- a continuous function that repeats after 1 and after `√2` is constant
      ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (x + 1) = f x) → (∀ x, f (x + √2) = f x) →
        ∃ c, ∀ x, f x = c) ∧
    -- (3) half a turn: a group of two elements, whose orbits are the sets of `(x, y)` and `(-x, -y)`
    (Nat.card (Two halfTurn) = 2 ∧
      (∀ x y u v : ℝ, q (Two halfTurn) (x, y) = q (Two halfTurn) (u, v) ↔
        (u, v) = (x, y) ∨ (u, v) = (-x, -y)) ∧
      -- `z ↦ z²` carries closed sets to closed sets
      IsClosedMap (fun z : ℂ => z ^ 2) ∧
      -- the space of orbits is homeomorphic to the plane by `z ↦ z²` with `z = x + iy`
      ∃ e : Orbits (Two halfTurn) (ℝ × ℝ) ≃ₜ ℂ,
        ∀ x y : ℝ, e (q (Two halfTurn) (x, y)) = (x + y * Complex.I) ^ 2) := by
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, ⟨-, -, -, s10⟩, -, s11⟩ := Signs.signs
  refine ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, fun _ => Iff.rfl, s9, fun a b hab => ?_, s11⟩,
    ⟨mem_steps, shifts_iff steps, fun a b hab => ?_, only_two steps dense_steps,
      fun f hf h1 h2 => ⟨f 0, constant steps dense_steps hf (repeats h1 h2)⟩⟩,
    ?_, fun x y u v => two_iff (σ := halfTurn) (fun x => neg_neg x) _ _, isClosedMap_sq, ?_⟩
  · refine (s10 a b).trans ⟨fun h => ?_, fun h => .inr ⟨h, ?_⟩⟩
    · exact h.elim (fun h => absurd h hab) And.left
    · rcases s2 b with k | k | k
      · exact .inl k
      · exact absurd (h.trans k.symm) hab
      · exact .inr k
  · obtain ⟨h, hh, h1, h2⟩ := dense_steps.exists_between hab
    obtain ⟨m, n, rfl⟩ := (mem_steps h).1 hh
    exact ⟨m, n, h1, h2⟩
  · rw [Nat.card_zpowers]
    refine orderOf_eq_prime (Equiv.ext fun x => neg_neg x) fun h => ?_
    have : (-1 : ℝ) = 1 := congrArg (fun s : Equiv.Perm (ℝ × ℝ) => (s (1, 0)).1) h
    norm_num at this
  · obtain ⟨e, he⟩ := exists_homeomorph (Two halfTurn) isQuotientMap_square square_iff
    exact ⟨e, fun x y => he (x, y)⟩

end Arche.Developments.OrbitsApart.Claim6
