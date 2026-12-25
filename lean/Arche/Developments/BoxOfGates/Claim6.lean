import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Arche.Lessons.First.W2Laws.Clone

set_option autoImplicit false

namespace Arche.Developments.BoxOfGates.Claim6
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone

/-!
Certificate for the claim `m6` of `dev.alg.laws.boolean-operations.box-of-gates`, stated in the problem
"A gate from geometry".

`{0,1}` with the addition modulo `2` is `ZMod 2`, the field with two elements, and `{0,1}ⁿ` is
`Fin n → ZMod 2`.
-/

/-- One symbol with three places. -/
def sig : Signature := ⟨Unit, fun _ => 3⟩

/-- `{0,1}` with the one operation `g(x, y, z) = x + y + z`. -/
def gate : Alg sig := ⟨ZMod 2, fun _ (a : Fin 3 → ZMod 2) => a 0 + a 1 + a 2⟩

/-- The term operations with `n` places for `g`. -/
abbrev machines (n : ℕ) : Set (Op (ZMod 2) n) := termOps gate n

/-- With any three elements, equal or not, the set contains their sum. -/
def Closed {M : Type*} [AddCommMonoid M] (U : Set M) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a + b + c ∈ U

/-- As in the solution: a closed set contains all sums of an odd number of its elements, since
`x₁ + x₂ + x₃ + x₄ + x₅ = g(g(x₁, x₂, x₃), x₄, x₅)` and so on. -/
theorem Closed.odd_sum {M ι : Type*} [AddCommMonoid M] {U : Set M} (hU : Closed U) (p : ι → M) :
    ∀ (k : ℕ) (S : Finset ι), S.card = 2 * k + 1 → (∀ i ∈ S, p i ∈ U) → ∑ i ∈ S, p i ∈ U := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS h
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    simpa using h
  | succ k ih =>
    intro S hS h
    obtain ⟨i, T, hi, rfl, hT⟩ := Finset.card_eq_succ.1 (show S.card = (2 * k + 1 + 1) + 1 by omega)
    obtain ⟨j, R, hj, rfl, hR⟩ := Finset.card_eq_succ.1 hT
    rw [Finset.sum_insert hi, Finset.sum_insert hj, ← add_assoc]
    exact hU _ (h i (by simp)) _ (h j (by simp)) _ (ih R hR fun l hl => h l (by simp [hl]))

theorem two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- A sum with coefficients in `{0,1}` is the sum over the places with the coefficient `1`, and there is
an odd number of these exactly if the coefficients add up to `1`. -/
theorem coefficients {n m : ℕ} (l : Fin m → ZMod 2) (p : Fin m → Fin n → ZMod 2) :
    ∑ i, l i • p i = ∑ i with l i = 1, p i ∧
      (∑ i, l i = 1 ↔ Odd (Finset.univ.filter fun i => l i = 1).card) := by
  constructor
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases two_cases (l i) with h | h <;> simp [h]
  · have : ∑ i, l i = ((Finset.univ.filter fun i => l i = 1).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases two_cases (l i) with h | h <;> simp [h]
    rw [this, ZMod.natCast_eq_one_iff_odd]

/-- `x + x = 0` for the points of `{0,1}ⁿ`. -/
theorem add_self {n : ℕ} (a : Fin n → ZMod 2) : a + a = 0 := funext fun i => CharTwo.add_self_eq_zero (a i)

/-- The closed sets are those that contain all affine combinations of their points. -/
theorem closed_iff {n : ℕ} (U : Set (Fin n → ZMod 2)) :
    Closed U ↔ ∀ (m : ℕ) (l : Fin m → ZMod 2) (p : Fin m → Fin n → ZMod 2),
      (∀ i, p i ∈ U) → ∑ i, l i = 1 → ∑ i, l i • p i ∈ U := by
  constructor
  · intro hU m l p hp hl
    obtain ⟨e, h⟩ := coefficients l p
    obtain ⟨k, hk⟩ := h.1 hl
    rw [e]
    exact hU.odd_sum p k _ hk fun i _ => hp i
  · intro h a ha b hb c hc
    have := h 3 ![1, 1, 1] ![a, b, c] (by simp [Fin.forall_fin_succ, ha, hb, hc]) (by decide)
    simpa [Fin.sum_univ_three] using this

/-- The sums of an odd number of different variables. -/
def oddSums (n : ℕ) : Set (Op (ZMod 2) n) :=
  {f | ∃ S : Finset (Fin n), Odd S.card ∧ f = fun x => ∑ i ∈ S, x i}

/-- Put together, three sums with an odd number of variables give one: a variable stays if it occurs an
odd number of times. The coefficients of the three are added. -/
theorem oddSums_iff {n : ℕ} (f : Op (ZMod 2) n) :
    f ∈ oddSums n ↔ ∃ l : Fin n → ZMod 2, ∑ i, l i = 1 ∧ f = fun x => ∑ i, l i * x i := by
  have key : ∀ (l : Fin n → ZMod 2) (x : Fin n → ZMod 2),
      ∑ i, l i * x i = ∑ i with l i = 1, x i := fun l x => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases two_cases (l i) with h | h <;> simp [h]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have e : (Finset.univ.filter fun i => (if i ∈ S then 1 else 0 : ZMod 2) = 1) = S := by
      ext i; by_cases h : i ∈ S <;> simp [h]
    refine ⟨fun i => if i ∈ S then 1 else 0, ?_, funext fun x => ?_⟩
    · rw [(coefficients (n := 0) _ fun _ => 0).2, e]
      exact hS
    · rw [key, e]
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, (coefficients (n := 0) l fun _ => 0).2.1 hl, funext (key l)⟩

theorem oddSums_closed (n : ℕ) : Closed (oddSums n) := by
  intro f hf g hg h hh
  rw [oddSums_iff] at *
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  obtain ⟨c, hc, rfl⟩ := hh
  refine ⟨a + b + c, ?_, funext fun x => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb, hc]
    decide
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem machines_closed (n : ℕ) : Closed (M := Op (ZMod 2) n) (machines n) := by
  rintro _ ⟨hn, t, rfl⟩ _ ⟨-, u, rfl⟩ _ ⟨-, v, rfl⟩
  exact ⟨hn, .app () (![t, u, v] : Fin 3 → _), rfl⟩

/-- The term operations are the sums of an odd number of variables. -/
theorem machines_eq (n : ℕ) : machines n = oddSums n := by
  apply Set.Subset.antisymm
  · rintro _ ⟨-, t, rfl⟩
    induction t with
    | var i =>
      exact ⟨{i}, by simp, funext fun x : Fin n → ZMod 2 => (Finset.sum_singleton x i).symm⟩
    | app c t ih =>
      exact oddSums_closed n _ (ih (0 : Fin 3)) _ (ih (1 : Fin 3)) _ (ih (2 : Fin 3))
  · rintro _ ⟨S, ⟨k, hk⟩, rfl⟩
    have h := (machines_closed n).odd_sum (fun i : Fin n => (fun x => x i : Op (ZMod 2) n)) k S hk
      fun i _ => (isClone_termOps gate).proj_mem n i
    convert h using 1
    funext x
    exact (Finset.sum_apply x S fun i : Fin n => (fun x => x i : Op (ZMod 2) n)).symm

/-- The sum of three different points is none of them. -/
theorem fourth_ne {n : ℕ} {a b c : Fin n → ZMod 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a + b + c ≠ a ∧ a + b + c ≠ b ∧ a + b + c ≠ c := by
  have eq_of : ∀ {x y : Fin n → ZMod 2}, x + y = 0 → x = y := fun {x y} h => by
    rw [← add_zero x, ← add_self y, ← add_assoc, h, zero_add]
  refine ⟨fun h => hbc (eq_of ?_), fun h => hac (eq_of ?_), fun h => hab (eq_of ?_)⟩
  · rwa [add_assoc, add_eq_left] at h
  · rwa [add_right_comm, add_eq_right] at h
  · rwa [add_eq_right] at h

theorem card_plane {n : ℕ} {a b c : Fin n → ZMod 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c, a + b + c} : Set (Fin n → ZMod 2)).ncard = 4 := by
  obtain ⟨h1, h2, h3⟩ := fourth_ne hab hac hbc
  rw [Set.ncard_eq_succ]
  refine ⟨a, {b, c, a + b + c}, by simp [hab, hac, h1.symm], rfl, ?_⟩
  rw [Set.ncard_eq_three]
  exact ⟨b, c, a + b + c, hbc, h2.symm, h3.symm, rfl⟩

/-- `{a, b, c, a + b + c}` is closed: of each of the four points only the parity of its number counts. -/
theorem plane_closed {n : ℕ} (a b c : Fin n → ZMod 2) :
    Closed ({a, b, c, a + b + c} : Set (Fin n → ZMod 2)) := by
  -- the four points are `r a + s b + t c` with `r + s + t = 1`
  have key : ∀ x, x ∈ ({a, b, c, a + b + c} : Set (Fin n → ZMod 2)) ↔
      ∃ r s t : ZMod 2, r + s + t = 1 ∧ x = r • a + s • b + t • c := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by decide, by simp⟩
      · exact ⟨0, 1, 0, by decide, by simp⟩
      · exact ⟨0, 0, 1, by decide, by simp⟩
      · exact ⟨1, 1, 1, by decide, by simp⟩
    · rintro ⟨r, s, t, h, rfl⟩
      rcases two_cases r with rfl | rfl <;> rcases two_cases s with rfl | rfl <;>
        rcases two_cases t with rfl | rfl <;> first | exact absurd h (by decide) | simp
  intro x hx y hy z hz
  rw [key] at *
  obtain ⟨r, s, t, h, rfl⟩ := hx
  obtain ⟨r', s', t', h', rfl⟩ := hy
  obtain ⟨r'', s'', t'', h'', rfl⟩ := hz
  refine ⟨r + r' + r'', s + s' + s'', t + t' + t'', ?_, ?_⟩
  · have e : r + r' + r'' + (s + s' + s'') + (t + t' + t'') =
        (r + s + t) + (r' + s' + t') + (r'' + s'' + t'') := by ring
    rw [e, h, h', h'']
    decide
  · simp only [add_smul]
    abel

/-- The claim `m6`. -/
theorem certificate :
    -- the term operations for `g` with `n ≥ 1` places are the sums of an odd number of variables
    (∀ n (f : Op (ZMod 2) n), f ∈ machines n ↔
      ∃ S : Finset (Fin n), Odd S.card ∧ f = fun x => ∑ i ∈ S, x i) ∧
    -- "and" and "not" are not among them
    ((fun x => x 0 * x 1 : Op (ZMod 2) 2) ∉ machines 2 ∧
      (fun x => 1 - x 0 : Op (ZMod 2) 1) ∉ machines 1) ∧
    ∀ (n : ℕ) (U : Set (Fin n → ZMod 2)),
      -- the closed sets with four elements
      (U.ncard = 4 → (Closed U ↔
        ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ U = {a, b, c, a + b + c})) ∧
      -- each such set has indeed four elements
      ((∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ U = {a, b, c, a + b + c}) → U.ncard = 4) ∧
      -- closed is the same as: contains all affine combinations of its points
      (U.Nonempty → (Closed U ↔
        ∀ (m : ℕ) (l : Fin m → ZMod 2) (p : Fin m → Fin n → ZMod 2),
          (∀ i, p i ∈ U) → ∑ i, l i = 1 → ∑ i, l i • p i ∈ U)) := by
  refine ⟨fun n f => by rw [machines_eq]; rfl, ⟨?_, ?_⟩, fun n U => ⟨fun h4 => ⟨fun hU => ?_, ?_⟩, ?_,
    fun _ => closed_iff U⟩⟩
  · rw [machines_eq]
    rintro ⟨S, hS, h⟩
    have h1 := congrFun h ![1, 0]
    have h2 := congrFun h ![0, 1]
    revert hS h1 h2
    clear h
    revert S
    decide
  · rw [machines_eq]
    rintro ⟨S, -, h⟩
    have := congrFun h fun _ => 0
    simp at this
  · -- three different points of `U`, and their sum is a fourth
    obtain ⟨V, hVU, hV⟩ := Set.exists_subset_card_eq (s := U) (n := 3) (by omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.1 hV
    have ha : a ∈ U := hVU (by simp)
    have hb : b ∈ U := hVU (by simp)
    have hc : c ∈ U := hVU (by simp)
    refine ⟨a, b, c, hab, hac, hbc, (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite U)).symm⟩
    · rintro _ (rfl | rfl | rfl | rfl)
      exacts [ha, hb, hc, hU _ ha _ hb _ hc]
    · rw [h4, card_plane hab hac hbc]
  · rintro ⟨a, b, c, -, -, -, rfl⟩
    exact plane_closed a b c
  · rintro ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact card_plane hab hac hbc

end Arche.Developments.BoxOfGates.Claim6
