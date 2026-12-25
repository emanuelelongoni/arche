import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.spaces.quotient.make-it-zero`:
the cube seen along its diagonal.

`diagonal.mkQ v` is the coset `v + W`, as an element of the quotient space.
-/

/-- The line `W` of all multiples of `(1, 1, 1)` in space. -/
def diagonal : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![1, 1, 1]}

/-- The eight corners of the cube: the points all of whose coordinates are 0 or 1. -/
def corners : Set (Fin 3 → ℝ) := {v | ∀ i, v i = 0 ∨ v i = 1}

/-- The corner with the coordinate 1 where `b` is true and 0 where `b` is false. -/
def corner (b : Fin 3 → Bool) : Fin 3 → ℝ := fun i => ((if b i then 1 else 0 : ℤ) : ℝ)

theorem mem_diagonal {v : Fin 3 → ℝ} : v ∈ diagonal ↔ ∃ t : ℝ, v = t • ![1, 1, 1] := by
  simp only [diagonal, Submodule.mem_span_singleton, eq_comm]

/-- Two points have the same coset exactly when they differ by a multiple of `(1, 1, 1)`. -/
theorem mk_eq_iff (u v : Fin 3 → ℝ) :
    diagonal.mkQ u = diagonal.mkQ v ↔ ∃ t : ℝ, u - v = t • ![1, 1, 1] := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_diagonal]

theorem corner_injective : Function.Injective corner := by
  intro b b' h
  have h' : ∀ i, (if b i then 1 else 0 : ℤ) = if b' i then 1 else 0 := fun i => by
    have hi := congrFun h i
    simp only [corner] at hi
    exact_mod_cast hi
  funext i
  have := h' i
  cases hb : b i <;> cases hb' : b' i <;> simp_all

theorem range_corner : Set.range corner = corners := by
  ext v
  constructor
  · rintro ⟨b, rfl⟩ i
    cases hb : b i <;> simp [corner, hb]
  · intro h
    refine ⟨fun i => decide (v i = 1), funext fun i => ?_⟩
    rcases h i with h | h <;> simp [corner, h]

/-- Two different corners have the same coset only if they are `(0, 0, 0)` and `(1, 1, 1)`. -/
theorem corner_coset {b b' : Fin 3 → Bool}
    (h : diagonal.mkQ (corner b) = diagonal.mkQ (corner b')) :
    b = b' ∨ (b = (fun _ => false) ∧ b' = fun _ => true) ∨
      (b = (fun _ => true) ∧ b' = fun _ => false) := by
  obtain ⟨t, ht⟩ := (mk_eq_iff _ _).1 h
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  have h2 := congrFun ht 2
  simp only [corner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one]
    at h0 h1 h2
  have h01 : (if b 0 then 1 else 0 : ℤ) - (if b' 0 then 1 else 0) =
      (if b 1 then 1 else 0) - (if b' 1 then 1 else 0) := by exact_mod_cast h0.trans h1.symm
  have h02 : (if b 0 then 1 else 0 : ℤ) - (if b' 0 then 1 else 0) =
      (if b 2 then 1 else 0) - (if b' 2 then 1 else 0) := by exact_mod_cast h0.trans h2.symm
  have key : ∀ p q r p' q' r' : Bool,
      (if p then 1 else 0 : ℤ) - (if p' then 1 else 0) =
        (if q then 1 else 0) - (if q' then 1 else 0) →
      (if p then 1 else 0 : ℤ) - (if p' then 1 else 0) =
        (if r then 1 else 0) - (if r' then 1 else 0) →
      (p = p' ∧ q = q' ∧ r = r') ∨
        ((p = false ∧ q = false ∧ r = false) ∧ p' = true ∧ q' = true ∧ r' = true) ∨
        ((p = true ∧ q = true ∧ r = true) ∧ p' = false ∧ q' = false ∧ r' = false) := by decide
  simpa [funext_iff, Fin.forall_fin_succ] using key _ _ _ _ _ _ h01 h02

theorem corner_false : corner (fun _ => false) = ![0, 0, 0] := by
  ext i; fin_cases i <;> simp [corner]

theorem corner_true : corner (fun _ => true) = ![1, 1, 1] := by
  ext i; fin_cases i <;> simp [corner]

theorem coset_zero_eq : diagonal.mkQ ![0, 0, 0] = diagonal.mkQ ![1, 1, 1] := by
  refine (mk_eq_iff _ _).2 ⟨-1, ?_⟩
  ext i; fin_cases i <;> simp

theorem card_cosets : (diagonal.mkQ '' corners).ncard = 7 := by
  classical
  have h : diagonal.mkQ '' corners =
      (fun b => diagonal.mkQ (corner b)) ''
        ((Finset.univ.erase fun _ => true : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by
    rw [← range_corner]
    ext c
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      by_cases hb : b = fun _ => true
      · refine ⟨fun _ => false, ?_, ?_⟩
        · simp [funext_iff]
        · change diagonal.mkQ (corner _) = _
          rw [hb, corner_true, corner_false, coset_zero_eq]
      · exact ⟨b, by simpa using hb, rfl⟩
    · rintro ⟨b, -, rfl⟩
      exact ⟨_, ⟨b, rfl⟩, rfl⟩
  rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  · decide
  · intro b hb b' hb' hbb
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_singleton_iff] at hb hb'
    rcases corner_coset hbb with h | h | h
    · exact h
    · exact absurd h.2 hb'
    · exact absurd h.1 hb

/-- The claim `m1`. -/
theorem certificate :
    -- two points have the same coset exactly when they differ by a multiple of `(1, 1, 1)`
    (∀ u v, diagonal.mkQ u = diagonal.mkQ v ↔ ∃ t : ℝ, u - v = t • ![1, 1, 1]) ∧
    -- there are eight corners, and they lie in exactly seven cosets
    corners.ncard = 8 ∧ (diagonal.mkQ '' corners).ncard = 7 ∧
    -- `(0, 0, 0)` and `(1, 1, 1)` are in the same coset
    diagonal.mkQ ![0, 0, 0] = diagonal.mkQ ![1, 1, 1] ∧
    -- any other two different corners are in different cosets
    (∀ u ∈ corners, ∀ v ∈ corners, u ≠ v → diagonal.mkQ u = diagonal.mkQ v →
      (u = ![0, 0, 0] ∧ v = ![1, 1, 1]) ∨ (u = ![1, 1, 1] ∧ v = ![0, 0, 0])) ∧
    -- the cosets of the three unit vectors add up to zero
    diagonal.mkQ ![1, 0, 0] + diagonal.mkQ ![0, 1, 0] + diagonal.mkQ ![0, 0, 1] = 0 := by
  refine ⟨mk_eq_iff, ?_, card_cosets, coset_zero_eq, ?_, ?_⟩
  · rw [← range_corner, ← Set.image_univ, Set.ncard_image_of_injective _ corner_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card]
    decide
  · rw [← range_corner]
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne h
    rcases corner_coset h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (congrArg corner h) hne
    · exact Or.inl ⟨corner_false, corner_true⟩
    · exact Or.inr ⟨corner_true, corner_false⟩
  · rw [← map_add, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_diagonal]
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp

end Arche.Developments.MakeItZero.Claim1
