import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.EquationsOfASubspace.Claim1

open Module

/-!
Certificate for the claim `m1` of `dev.lin.dual.annihilator.equations-of-a-subspace`, stated in
the opening.

A vector of `ℝ³` is a function `Fin 3 → ℝ`, and an equation `a x + b y + c z = 0` is given by the
triple `(a, b, c)` of its coefficients.
-/

/-- The equation with the coefficients `e` holds at the vector `v`. -/
def Holds (e v : Fin 3 → ℝ) : Prop := e 0 * v 0 + e 1 * v 1 + e 2 * v 2 = 0

/-- The coefficients of the equations that hold at every vector of the set `X`. -/
def equationsOf (X : Set (Fin 3 → ℝ)) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {e | ∀ v ∈ X, Holds e v}
  zero_mem' := fun v _ => by simp [Holds]
  add_mem' := fun {d e} hd he v hv => by
    have h1 := hd v hv
    have h2 := he v hv
    simp only [Holds, Pi.add_apply] at *
    linear_combination h1 + h2
  smul_mem' := fun r e he v hv => by
    have h1 := he v hv
    simp only [Holds, Pi.smul_apply, smul_eq_mul] at *
    linear_combination r * h1

/-- The equations at `(1,1,0)` and `(0,1,1)` are the multiples of `x - y + z = 0`. -/
theorem both_iff (a b c : ℝ) :
    (Holds ![a, b, c] ![1, 1, 0] ∧ Holds ![a, b, c] ![0, 1, 1]) ↔
      ∃ t : ℝ, ![a, b, c] = t • ![1, -1, 1] := by
  simp only [Holds, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨a, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linear_combination h1
    · simp
      linear_combination h2 - h1
  · rintro ⟨t, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    constructor <;> rw [h0, h1, h2] <;> ring

/-- The equations that hold at `(1,1,0)` form a space of dimension 2. -/
theorem finrank_one : finrank ℝ (equationsOf {![1, 1, 0]}) = 2 := by
  have key : ∀ e : Fin 3 → ℝ, e ∈ equationsOf {![1, 1, 0]} ↔ e 0 + e 1 = 0 := by
    intro e
    change (∀ v ∈ ({![1, 1, 0]} : Set (Fin 3 → ℝ)), Holds e v) ↔ _
    simp [Holds]
  let φ : equationsOf {![1, 1, 0]} ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun e => ![e.1 0, e.1 2]
      map_add' := fun d e => by ext i; fin_cases i <;> simp
      map_smul' := fun r e => by ext i; fin_cases i <;> simp
      invFun := fun p => ⟨![p 0, -p 0, p 1], (key _).2 (by simp)⟩
      left_inv := fun e => by
        have h := (key _).1 e.2
        apply Subtype.ext
        ext i
        fin_cases i
        · simp
        · simp
          linear_combination -h
        · simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }
  rw [φ.finrank_eq]
  simp

/-- At three independent vectors only the equation `0 = 0` holds. -/
theorem three_independent (v : Fin 3 → Fin 3 → ℝ) (hv : LinearIndependent ℝ v) :
    equationsOf (Set.range v) = ⊥ := by
  rw [eq_bot_iff]
  intro e he
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simp)
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    e 0 • LinearMap.proj 0 + e 1 • LinearMap.proj 1 + e 2 • LinearMap.proj 2
  have hf : f = 0 := by
    refine LinearMap.ext_on_range hspan (fun i => ?_)
    have h := he (v i) ⟨i, rfl⟩
    simpa [f, Holds] using h
  rw [Submodule.mem_bot]
  ext i
  have h := LinearMap.congr_fun hf (Pi.single i 1)
  fin_cases i <;> simpa [f] using h

/-- A vector that satisfies every functional which is 0 at `u` and at `w` is a combination of `u`
and `w`, in a space of any dimension over any field. -/
theorem no_stranger {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (u w v : V)
    (h : ∀ f : V →ₗ[K] K, f u = 0 → f w = 0 → f v = 0) : ∃ a b : K, v = a • u + b • w := by
  have hv : v ∈ (Submodule.span K {u, w} : Subspace K V) := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := Submodule.span K {u, w}),
      Submodule.mem_dualCoannihilator]
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    exact h f (hf u (Submodule.subset_span (by simp))) (hf w (Submodule.subset_span (by simp)))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hv
  exact ⟨a, b, hab.symm⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the equation holds at `(1,1,0)` and at `(0,1,1)` iff it is a multiple of `x - y + z = 0`
    (∀ a b c : ℝ, (Holds ![a, b, c] ![1, 1, 0] ∧ Holds ![a, b, c] ![0, 1, 1]) ↔
      ∃ t : ℝ, ![a, b, c] = t • ![1, -1, 1]) ∧
    -- the equations that hold at `(1,1,0)` form a space of dimension 2
    finrank ℝ (equationsOf {![1, 1, 0]}) = 2 ∧
    -- three independent vectors leave only 0
    (∀ v : Fin 3 → Fin 3 → ℝ, LinearIndependent ℝ v → equationsOf (Set.range v) = ⊥) ∧
    -- two vectors in a space of dimension 5: whoever satisfies all their equations is a combination
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V], finrank K V = 5 →
      ∀ u w v : V, (∀ f : V →ₗ[K] K, f u = 0 → f w = 0 → f v = 0) →
        ∃ a b : K, v = a • u + b • w) :=
  ⟨both_iff, finrank_one, three_independent, fun _ _ _ _ _ _ u w v h => no_stranger u w v h⟩

end Arche.Developments.EquationsOfASubspace.Claim1
