import Arche.Lessons.MissingAlgebra.Parameters.NoFormula
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Two exchanges for each root sign (`fld.parameter.false-formula`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.FalseFormula

open Polynomial Set Topology unitInterval Loops NoFormula

/-- The coefficients of `x⁵ - 1`. -/
def unity : Fin 5 → ℂ := ![0, 0, 0, 0, -1]

/-- The root of unity `e^{2πi/5}`. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))

theorem ζ_prim : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

theorem unity_root (x : ℂ) : (gen unity).IsRoot x ↔ x ^ 5 = 1 := by
  rw [IsRoot.def, gen_eval, Fin.sum_univ_five]
  simp [unity, ← sub_eq_add_neg, sub_eq_zero]

theorem unity_mem : unity ∈ Base (1 : MvPolynomial (Fin 5) ℂ) := by
  refine ⟨by simp, (card_roots_iff _).2 ?_⟩
  have : gen unity = X ^ 5 - C 1 := by
    simp [gen, Fin.sum_univ_five, unity, sub_eq_add_neg]
  rw [this]
  exact separable_X_pow_sub_C _ (by norm_num) one_ne_zero

/-- The point `x⁵ - 1` of the space of coefficients. -/
def pt : Base (1 : MvPolynomial (Fin 5) ℂ) := ⟨unity, unity_mem⟩

/-- Let `x₁, x₂, x₃, x₄, x₅` be the fifth roots of unity `x, xζ, xζ², xζ³, xζ⁴`. There is a loop `α`
with `x₁ ↦ x₅ ↦ x₃ ↦ x₁`, and a loop `β` with `x₁ ↦ x₄ ↦ x₂ ↦ x₁`, `x₅ ↦ x₅`, and along
`αβᾱβ̄` the root `x₁` moves to `x₂`. -/
theorem two_loops {x : ℂ} (hx : x ^ 5 = 1) : ∃ α β : Path pt pt,
    (Moves α x (x * ζ ^ 4) ∧ Moves α (x * ζ ^ 4) (x * ζ ^ 2) ∧ Moves α (x * ζ ^ 2) x) ∧
    (Moves β x (x * ζ ^ 3) ∧ Moves β (x * ζ ^ 3) (x * ζ) ∧ Moves β (x * ζ) x ∧
      Moves β (x * ζ ^ 4) (x * ζ ^ 4)) ∧
    Moves (comm α β) x (x * ζ) := by
  classical
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  let r (k : ℕ) : Rts pt := ⟨x * ζ ^ k, (unity_root _).2 (by
    rw [mul_pow, hx, ← pow_mul, mul_comm k, pow_mul, ζ_prim.pow_eq_one]; simp)⟩
  have hr {i j : ℕ} (hi : i < 5) (hj : j < 5) (h : i ≠ j) : r i ≠ r j := fun e =>
    h (ζ_prim.pow_inj hi hj (mul_left_cancel₀ h0 (congrArg Subtype.val e)))
  have val (u v w : Rts pt) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
      cyc u v w u = v ∧ cyc u v w v = w ∧ cyc u v w w = u := by
    simp [cyc, Equiv.swap_apply_of_ne_of_ne, h1, h2, h2.symm, h3.symm]
  obtain ⟨α, hα⟩ := permutation 1 pt (cyc (r 0) (r 4) (r 2))
  obtain ⟨β, hβ⟩ := permutation 1 pt (cyc (r 0) (r 3) (r 1))
  obtain ⟨p1, p2, p3⟩ := val (r 0) (r 4) (r 2) (hr (by norm_num) (by norm_num) (by norm_num))
    (hr (by norm_num) (by norm_num) (by norm_num)) (hr (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨q1, q2, q3⟩ := val (r 0) (r 3) (r 1) (hr (by norm_num) (by norm_num) (by norm_num))
    (hr (by norm_num) (by norm_num) (by norm_num)) (hr (by norm_num) (by norm_num) (by norm_num))
  have q4 : cyc (r 0) (r 3) (r 1) (r 4) = r 4 := by
    rw [cyc, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hr (by norm_num) (by norm_num) (by norm_num))
        (hr (by norm_num) (by norm_num) (by norm_num)),
      Equiv.swap_apply_of_ne_of_ne (hr (by norm_num) (by norm_num) (by norm_num))
        (hr (by norm_num) (by norm_num) (by norm_num))]
  have a1 := hα (r 0); have a2 := hα (r 4); have a3 := hα (r 2)
  have b1 := hβ (r 0); have b2 := hβ (r 3); have b3 := hβ (r 1); have b4 := hβ (r 4)
  rw [p1] at a1; rw [p2] at a2; rw [p3] at a3
  rw [q1] at b1; rw [q2] at b2; rw [q3] at b3; rw [q4] at b4
  simp only [r, pow_zero, mul_one, pow_one] at a1 a2 a3 b1 b2 b3 b4
  -- `x₁` is in `x₅` after `α`, in `x₅` after `β`, in `x₁` after `ᾱ` and in `x₂` at the end
  exact ⟨α, β, ⟨a1, a2, a3⟩, ⟨b1, b2, b3, b4⟩,
    moves_trans (moves_trans (moves_trans a1 b4) (moves_symm a1)) (moves_symm b3)⟩

/-- A choice of values of the root signs `ρ_j = \sqrt[m_j]{g_j(a)}` in a formula with one layer. -/
abbrev Layer {B ι : Type} [TopologicalSpace B] (m : ι → ℕ) (g : ι → C(B, ℂ)) :=
  {q : B × (ι → ℂ) // ∀ j, q.2 j ^ m j = g j q.1}

/-- Step 1. No formula with one layer of root signs works. -/
theorem one_layer {ι : Type} (m : ι → ℕ) (hm : ∀ j, 1 ≤ m j)
    (g : ι → C(Base (1 : MvPolynomial (Fin 5) ℂ), ℂ)) (h : C(Layer m g, ℂ)) :
    ¬ ∀ y : Layer m g, (gen y.1.1.1).IsRoot (h y) := by
  intro hh
  choose ρ hρ using fun j => IsAlgClosed.exists_pow_nat_eq (g j pt) (hm j)
  let y : Layer m g := ⟨(pt, ρ), hρ⟩
  -- number the roots so that the formula gives `x₁` for this choice of the values
  have hx : h y ^ 5 = 1 := (unity_root _).1 (hh y)
  obtain ⟨α, β, -, -, ξ, ξ0, ξ1, hξ⟩ := two_loops hx
  -- each value of a root sign returns to its old value
  choose Γ hΓ using fun j => lift_comm (hm j) (hρ j) α β
  let Δ : C(I, Layer m g) := ⟨fun s => ⟨(comm α β s, fun j => (Γ j s).1.2), fun j => by
    have := (Γ j s).2; rw [hΓ] at this; exact this⟩, by fun_prop⟩
  have h0 : Δ 0 = y := Subtype.ext (Prod.ext (by simp [Δ, y]) (funext fun j => by simp [Δ, y]))
  have h1 : Δ 1 = y := Subtype.ext (Prod.ext (by simp [Δ, y]) (funext fun j => by simp [Δ, y]))
  -- and with them the value of the formula, but the root moves from `x₁` to `x₂`
  have hu := (follow 1 (comm α β).toContinuousMap (x := h y)
    (by change (gen (comm α β 0).1).IsRoot _; rw [(comm α β).source]; exact hh y)).unique
    (y₁ := ξ) (y₂ := h.comp Δ) ⟨ξ0, hξ⟩ ⟨by simp [h0], fun s => hh (Δ s)⟩
  have e : h y * ζ = h y := by rw [← ξ1, hu]; simp [h1]
  have hne : h y ≠ 0 := fun h => by simp [h] at hx
  exact ζ_prim.ne_one (by norm_num) (mul_left_cancel₀ hne (by rw [e, mul_one]))

/-- `fld.parameter.false-formula.witness`. For `x⁵ - 1` and any numbering `x_k = x₁ζ^{k-1}` of the
roots there are loops `α`, `β` whose commutator moves `x₁` to `x₂`; so no formula with one layer
of root signs works; no formula with any number of layers works; but near each point of `B`
each single root is a continuous function of the coefficients. -/
theorem falseFormula :
    (∀ x : ℂ, x ^ 5 = 1 → ∃ α β : Path pt pt,
      (Moves α x (x * ζ ^ 4) ∧ Moves α (x * ζ ^ 4) (x * ζ ^ 2) ∧ Moves α (x * ζ ^ 2) x) ∧
      (Moves β x (x * ζ ^ 3) ∧ Moves β (x * ζ ^ 3) (x * ζ) ∧ Moves β (x * ζ) x ∧
        Moves β (x * ζ ^ 4) (x * ζ ^ 4)) ∧
      Moves (comm α β) x (x * ζ)) ∧
    (∀ (ι : Type) (m : ι → ℕ) (_ : ∀ j, 1 ≤ m j)
      (g : ι → C(Base (1 : MvPolynomial (Fin 5) ℂ), ℂ)) (h : C(Layer m g, ℂ)),
      ¬ ∀ y : Layer m g, (gen y.1.1.1).IsRoot (h y)) ∧
    (¬ ∃ (N : ℕ) (Y : Type) (t : TopologicalSpace Y)
      (p : Y → Base (1 : MvPolynomial (Fin 5) ℂ)) (_ : Tower _ N Y t p) (h : C(Y, ℂ)),
      ∀ y, (gen (p y).1).IsRoot (h y)) ∧
    ∀ a ∈ Base (1 : MvPolynomial (Fin 5) ℂ), ∀ x, (gen a).IsRoot x →
      ∃ (V : Set (Fin 5 → ℂ)) (ξ : (Fin 5 → ℂ) → ℂ), IsOpen V ∧ a ∈ V ∧ ContinuousOn ξ V ∧
        ξ a = x ∧ ∀ b ∈ V, (gen b).IsRoot (ξ b) := by
  refine ⟨fun x hx => two_loops hx, fun ι m hm g h => one_layer m hm g h,
    noFormula le_rfl 1 one_ne_zero, fun a ha x hx => ?_⟩
  obtain ⟨V, hV, haV, -, D, -, -, ξ, hξ, hall⟩ := local_roots 1 ha
  obtain ⟨i, hi⟩ := ((hall a haV).2 x).1 hx
  exact ⟨V, ξ i, hV, haV, hξ i, hi, fun b hb => ((hall b hb).2 _).2 ⟨i, rfl⟩⟩

end Arche.Lessons.MissingAlgebra.Parameters.FalseFormula
