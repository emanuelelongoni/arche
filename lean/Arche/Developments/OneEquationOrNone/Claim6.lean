import Arche.Developments.OneEquationOrNone.Claim1
import Arche.Lessons.First.W7Extensions.MinimalPolynomial

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim6

/-!
Certificate for the claim `m6` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the section "It depends on who is looking". All numbers are complex numbers; `c` is the real cube
root of 2, and `b` is any other complex cube root of 2. `ℚ⟮c⟯` is the smallest field that contains
`ℚ` and `c`, and `aeval c f` is the value `f(c)`.
-/

open Polynomial Module IntermediateField
open Arche.Lessons.First.W7Extensions

/-- For every cube root `a` of 2 the polynomials that vanish at `a` are the multiples of
`X³ - 2`. -/
theorem generates {a : ℂ} (ha : a ^ 3 = 2) : OneElement.Generates a (X ^ 3 - 2 : ℚ[X]) :=
  ⟨Claim1.monic, Claim1.vanishes_iff ha⟩

/-- Two cube roots of 2 generate isomorphic fields, by `f(a) ↦ f(b)`. -/
theorem isomorphic {a b : ℂ} (ha : a ^ 3 = 2) (hb : b ^ 3 = 2) :
    ∃ e : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮b⟯, ∀ (f : ℚ[X]) (x : ℚ⟮a⟯), (x : ℂ) = aeval a f →
      (e x : ℂ) = aeval b f := by
  let q {a : ℂ} (ha : a ^ 3 = 2) : (ℚ[X] ⧸ Ideal.span {(X ^ 3 - 2 : ℚ[X])}) ≃ₐ[ℚ] ℚ⟮a⟯ :=
    (OneElement.quotientEquiv (generates ha)).trans
      (Subalgebra.equivOfEq _ _ (OneElement.ring_eq_field (generates ha)))
  have value {a : ℂ} (ha : a ^ 3 = 2) (f : ℚ[X]) :
      (q ha (Ideal.Quotient.mk _ f) : ℂ) = aeval a f := rfl
  refine ⟨(q ha).symm.trans (q hb), fun f x hx => ?_⟩
  have : x = q ha (Ideal.Quotient.mk _ f) := Subtype.ext (hx.trans (value ha f).symm)
  rw [this, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, value hb]

/-- The claim `m6`. -/
theorem certificate :
    (∀ (c : ℝ) (b : ℂ), c ^ 3 = 2 → b ^ 3 = 2 → b ≠ c →
      -- the element `c` of the field `M = ℚ(c)`
      ∀ γ : ℚ⟮(c : ℂ)⟯, (γ : ℂ) = c →
        -- the polynomial breaks over `M`
        (X ^ 3 - 2 : ℚ⟮(c : ℂ)⟯[X]) = (X - C γ) * (X ^ 2 + C γ * X + C γ ^ 2) ∧
        -- `b` is not in `M`, and the second factor is its minimal polynomial over `M`
        b ∉ ℚ⟮(c : ℂ)⟯ ∧
        minpoly ℚ⟮(c : ℂ)⟯ b = X ^ 2 + C γ * X + C γ ^ 2 ∧
        -- the field that both generate has degree 6 over `ℚ`
        finrank ℚ (adjoin ℚ {(c : ℂ), b}) = 6 ∧
        -- the fields `ℚ(b)` and `ℚ(c)` are different
        ℚ⟮b⟯ ≠ ℚ⟮(c : ℂ)⟯ ∧
        -- every element of `ℚ(c)` is some `f(c)`, and `f(c) ↦ f(b)` is an isomorphism
        (∀ x ∈ ℚ⟮(c : ℂ)⟯, ∃ f : ℚ[X], x = aeval (c : ℂ) f) ∧
        ∃ e : ℚ⟮(c : ℂ)⟯ ≃ₐ[ℚ] ℚ⟮b⟯, ∀ (f : ℚ[X]) (x : ℚ⟮(c : ℂ)⟯),
          (x : ℂ) = aeval (c : ℂ) f → (e x : ℂ) = aeval b f) ∧
    -- the minimal polynomial of `√2` over `ℝ` is `X - √2`
    minpoly ℝ ((√2 : ℝ) : ℂ) = X - C √2 := by
  refine ⟨fun c b hc hb hbc γ hγ => ?_, minpoly.eq_X_sub_C ℂ √2⟩
  have hc' : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc
  have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have γ3 : γ ^ 3 = 2 := Subtype.ext (by push_cast; rw [hγ, hc']; rfl)
  -- all elements of `ℚ(c)` are values `f(c)`, and so they are real
  have values : ∀ x ∈ ℚ⟮(c : ℂ)⟯, ∃ f : ℚ[X], x = aeval (c : ℂ) f := by
    intro x hx
    have hx' : x ∈ OneElement.ring ℚ (c : ℂ) := by
      rw [OneElement.ring_eq_field (generates hc')]
      exact hx
    obtain ⟨f, hf⟩ := hx'
    exact ⟨f, hf.symm⟩
  have real : ∀ x ∈ ℚ⟮(c : ℂ)⟯, ∃ r : ℝ, x = r := by
    intro x hx
    obtain ⟨f, rfl⟩ := values x hx
    exact ⟨aeval c f, aeval_algebraMap_apply ℂ c f⟩
  have not_mem : b ∉ ℚ⟮(c : ℂ)⟯ := by
    intro h
    obtain ⟨r, rfl⟩ := real b h
    have h' : r ^ 3 = 2 := by exact_mod_cast hb
    have odd : Odd 3 := by decide
    exact hbc (by rw [odd.strictMono_pow.injective (h'.trans hc.symm)])
  have breaks : (X ^ 3 - 2 : ℚ⟮(c : ℂ)⟯[X]) = (X - C γ) * (X ^ 2 + C γ * X + C γ ^ 2) := by
    have : (C γ ^ 3 : ℚ⟮(c : ℂ)⟯[X]) = 2 := by rw [← C_pow, γ3]; rfl
    linear_combination this
  have deg : (X ^ 2 + C γ * X + C γ ^ 2 : ℚ⟮(c : ℂ)⟯[X]).natDegree = 2 := by
    rw [← C_pow]
    compute_degree!
  have monic : (X ^ 2 + C γ * X + C γ ^ 2 : ℚ⟮(c : ℂ)⟯[X]).Monic := by
    rw [← C_pow]
    monicity!
  -- `b` is a root of the second factor
  have root : aeval b (X ^ 2 + C γ * X + C γ ^ 2 : ℚ⟮(c : ℂ)⟯[X]) = 0 := by
    have h : (b - c) * (b ^ 2 + c * b + c ^ 2) = 0 := by linear_combination hb - hc'
    have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc)
    have g : algebraMap ℚ⟮(c : ℂ)⟯ ℂ γ = c := hγ
    simpa [g] using h'
  have irr : Irreducible (X ^ 2 + C γ * X + C γ ^ 2 : ℚ⟮(c : ℂ)⟯[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) fun z hz => ?_
    -- a root in `ℚ(c)` would be a real number `r` with `r² + cr + c² = 0`
    obtain ⟨r, hr⟩ := real z z.2
    have h : z ^ 2 + γ * z + γ ^ 2 = 0 := by simpa [IsRoot] using hz
    have h' := congrArg (Subtype.val : ℚ⟮(c : ℂ)⟯ → ℂ) h
    push_cast at h'
    rw [hr, hγ] at h'
    have h'' : r ^ 2 + c * r + c ^ 2 = 0 := by exact_mod_cast h'
    have : 0 < c ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * r + c)]
  have minimal : minpoly ℚ⟮(c : ℂ)⟯ b = X ^ 2 + C γ * X + C γ ^ 2 :=
    (minpoly.eq_of_irreducible_of_monic irr root monic).symm
  refine ⟨breaks, not_mem, minimal, ?_, fun h => not_mem (h ▸ mem_adjoin_simple_self ℚ b), values,
    isomorphic hc' hb⟩
  -- the degrees multiply
  have lower : finrank ℚ ℚ⟮(c : ℂ)⟯ = 3 := by
    rw [OneElement.degree_eq (generates hc')]
    compute_degree!
  have upper : finrank ℚ⟮(c : ℂ)⟯ ℚ⟮(c : ℂ)⟯⟮b⟯ = 2 := by
    rw [adjoin.finrank ⟨_, monic, by simpa [aeval_def] using root⟩, minimal, deg]
  have tower := finrank_mul_finrank ℚ ℚ⟮(c : ℂ)⟯ ℚ⟮(c : ℂ)⟯⟮b⟯
  rw [lower, upper] at tower
  rw [← adjoin_simple_adjoin_simple]
  exact tower.symm

end Arche.Developments.OneEquationOrNone.Claim6
