import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The same for commutative rings

`x.cat.looks.two-variables.solution`. `P = ℤ[X, Y]` is `MvPolynomial (Fin 2) ℤ`, with `X = X 0` and
`Y = X 1`. The homomorphism with the values `x, y` at `X, Y` is `pair x y`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.TwoVariables

universe u v

/-- The polynomials with integer coefficients in two variables. -/
abbrev P : Type := MvPolynomial (Fin 2) ℤ

noncomputable abbrev X : P := MvPolynomial.X 0
noncomputable abbrev Y : P := MvPolynomial.X 1

/-! ### Step 1. Two variables -/

section
variable {R : Type u} [CommRing R]

/-- The homomorphism with `X ↦ x` and `Y ↦ y`. -/
noncomputable def pair (x y : R) : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y]

@[simp] theorem pair_X (x y : R) : pair x y X = x := MvPolynomial.eval₂Hom_X' _ _ _
@[simp] theorem pair_Y (x y : R) : pair x y Y = y := MvPolynomial.eval₂Hom_X' _ _ _

/-- Two homomorphisms from `P` with the same values at `X` and `Y` are equal. -/
theorem hom_ext {g g' : P →+* R} (hX : g X = g' X) (hY : g Y = g' Y) : g = g' := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) fun i => ?_
  · simp
  · fin_cases i
    · exact hX
    · exact hY

theorem pair_eta (g : P →+* R) : pair (g X) (g Y) = g := hom_ext (pair_X _ _) (pair_Y _ _)

/-- The substitution `(X, Y) ↦ (w, w')` replaces a pair by the values of `w` and `w'`. -/
theorem comp_pair (g : P →+* R) (w w' : P) : g.comp (pair w w') = pair (g w) (g w') :=
  hom_ext (by simp) (by simp)

end

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The five substitutions `(X,X)`, `(Y,Y)`, `(X+Y,X+Y)`, `(XY,XY)`, `(1,1)`. -/
noncomputable def Five : Set (P →+* P) :=
  {pair X X, pair Y Y, pair (X + Y) (X + Y), pair (X * Y) (X * Y), pair 1 1}

/-- The substitutions `(X,X)` and `(Y,Y)` give one map `j` with `τ(x,y) = (j x, j y)`. -/
theorem entries {τ : (P →+* R) → (P →+* S)}
    (hX : ∀ g, τ (g.comp (pair X X)) = (τ g).comp (pair X X))
    (hY : ∀ g, τ (g.comp (pair Y Y)) = (τ g).comp (pair Y Y)) :
    ∃ j : R → S, ∀ x y, τ (pair x y) = pair (j x) (j y) := by
  refine ⟨fun x => τ (pair x x) X, fun x y => ?_⟩
  have p : τ (pair x x) X = τ (pair x y) X := by
    have h := hX (pair x y)
    rw [comp_pair, comp_pair, pair_X] at h
    rw [h, pair_X]
  have q : τ (pair y y) X = τ (pair x y) Y := by
    have h := hY (pair x y)
    rw [comp_pair, comp_pair, pair_Y] at h
    rw [h, pair_X]
  change _ = pair (τ (pair x x) X) (τ (pair y y) X)
  rw [p, q, pair_eta]

/-- What the substitution `(w, w)` says about `j`. -/
theorem read_off {τ : (P →+* R) → (P →+* S)} {j : R → S}
    (hj : ∀ x y, τ (pair x y) = pair (j x) (j y)) {w : P}
    (hw : ∀ g, τ (g.comp (pair w w)) = (τ g).comp (pair w w)) (x y : R) :
    j (pair x y w) = pair (j x) (j y) w := by
  have h := hw (pair x y)
  rw [comp_pair, hj x y, comp_pair, hj] at h
  simpa using DFunLike.congr_fun h X

/-- `(x, y) ↦ (j x, j y)` is bijective exactly if `j` is. -/
theorem bijective_iff {τ : (P →+* R) → (P →+* S)} {j : R → S}
    (hj : ∀ x y, τ (pair x y) = pair (j x) (j y)) :
    Function.Bijective τ ↔ Function.Bijective j := by
  constructor
  · rintro ⟨inj, surj⟩
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · have e : pair x x = pair x' x' := inj (by rw [hj, hj, h])
      simpa using DFunLike.congr_fun e X
    · obtain ⟨g, hg⟩ := surj (pair z z)
      rw [← pair_eta g, hj] at hg
      exact ⟨g X, by simpa using DFunLike.congr_fun hg X⟩
  · rintro ⟨inj, surj⟩
    refine ⟨fun g g' h => ?_, fun k => ?_⟩
    · rw [← pair_eta g, ← pair_eta g', hj, hj] at h
      exact hom_ext (inj (by simpa using DFunLike.congr_fun h X))
        (inj (by simpa using DFunLike.congr_fun h Y))
    · obtain ⟨x, hx⟩ := surj (k X)
      obtain ⟨y, hy⟩ := surj (k Y)
      exact ⟨pair x y, by rw [hj, hx, hy, pair_eta]⟩

/-- Step 1, with only the five substitutions in the hypothesis. -/
theorem two_variables (τ : (P →+* R) → (P →+* S))
    (hτ : ∀ φ ∈ Five, ∀ g, τ (g.comp φ) = (τ g).comp φ) :
    (∃! j : R →+* S, ∀ g, τ g = j.comp g) ∧
    ∀ j : R →+* S, (∀ g, τ g = j.comp g) →
      (Function.Bijective τ ↔ ∃ e : R ≃+* S, e.toRingHom = j) := by
  obtain ⟨j₀, hj₀⟩ := entries (hτ _ (by simp [Five])) (hτ _ (by simp [Five]))
  have add : ∀ x y, j₀ (x + y) = j₀ x + j₀ y := fun x y => by
    simpa using read_off hj₀ (hτ (pair (X + Y) (X + Y)) (by simp [Five])) x y
  have mul : ∀ x y, j₀ (x * y) = j₀ x * j₀ y := fun x y => by
    simpa using read_off hj₀ (hτ (pair (X * Y) (X * Y)) (by simp [Five])) x y
  have one : j₀ 1 = 1 := by
    simpa using read_off hj₀ (hτ (pair 1 1) (by simp [Five])) 1 1
  let j : R →+* S := RingHom.mk' ⟨⟨j₀, one⟩, mul⟩ add
  have hj : ∀ x, j x = j₀ x := fun _ => rfl
  refine ⟨⟨j, fun g => ?_, fun j' hj' => RingHom.ext fun x => ?_⟩, fun k hk => ?_⟩
  · rw [← pair_eta g, hj₀]
    exact hom_ext (by simp [hj]) (by simp [hj])
  · have h := (hj' (pair x x)).symm.trans (hj₀ x x)
    simpa [hj] using DFunLike.congr_fun h X
  · have hk' : ∀ x y, τ (pair x y) = pair (k x) (k y) := fun x y => by
      rw [hk]; exact hom_ext (by simp) (by simp)
    rw [bijective_iff hk']
    constructor
    · exact fun h => ⟨RingEquiv.ofBijective k h, rfl⟩
    · rintro ⟨e, rfl⟩
      exact e.bijective

/-! ### Step 2. One variable -/

open Polynomial in
/-- The homomorphism `ℤ[X] → R` with `X ↦ x`; its value at `f` is `f(x)`. -/
noncomputable def at' (x : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) x

open Polynomial in
theorem at_X (x : R) : at' x (Polynomial.X : ℤ[X]) = x := eval₂_X _ _

open Polynomial in
theorem hom_ext_one {g g' : ℤ[X] →+* R} (h : g Polynomial.X = g' Polynomial.X) : g = g' :=
  Polynomial.ringHom_ext (fun n => by simp) h

/-- The ring with eight elements. -/
abbrev E : Type := ZMod 2 × ZMod 2 × ZMod 2

open Polynomial in
/-- In `E` a polynomial has the values `0`, or `1`, or `x`, or `x + 1`, by `x² = x` and `2x = 0`. -/
theorem four_values (f : ℤ[X]) : (∀ x : E, at' x f = 0) ∨ (∀ x : E, at' x f = 1) ∨
    (∀ x : E, at' x f = x) ∨ (∀ x : E, at' x f = x + 1) := by
  have sq : ∀ x : E, x * x = x := by decide
  have dbl : ∀ x : E, x + x = 0 := by decide
  -- the values are `c + d x` with `c, d ∈ {0, 1}`
  have key : ∃ c d : ZMod 2, ∀ x : E, at' x f = (c, c, c) + (d, d, d) * x := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨c, d, h⟩ := hp
      obtain ⟨c', d', h'⟩ := hq
      refine ⟨c + c', d + d', fun x => ?_⟩
      rw [map_add, h, h']
      ext <;> simp <;> ring
    | monomial n r =>
      have val : ∀ x : E, at' x (monomial n r) = (r : E) * x ^ n := fun x => eval₂_monomial _ _
      have rr : (r : E) = ((r : ZMod 2), (r : ZMod 2), (r : ZMod 2)) := by ext <;> simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨r, 0, fun x => by rw [val, rr]; ext <;> simp⟩
      · refine ⟨0, r, fun x => ?_⟩
        have pow : x ^ n = x := (show IsIdempotentElem x from sq x).pow_eq (by omega)
        rw [val, rr, pow]
        ext <;> simp
  obtain ⟨c, d, h⟩ := key
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two c with rfl | rfl <;> rcases two d with rfl | rfl
  · exact .inl fun x => by rw [h]; ext <;> simp
  · exact .inr (.inr (.inl fun x => by rw [h]; ext <;> simp))
  · exact .inr (.inl fun x => by rw [h]; ext <;> simp)
  · exact .inr (.inr (.inr fun x => by rw [h]; ext <;> simp [add_comm]))

/-- The permutation that exchanges `(1,0,0)` with `(0,1,1)` and fixes all other elements. -/
def swap : E ≃ E := Equiv.swap (1, 0, 0) (0, 1, 1)

theorem swap_rules : swap 0 = 0 ∧ swap 1 = 1 ∧ ∀ x, swap (x + 1) = swap x + 1 := by decide

/-- `(1,0,0) + (0,1,0) = (1,1,0)`, and `swap` gives `(0,1,1) + (0,1,0) = (0,0,1) ≠ (1,1,0)`. -/
theorem swap_sum : ((1, 0, 0) + (0, 1, 0) : E) = (1, 1, 0) ∧ swap (1, 1, 0) = (1, 1, 0) ∧
    swap (1, 0, 0) + swap (0, 1, 0) = (0, 0, 1) ∧ ((0, 0, 1) : E) ≠ (1, 1, 0) := by decide

open Polynomial in
/-- The condition on `τ` is `j(f(x)) = f(j(x))`. -/
theorem swap_commutes (f : ℤ[X]) (x : E) : swap (at' x f) = at' (swap x) f := by
  obtain ⟨h0, h1, hs⟩ := swap_rules
  rcases four_values f with h | h | h | h
  · rw [h, h, h0]
  · rw [h, h, h1]
  · rw [h, h]
  · rw [h, h, hs]

open Polynomial in
/-- Step 2: a bijective `τ` that respects all homomorphisms `ℤ[X] → ℤ[X]` and comes from no `j`. -/
theorem one_variable : ∃ τ : (ℤ[X] →+* E) → (ℤ[X] →+* E),
    (∀ (g : ℤ[X] →+* E) (φ : ℤ[X] →+* ℤ[X]), τ (g.comp φ) = (τ g).comp φ) ∧
    Function.Bijective τ ∧ ¬ ∃ j : E →+* E, ∀ g, τ g = j.comp g := by
  have eta : ∀ g : ℤ[X] →+* E, at' (g Polynomial.X) = g := fun g => hom_ext_one (at_X _)
  refine ⟨fun g => at' (swap (g Polynomial.X)), fun g φ => hom_ext_one ?_, ⟨fun g g' h => ?_,
    fun k => ⟨at' (swap.symm (k Polynomial.X)), ?_⟩⟩, ?_⟩
  · have h := swap_commutes (φ Polynomial.X) (g Polynomial.X)
    rw [eta] at h
    rw [at_X]
    exact h
  · have e := DFunLike.congr_fun h (Polynomial.X : ℤ[X])
    simp only [at_X] at e
    exact hom_ext_one (swap.injective e)
  · change at' (swap (at' _ Polynomial.X)) = k
    rw [at_X, Equiv.apply_symm_apply, eta]
  · rintro ⟨j, hj⟩
    have val : ∀ x, j x = swap x := fun x => by
      have e := DFunLike.congr_fun (hj (at' x)) (Polynomial.X : ℤ[X])
      simp only [at_X, RingHom.comp_apply] at e
      exact e.symm
    obtain ⟨s1, s2, s3, s4⟩ := swap_sum
    apply s4
    rw [← s3, ← val, ← val, ← map_add, s1, val, s2]

open Polynomial in
/-- `x.cat.looks.two-variables.solution`. (a) If `τ : Hom(P, R) → Hom(P, S)` respects composition with
the homomorphisms `P → P`, and the five substitutions are enough, then there is exactly one homomorphism
`j : R → S` with `τ g = j ∘ g` for all `g`, and `τ` is bijective if and only if `j` is an isomorphism.
(b) With `ℤ[X]` in place of `P` this fails for `R = S = 𝔽₂ × 𝔽₂ × 𝔽₂`, even for a bijective `τ`: there
is no such `j`. -/
theorem known_from_two_variables :
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (τ : (P →+* R) → (P →+* S)),
      ((∀ (g : P →+* R) (φ : P →+* P), τ (g.comp φ) = (τ g).comp φ) ∨
        ∀ φ ∈ Five, ∀ g, τ (g.comp φ) = (τ g).comp φ) →
      (∃! j : R →+* S, ∀ g, τ g = j.comp g) ∧
      ∀ j : R →+* S, (∀ g, τ g = j.comp g) →
        (Function.Bijective τ ↔ ∃ e : R ≃+* S, e.toRingHom = j)) ∧
    ∃ τ : (ℤ[X] →+* E) → (ℤ[X] →+* E),
      (∀ (g : ℤ[X] →+* E) (φ : ℤ[X] →+* ℤ[X]), τ (g.comp φ) = (τ g).comp φ) ∧
      Function.Bijective τ ∧ ¬ ∃ j : E →+* E, ∀ g, τ g = j.comp g :=
  ⟨fun _ _ _ _ τ hτ => two_variables τ (hτ.elim (fun h φ _ g => h g φ) id), one_variable⟩

end Arche.Lessons.Next.N6Looks.TwoVariables
