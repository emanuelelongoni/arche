import Arche.Lessons.Next.N3Reach.GaloisCriterion
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# A cubic decides about a quartic

Certifies `fld.reach.quartic-test.proof`.
-/

namespace Arche.Lessons.Next.N3Reach.QuarticTest

open Polynomial IntermediateField Module Arche.Straightedge GaloisCriterion

noncomputable section

section ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `f = X⁴ + aX³ + bX² + cX + d`. -/
def f (a b c d : R) : R[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d

/-- `g = Y³ - bY² + (ac - 4d)Y - (a²d - 4bd + c²)`. -/
def g (a b c d : R) : R[X] :=
  X ^ 3 - C b * X ^ 2 + C (a * c - 4 * d) * X - C (a ^ 2 * d - 4 * b * d + c ^ 2)

theorem map_f (φ : R →+* S) (a b c d : R) : (f a b c d).map φ = f (φ a) (φ b) (φ c) (φ d) := by
  simp [f]

theorem map_g (φ : R →+* S) (a b c d : R) : (g a b c d).map φ = g (φ a) (φ b) (φ c) (φ d) := by
  have h4 : φ 4 = 4 := map_ofNat φ 4
  simp [g, h4]

theorem monic_f [Nontrivial R] (a b c d : R) : (f a b c d).Monic := by unfold f; monicity!

theorem degree_f [Nontrivial R] (a b c d : R) : (f a b c d).natDegree = 4 := by
  unfold f; compute_degree!

theorem monic_g [Nontrivial R] (a b c d : R) : (g a b c d).Monic := by unfold g; monicity!

theorem degree_g [Nontrivial R] (a b c d : R) : (g a b c d).natDegree = 3 := by
  unfold g; compute_degree!

theorem eval_g (a b c d y : R) : (g a b c d).eval y =
    y ^ 3 - b * y ^ 2 + (a * c - 4 * d) * y - (a ^ 2 * d - 4 * b * d + c ^ 2) := by
  simp [g]

/-- Comparing coefficients. -/
theorem f_inj {a b c d a' b' c' d' : R} (h : f a b c d = f a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have k (n : ℕ) := congrArg (fun p : R[X] => p.coeff n) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [f, coeff_X, coeff_C, coeff_X_pow] using k 3
  · simpa [f, coeff_X, coeff_C, coeff_X_pow] using k 2
  · simpa [f, coeff_X, coeff_C, coeff_X_pow] using k 1
  · simpa [f, coeff_X, coeff_C, coeff_X_pow] using k 0

/-- Step 1, after the comparison of coefficients. -/
theorem root_of_coeffs {a b c d p q r s : R} (ha : a = p + r) (hb : b = q + s + p * r)
    (hc : c = p * s + q * r) (hd : d = q * s) : (g a b c d).eval (q + s) = 0 := by
  subst ha hb hc hd
  rw [eval_g]
  have h1 : (q + s) ^ 3 - (q + s + p * r) * (q + s) ^ 2 = -(p * r * (q + s) ^ 2) := by ring
  have h2 : (p + r) * (p * s + q * r) - 4 * (q * s) =
      p ^ 2 * s + r ^ 2 * q + p * r * (q + s) - 4 * (q * s) := by ring
  have h3 : (p + r) ^ 2 * (q * s) - 4 * (q + s + p * r) * (q * s) + (p * s + q * r) ^ 2 =
      (p ^ 2 * s + r ^ 2 * q - 4 * (q * s)) * (q + s) := by ring
  rw [h1, h2, h3]
  ring

/-- Step 1. If `f = (X² + pX + q)(X² + rX + s)`, then `q + s` is a root of `g`. -/
theorem step1 {a b c d p q r s : R}
    (h : f a b c d = (X ^ 2 + C p * X + C q) * (X ^ 2 + C r * X + C s)) :
    (g a b c d).eval (q + s) = 0 := by
  have e : (X ^ 2 + C p * X + C q) * (X ^ 2 + C r * X + C s) =
      f (p + r) (q + s + p * r) (p * s + q * r) (q * s) := by
    simp only [f, C_add, C_mul]; ring
  obtain ⟨ha, hb, hc, hd⟩ := f_inj (h.trans e)
  exact root_of_coeffs ha hb hc hd

/-- The product `(X - x₀)(X - x₁)(X - x₂)(X - x₃)`, multiplied out. -/
theorem four_factors (x : Fin 4 → R) :
    (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3)) =
      f (-(x 0 + x 1 + x 2 + x 3))
        (x 0 * x 1 + x 2 * x 3 + (x 0 + x 1) * (x 2 + x 3))
        (-((x 0 + x 1) * (x 2 * x 3) + (x 0 * x 1) * (x 2 + x 3)))
        (x 0 * x 1 * (x 2 * x 3)) := by
  simp only [f, C_add, C_mul, C_neg]; ring

end ring

/-! ### Step 3 -/

/-- Step 3 for letters: the three sums are different roots of `g`, and `g` has degree 3. -/
theorem letters {a b c d : MvPolynomial (Fin 4) ℤ} (x : Fin 4 → MvPolynomial (Fin 4) ℤ)
    (hx : x = MvPolynomial.X)
    (h : f a b c d = (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3))) :
    g a b c d = (X - C (x 0 * x 1 + x 2 * x 3)) * (X - C (x 0 * x 2 + x 1 * x 3)) *
      (X - C (x 0 * x 3 + x 1 * x 2)) := by
  classical
  have r1 : (g a b c d).eval (x 0 * x 1 + x 2 * x 3) = 0 :=
    step1 (p := -(x 0 + x 1)) (r := -(x 2 + x 3)) (h.trans (by
      simp only [C_add, C_mul, C_neg]; ring))
  have r2 : (g a b c d).eval (x 0 * x 2 + x 1 * x 3) = 0 :=
    step1 (p := -(x 0 + x 2)) (r := -(x 1 + x 3)) (h.trans (by
      simp only [C_add, C_mul, C_neg]; ring))
  have r3 : (g a b c d).eval (x 0 * x 3 + x 1 * x 2) = 0 :=
    step1 (p := -(x 0 + x 3)) (r := -(x 1 + x 2)) (h.trans (by
      simp only [C_add, C_mul, C_neg]; ring))
  -- they are different: put numbers for the letters
  have ev (n : Fin 4 → ℤ) (i : Fin 4) : MvPolynomial.eval n (x i) = n i := by simp [hx]
  have n12 : x 0 * x 1 + x 2 * x 3 ≠ x 0 * x 2 + x 1 * x 3 := fun e => by
    simpa [ev] using congrArg (MvPolynomial.eval ![1, 1, 0, 0]) e
  have n13 : x 0 * x 1 + x 2 * x 3 ≠ x 0 * x 3 + x 1 * x 2 := fun e => by
    simpa [ev] using congrArg (MvPolynomial.eval ![1, 1, 0, 0]) e
  have n23 : x 0 * x 2 + x 1 * x 3 ≠ x 0 * x 3 + x 1 * x 2 := fun e => by
    simpa [ev] using congrArg (MvPolynomial.eval ![1, 0, 1, 0]) e
  have hg := (monic_g a b c d).ne_zero
  have hle : ({x 0 * x 1 + x 2 * x 3, x 0 * x 2 + x 1 * x 3, x 0 * x 3 + x 1 * x 2} :
      Multiset (MvPolynomial (Fin 4) ℤ)) ≤ (g a b c d).roots := by
    refine (Multiset.le_iff_subset (by simp [n12, n13, n23])).mpr fun y hy => ?_
    rw [mem_roots hg]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [r1, r2, r3]
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hg _).mpr hle
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, ← mul_assoc] at hd
  refine eq_of_monic_of_dvd_of_natDegree_le (by monicity!) (monic_g a b c d) hd ?_
  rw [degree_g]
  refine le_of_eq (Eq.symm ?_)
  compute_degree!

/-- Step 3. If `x₀, x₁, x₂, x₃` are the roots of `f`, each as often as it occurs, then the roots of `g`
are the three sums, each as often as it occurs. -/
theorem step3 {K : Type*} [CommRing K] {a b c d : K} (x : Fin 4 → K)
    (h : f a b c d = (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3))) :
    g a b c d = (X - C (x 0 * x 1 + x 2 * x 3)) * (X - C (x 0 * x 2 + x 1 * x 3)) *
      (X - C (x 0 * x 3 + x 1 * x 2)) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := f_inj (h.trans (four_factors x))
  have l := congrArg (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) x))
    (letters _ rfl (four_factors MvPolynomial.X).symm)
  rw [map_g] at l
  simpa using l

/-! ### Step 2 -/

/-- Step 2, the heart: if `g` has no rational root, then no field of a real quadratic tower contains an
irrational root `z` of `f`. The first field `E` of the tower that contains `z` would have degree 2 over
the field `F` before it. -/
theorem not_mem_tower {a b c d : ℚ} (hg : ∀ y : ℚ, (g a b c d).eval y ≠ 0) {z : ℝ}
    (hz : aeval z (f a b c d) = 0) (irr : Irrational z) {F : FieldR} (t : Tower F) : z ∉ F := by
  induction t with
  | start =>
    intro h
    obtain ⟨y, hy⟩ := mem_bot.mp h
    exact irr ⟨y, by simpa using hy⟩
  | @step F E t h2 ih =>
    intro h
    obtain ⟨p, q, e⟩ := quadraticTerms F E h2 ⟨z, h⟩ ih
    have e : z ^ 2 + p.1 * z + q.1 = 0 := e
    have hz : z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d = 0 := by simpa [f] using hz
    -- divide `f` by the minimal polynomial `X² + pX + q`: the remainder `AX + B` has the root `z`
    let r : F := algebraMap ℚ F a - p
    let s : F := algebraMap ℚ F b - q - p * r
    let A : F := algebraMap ℚ F c - p * s - q * r
    let B : F := algebraMap ℚ F d - q * s
    have hAB : (A : ℝ) * z + B = 0 := by
      have hr : (r : ℝ) = a - p := by simp [r]
      have hs : (s : ℝ) = b - q - p * r := by simp [s]
      have hA : (A : ℝ) = c - p * s - q * r := by simp [A]
      have hB : (B : ℝ) = d - q * s := by simp [B]
      rw [hA, hB]
      linear_combination hz - (z ^ 2 + r * z + s) * e + z ^ 3 * hr + z ^ 2 * hs
    have hA : A = 0 := by
      by_contra ne
      have ne' : (A : ℝ) ≠ 0 := fun h => ne (Subtype.ext h)
      refine ih ?_
      rw [show z = (-B / A : F) by
        push_cast
        rw [eq_div_iff ne']
        linear_combination hAB]
      exact (-B / A : F).2
    have hB : B = 0 := by
      rw [hA] at hAB
      exact Subtype.ext (by simpa using hAB)
    -- so `f` is a product of two quadratic polynomials over `F`
    have fac : f (algebraMap ℚ F a) (algebraMap ℚ F b) (algebraMap ℚ F c) (algebraMap ℚ F d) =
        (X ^ 2 + C p * X + C q) * (X ^ 2 + C r * X + C s) := by
      have ha' : algebraMap ℚ F a = p + r := by simp [r]
      have hb' : algebraMap ℚ F b = q + s + p * r := by simp only [s]; ring
      have hc' : algebraMap ℚ F c = p * s + q * r := by linear_combination hA
      have hd' : algebraMap ℚ F d = q * s := by linear_combination hB
      rw [ha', hb', hc', hd']
      simp only [f, C_add, C_mul]; ring
    have root : aeval (q + s) (g a b c d) = 0 := by
      rw [← eval_map_algebraMap, map_g]
      exact step1 fac
    -- `g` is irreducible, so `q + s` has degree 3
    have gi : Irreducible (g a b c d) :=
      irreducible_of_degree_le_three_of_not_isRoot (by rw [degree_g]; decide) hg
    have hi : IsIntegral ℚ (q + s) := ⟨_, monic_g a b c d, root⟩
    have h3 : finrank ℚ ℚ⟮q + s⟯ = 3 := by
      rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic gi root (monic_g a b c d),
        degree_g]
    obtain ⟨n, hn⟩ := towerSize t
    have hd : 3 ∣ 2 ^ n := by
      rw [← hn, ← h3]
      exact ⟨_, (finrank_mul_finrank ℚ ℚ⟮q + s⟯ F).symm⟩
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by decide)

/-! ### Step 4 -/

/-- Step 4. The numbering is such that `θ = x₀x₁ + x₂x₃`. Two square roots give a field `E` with the two
sums and the two products, and two more square roots give a field `E'` with all roots of `f`. -/
theorem all_roots {a b c d θ : ℚ} (x : Fin 4 → ℂ)
    (h : f (a : ℂ) b c d = (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3)))
    (hθ : (θ : ℂ) = x 0 * x 1 + x 2 * x 3) :
    ∃ E' : IntermediateField ℚ ℂ, TwoPower E' ∧ ∀ i, x i ∈ E' := by
  obtain ⟨ha, hb, hc, hd⟩ := f_inj (h.trans (four_factors x))
  have bot (y : ℚ) : (y : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := (⊥ : IntermediateField ℚ ℂ).algebraMap_mem y
  have half (F : IntermediateField ℚ ℂ) {u v : ℂ} (h1 : u + v ∈ F) (h2 : u - v ∈ F) :
      u ∈ F ∧ v ∈ F := by
    have two : (2 : ℂ) ∈ F := by simp
    constructor
    · rw [show u = ((u + v) + (u - v)) / 2 by ring]
      exact F.div_mem (F.add_mem h1 h2) two
    · rw [show v = ((u + v) - (u - v)) / 2 by ring]
      exact F.div_mem (F.sub_mem h1 h2) two
  -- the square roots of the discriminants of `T² - θT + d` and `T² + aT + (b - θ)`
  let S : Finset ℂ := {x 0 * x 1 - x 2 * x 3, (x 0 + x 1) - (x 2 + x 3)}
  let E : IntermediateField ℚ ℂ := ⊥ ⊔ adjoin ℚ (S : Set ℂ)
  have hE : TwoPower E := by
    refine twoPower_sqrts ⟨0, IntermediateField.finrank_bot⟩ S fun w hw => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [show (x 0 * x 1 - x 2 * x 3) ^ 2 = ((θ ^ 2 - 4 * d : ℚ) : ℂ) by
        push_cast; rw [hθ, hd]; ring]
      exact bot _
    · rw [show ((x 0 + x 1) - (x 2 + x 3)) ^ 2 = ((a ^ 2 - 4 * (b - θ) : ℚ) : ℂ) by
        push_cast; rw [hθ, ha, hb]; ring]
      exact bot _
  have inS (w : ℂ) (hw : w ∈ S) : w ∈ E := (le_sup_right : _ ≤ E) (subset_adjoin ℚ _ hw)
  have inQ (y : ℚ) : (y : ℂ) ∈ E := (le_sup_left : _ ≤ E) (bot y)
  obtain ⟨p1, p2⟩ := half E (hθ ▸ inQ θ) (inS _ (by simp [S]))
  obtain ⟨s1, s2⟩ := half E (u := x 0 + x 1) (v := x 2 + x 3) (by
    rw [show x 0 + x 1 + (x 2 + x 3) = ((-a : ℚ) : ℂ) by push_cast; rw [ha]; ring]
    exact inQ _) (inS _ (by simp [S]))
  have four : (4 : ℂ) ∈ E := by simp
  -- the square roots of the discriminants of the two quadratic equations over `E`
  let S' : Finset ℂ := {x 0 - x 1, x 2 - x 3}
  let E' : IntermediateField ℚ ℂ := E ⊔ adjoin ℚ (S' : Set ℂ)
  have hE' : TwoPower E' := by
    refine twoPower_sqrts hE S' fun w hw => ?_
    simp only [S', Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [show (x 0 - x 1) ^ 2 = (x 0 + x 1) ^ 2 - 4 * (x 0 * x 1) by ring]
      exact E.sub_mem (E.pow_mem s1 2) (E.mul_mem four p1)
    · rw [show (x 2 - x 3) ^ 2 = (x 2 + x 3) ^ 2 - 4 * (x 2 * x 3) by ring]
      exact E.sub_mem (E.pow_mem s2 2) (E.mul_mem four p2)
  have inS' (w : ℂ) (hw : w ∈ S') : w ∈ E' := (le_sup_right : _ ≤ E') (subset_adjoin ℚ _ hw)
  have le : E ≤ E' := le_sup_left
  obtain ⟨x0, x1⟩ := half E' (le s1) (inS' _ (by simp [S']))
  obtain ⟨x2, x3⟩ := half E' (le s2) (inS' _ (by simp [S']))
  refine ⟨E', hE', fun i => ?_⟩
  fin_cases i
  exacts [x0, x1, x2, x3]

/-- `f` has four complex roots, each counted as often as it occurs. -/
theorem four_roots (a b c d : ℂ) : ∃ x : Fin 4 → ℂ,
    f a b c d = (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) * (X - C (x 3)) := by
  have hs := IsAlgClosed.splits (f a b c d)
  have hc : Multiset.card (f a b c d).roots = 4 := by rw [← hs.natDegree_eq_card_roots, degree_f]
  have hp := hs.eq_prod_roots_of_monic (monic_f a b c d)
  obtain ⟨l, hl⟩ := Quot.exists_rep (f a b c d).roots
  have hl : (l : Multiset ℂ) = (f a b c d).roots := hl
  rw [← hl] at hc hp
  match l, hc with
  | [p, q, r, s], _ =>
    refine ⟨![p, q, r, s], hp.trans ?_⟩
    simp [mul_assoc]

/-- Part (a): a rational root of `g` makes every real root of `f` constructible. -/
theorem part_a {a b c d θ : ℚ} (hθ : (g a b c d).eval θ = 0) {z : ℝ}
    (hz : aeval z (f a b c d) = 0) : Marked (.point z 0) := by
  obtain ⟨x, hx⟩ := four_roots a b c d
  -- `θ` is one of the three sums
  have h3 : (θ : ℂ) = x 0 * x 1 + x 2 * x 3 ∨ (θ : ℂ) = x 0 * x 2 + x 1 * x 3 ∨
      (θ : ℂ) = x 0 * x 3 + x 1 * x 2 := by
    have h := congrArg (Polynomial.eval (θ : ℂ)) (step3 x hx)
    have h0 : (g (a : ℂ) b c d).eval (θ : ℂ) = 0 := by
      have := congrArg (algebraMap ℚ ℂ) hθ
      rw [eval_g] at this ⊢
      simpa using this
    rw [h0] at h
    simpa [sub_eq_zero, or_assoc] using h.symm
  -- so we may number the roots such that `θ = x₀x₁ + x₂x₃`
  obtain ⟨E', hE', hmem⟩ : ∃ E' : IntermediateField ℚ ℂ, TwoPower E' ∧ ∀ i, x i ∈ E' := by
    rcases h3 with h | h | h
    · exact all_roots x hx h
    · obtain ⟨E', h1, h2⟩ := all_roots (θ := θ) ![x 0, x 2, x 1, x 3]
        (hx.trans (by simp only [Matrix.cons_val]; ring)) (by simpa using h)
      exact ⟨E', h1, fun i => by fin_cases i; exacts [h2 0, h2 2, h2 1, h2 3]⟩
    · obtain ⟨E', h1, h2⟩ := all_roots (θ := θ) ![x 0, x 3, x 1, x 2]
        (hx.trans (by simp only [Matrix.cons_val]; ring)) (by simpa using h)
      exact ⟨E', h1, fun i => by fin_cases i; exacts [h2 0, h2 2, h2 3, h2 1]⟩
  -- the roots of the minimal polynomial of `z` are roots of `f`, so `N` lies in `E'`
  have alg : IsAlgebraic ℚ z := ⟨_, (monic_f a b c d).ne_zero, hz⟩
  refine ((galois_criterion z alg).1.out 1 2).mpr (hE'.of_le (adjoin_le_iff.mpr fun w hw => ?_))
  have hw : aeval w (f a b c d) = 0 := by
    obtain ⟨k, hk⟩ := minpoly.dvd ℚ z hz
    rw [hk, map_mul, (mem_rootSet.mp hw).2, zero_mul]
  rw [← eval_map_algebraMap, map_f] at hw
  have hw : (f (a : ℂ) b c d).eval w = 0 := hw
  rw [hx] at hw
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hw
  rcases hw with ((h | h) | h) | h <;> rw [h] <;> exact hmem _

/-- `fld.reach.quartic-test.proof`. Let `f = X⁴ + aX³ + bX² + cX + d` have rational coefficients and let
`g = Y³ - bY² + (ac - 4d)Y - (a²d - 4bd + c²)`. (a) If `g` has a rational root, then every real root of
`f` can be constructed. (b) If not, then no irrational real root of `f` can be constructed. -/
theorem quartic_test (a b c d : ℚ) :
    let f : ℚ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
    let g : ℚ[X] := X ^ 3 - C b * X ^ 2 + C (a * c - 4 * d) * X - C (a ^ 2 * d - 4 * b * d + c ^ 2)
    ((∃ y : ℚ, g.eval y = 0) → ∀ z : ℝ, aeval z f = 0 → Marked (.point z 0)) ∧
    ((¬ ∃ y : ℚ, g.eval y = 0) → ∀ z : ℝ, aeval z f = 0 → Irrational z → ¬ Marked (.point z 0)) := by
  refine ⟨fun ⟨_, hy⟩ _ hz => part_a hy hz, fun hg z hz irr h => ?_⟩
  obtain ⟨F, t, hF⟩ := (criterion z).mp h
  exact not_mem_tower (fun y hy => hg ⟨y, hy⟩) hz irr t hF

end

end Arche.Lessons.Next.N3Reach.QuarticTest
