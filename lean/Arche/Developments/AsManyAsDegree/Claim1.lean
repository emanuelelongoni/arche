import Arche.Lessons.First.W7Symmetry.HowMany

set_option autoImplicit false

namespace Arche.Developments.AsManyAsDegree.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.symmetry.torsor.as-many-as-the-degree`, stated in the
opening.

An angle of `d` degrees is the real number `d * π / 180`. The fields are fields of real numbers, and
`gen ℚ a` is `a` as an element of `ℚ(a)`. The automorphisms of `ℚ(a)` are the elements of
`ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯`.
-/

open Polynomial IntermediateField Module Arche.Lessons.First
open IntermediateField.AdjoinSimple (gen)
open Real (cos)

/-- The formula for the cosine of the double angle. -/
theorem double (φ : ℝ) : (2 * cos φ) ^ 2 - 2 = 2 * cos (2 * φ) := by
  rw [Real.cos_two_mul]
  ring

/-! ### Automorphisms and multiples of an angle

These lemmas are also used for the seventeenth part of the circle (`Claim5`). -/

section
variable {F : IntermediateField ℚ ℝ}

/-- The numbers `2`, `g`, `g² - 2`, `g³ - 3g`, …: if `g = 2 cos θ`, these are `2 cos kθ`. -/
noncomputable def multiple (g : F) : ℕ → F
  | 0 => 2
  | 1 => g
  | k + 2 => g * multiple g (k + 1) - multiple g k

/-- The formula `2 cos kθ · 2 cos θ = 2 cos (k+1)θ + 2 cos (k-1)θ`, step by step. -/
theorem multiple_val {g : F} {θ : ℝ} (hg : (g : ℝ) = 2 * cos θ) :
    ∀ k : ℕ, (multiple g k : ℝ) = 2 * cos (k * θ)
  | 0 => by
    have h : ((2 : F) : ℝ) = 2 := map_ofNat (algebraMap F ℝ) 2
    simp [multiple, h]
  | 1 => by simp [multiple, hg]
  | k + 2 => by
    have h1 := multiple_val hg (k + 1)
    have h0 := multiple_val hg k
    have e : (multiple g (k + 2) : ℝ) = g * multiple g (k + 1) - multiple g k := rfl
    have a1 := Real.cos_add ((k + 1 : ℕ) * θ) θ
    have a2 := Real.cos_sub ((k + 1 : ℕ) * θ) θ
    rw [show ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ by push_cast; ring] at a1
    rw [show ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ by push_cast; ring] at a2
    rw [e, h1, h0, hg, a1, a2]
    ring

/-- An automorphism respects the polynomials that give the multiples. -/
theorem map_multiple (σ : F ≃ₐ[ℚ] F) (g : F) : ∀ k : ℕ, σ (multiple g k) = multiple (σ g) k
  | 0 => map_ofNat σ 2
  | 1 => rfl
  | k + 2 => by
    change σ (g * multiple g (k + 1) - multiple g k) = _
    rw [map_sub, map_mul, map_multiple σ g (k + 1), map_multiple σ g k]
    rfl

/-- If `σ` multiplies the angle by `m`, then `σ^j` multiplies it by `m^j`. -/
theorem pow_val (σ : F ≃ₐ[ℚ] F) {g : F} {θ : ℝ} {m : ℕ} (hg : (g : ℝ) = 2 * cos θ)
    (hσ : (σ g : ℝ) = 2 * cos (m * θ)) (j : ℕ) :
    ((σ ^ j) g : ℝ) = 2 * cos ((m ^ j : ℕ) * θ) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    have h : (σ ^ j) g = multiple g (m ^ j) := Subtype.ext (ih.trans (multiple_val hg _).symm)
    rw [pow_succ', AlgEquiv.mul_apply, h, map_multiple, multiple_val hσ]
    congr 2
    push_cast
    ring

end

/-- An automorphism of `K(a)` is determined by the image of `a`. -/
theorem determined {K E : Type*} [Field K] [Field E] [Algebra K E] {a : E} {σ τ : K⟮a⟯ ≃ₐ[K] K⟮a⟯}
    (h : σ (gen K a) = τ (gen K a)) : σ = τ := by
  have h' : σ.toAlgHom = τ.toAlgHom := by
    refine adjoin_algHom_ext K fun x hx => ?_
    obtain rfl : x = a := hx
    exact h
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h' x

/-- If `y ∈ K(a)` is a root of the minimal polynomial of `a`, there is an automorphism with
`a ↦ y`. -/
theorem exists_aut {K E : Type*} [Field K] [Field E] [Algebra K E] {a : E} (ha : IsIntegral K a)
    {y : K⟮a⟯} (hy : aeval y (minpoly K a) = 0) : ∃ σ : K⟮a⟯ ≃ₐ[K] K⟮a⟯, σ (gen K a) = y := by
  have := adjoin.finiteDimensional ha
  obtain ⟨ρ, hρ⟩ := W7Embeddings.Normal.send ha hy
  exact ⟨AlgEquiv.ofBijective ρ (Algebra.IsAlgebraic.algHom_bijective ρ), hρ⟩

/-- The polynomial in the form of the certificate `fld.galois.eg-cubics`. -/
theorem poly_eq : (X ^ 3 - 3 * X + 1 : ℚ[X]) = Arche.Lessons.Galois.Cubics.poly (-3) 1 := by
  have three : (C 3 : ℚ[X]) = 3 := map_ofNat C 3
  simp [Arche.Lessons.Galois.Cubics.poly, sub_eq_add_neg, three]

theorem irreducible : Irreducible (X ^ 3 - 3 * X + 1 : ℚ[X]) :=
  poly_eq ▸ Arche.Lessons.Galois.Cubics.firstIrr

/-- The claim `m1`. -/
theorem certificate :
    -- for `x = 2 cos φ` one has `x² - 2 = 2 cos 2φ`
    (∀ φ : ℝ, (2 * cos φ) ^ 2 - 2 = 2 * cos (2 * φ)) ∧
    ∀ a b d : ℝ, a = 2 * cos (40 * Real.pi / 180) → b = 2 * cos (80 * Real.pi / 180) →
      d = 2 * cos (160 * Real.pi / 180) →
      -- three steps, and one is back
      a ^ 2 - 2 = b ∧ b ^ 2 - 2 = d ∧ d ^ 2 - 2 = a ∧
      -- the three numbers are different, and they are the complex roots of `X³ - 3X + 1`
      a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
      (∀ x : ℂ, x ^ 3 - 3 * x + 1 = 0 ↔ x = a ∨ x = b ∨ x = d) ∧
      Irreducible (X ^ 3 - 3 * X + 1 : ℚ[X]) ∧
      -- `ℚ(a)` has degree 3 and three automorphisms
      finrank ℚ ℚ⟮a⟯ = 3 ∧ Nat.card (ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯) = 3 ∧
      -- one of them sends `a` to `a² - 2`; it is not the identity, and its third power is
      (∃ σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, σ (gen ℚ a) = gen ℚ a ^ 2 - 2 ∧ σ ≠ 1 ∧ σ ^ 3 = 1) ∧
      -- `ℚ(∛2)` has degree 3 and only the identity
      ∀ r : ℝ, r ^ 3 = 2 → finrank ℚ ℚ⟮r⟯ = 3 ∧ ∀ σ : ℚ⟮r⟯ ≃ₐ[ℚ] ℚ⟮r⟯, σ = 1 := by
  refine ⟨double, ?_⟩
  rintro a b d ha hb hd
  have hπ := Real.pi_pos
  have ab : a ^ 2 - 2 = b := by rw [ha, hb, double]; congr 2; ring
  have bd : b ^ 2 - 2 = d := by rw [hb, hd, double]; congr 2; ring
  have da : d ^ 2 - 2 = a := by
    rw [hd, ha, double, ← Real.cos_two_pi_sub]
    congr 2
    ring
  have ltab : b < a := by
    rw [ha, hb]
    exact mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num)
  have ltbd : d < b := by
    rw [hd, hb]
    exact mul_lt_mul_of_pos_left
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) (by norm_num)
  have hroot : a ^ 3 - 3 * a + 1 = 0 := by
    have e := Real.cos_three_mul (40 * Real.pi / 180)
    rw [show 3 * (40 * Real.pi / 180) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three] at e
    rw [ha]
    linear_combination -2 * e
  -- `d` is the third root `-a - (a² - 2)`
  have hd' : d = -a - (a ^ 2 - 2) := by
    rw [← bd, ← ab]
    linear_combination a * hroot
  have hrootc : (a : ℂ) ^ 3 - 3 * a + 1 = 0 := by exact_mod_cast hroot
  obtain ⟨deg, card⟩ := W7Symmetry.HowMany.step2_three hroot
  refine ⟨ab, bd, da, ltab.ne', ltbd.ne', (ltbd.trans ltab).ne', fun x => ?_, irreducible, deg,
    card, ?_, fun r hr => ?_⟩
  · have f : x ^ 3 - 3 * x + 1 = (x - a) * ((x - b) * (x - d)) := by
      rw [hd', ← ab]
      push_cast
      linear_combination (x * (a + 1) - ((a : ℂ) ^ 2 + a - 1)) * hrootc
    rw [f, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  · have mon : (Arche.Lessons.Galois.Cubics.poly (-3 : ℚ) 1).Monic := by
      unfold Arche.Lessons.Galois.Cubics.poly; monicity!
    have root := (W7Symmetry.HowMany.val a).trans hroot
    have hm := (minpoly.eq_of_irreducible_of_monic Arche.Lessons.Galois.Cubics.firstIrr root mon)
    have hg : gen ℚ a ^ 3 - 3 * gen ℚ a + 1 = 0 := Subtype.ext hroot
    obtain ⟨σ, hσ⟩ := exists_aut (a := a) ⟨_, mon, root⟩ (y := gen ℚ a ^ 2 - 2) (by
      rw [← hm]
      exact (W7Symmetry.HowMany.val _).trans (Arche.Lessons.Galois.Cubics.firstExample.2 _ hg))
    refine ⟨σ, hσ, ?_, determined (Subtype.ext ?_)⟩
    · rintro rfl
      exact ltab.ne' (ab ▸ congrArg Subtype.val hσ)
    · rw [pow_val σ (m := 2) (g := gen ℚ a) ha (by
        rw [hσ]; exact ab.trans (hb.trans (by congr 2; push_cast; ring)))]
      change _ = a
      rw [ha, ← Real.cos_two_pi_sub]
      congr 2
      push_cast
      ring
  · obtain rfl : r = W7Symmetry.HowMany.r := (Odd.strictMono_pow (by decide : Odd 3)).injective
      (hr.trans W7Extensions.CubeRoots.root_cube.symm)
    refine ⟨W7Symmetry.HowMany.step2_one.1, fun σ => ?_⟩
    have := (Nat.card_eq_one_iff_unique.mp W7Symmetry.HowMany.step2_one.2).1
    exact Subsingleton.elim _ _

end Arche.Developments.AsManyAsDegree.Claim1
