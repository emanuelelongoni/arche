import Arche.Developments.AsManyAsDegree.Claim1
import Arche.Developments.OneCoordinateEach.Claim3
import Arche.Lessons.First.W7Symmetry.Tensor

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim6

/-!
Certificate for the claim `m6` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
problem "Did we choose the same root?".

`40 * π / 180` is the angle of 40 degrees, and `gen ℚ c` is `c` as an element of `ℚ(c)`. A
polynomial `q` in two variables is an element of `MvPolynomial (Fin 2) ℚ`, and `aeval ![x, y] q` is
its value `q(x, y)`.
-/

open IntermediateField TensorProduct Arche.Lessons.First
open IntermediateField.AdjoinSimple (gen)
open Arche.Developments.AsManyAsDegree (Claim1.determined)
open MvPolynomial (aeval)

/-- The roots `ωs` and `ω²s` cannot be told apart by equations with `s`: every
value `q(s, ωs)` that is rational is also the value `q(s, ω²s)`. -/
theorem same_value (q : MvPolynomial (Fin 2) ℚ) {s ω : ℂ} (hs : s ^ 3 = 2)
    (hω : IsPrimitiveRoot ω 3) (k : ℚ) (h : aeval ![s, ω * s] q = (k : ℂ)) :
    aeval ![s, ω ^ 2 * s] q = (k : ℂ) := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h3 := hω.pow_eq_one
  have c1 : (ω * s) ^ 3 = 2 := by rw [mul_pow, h3, hs, one_mul]
  have c2 : (ω ^ 2 * s) ^ 3 = 2 := by
    rw [mul_pow, hs, ← pow_mul, mul_comm 2 3, pow_mul, h3, one_pow, one_mul]
  have n1 : s ≠ ω * s := fun e => hω.ne_one (by norm_num)
    (mul_right_cancel₀ h0 (e.symm.trans (one_mul s).symm))
  have n2 : s ≠ ω ^ 2 * s := fun e => hω.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    (mul_right_cancel₀ h0 (e.symm.trans (one_mul s).symm))
  -- the three roots in the field `ℚ(∛2, ω)`
  have mem {x : ℂ} (hx : x ^ 3 = 2) : x ∈ AllOrNone.Claim3.L :=
    AllOrNone.Claim3.generated ▸ subset_adjoin ℚ _ hx
  let a : AllOrNone.Claim3.L := ⟨s, mem hs⟩
  let b : AllOrNone.Claim3.L := ⟨ω * s, mem c1⟩
  let d : AllOrNone.Claim3.L := ⟨ω ^ 2 * s, mem c2⟩
  obtain ⟨σ, h1, h2⟩ := Claim3.pair_concrete (x := a) (x' := b) (y := a) (y' := d)
    (Subtype.ext hs) (Subtype.ext c1) (Subtype.ext hs) (Subtype.ext c2)
    (fun e => n1 (congrArg Subtype.val e)) (fun e => n2 (congrArg Subtype.val e))
  have down (x y : AllOrNone.Claim3.L) :
      aeval ![(x : ℂ), (y : ℂ)] q = ((aeval ![x, y] q : AllOrNone.Claim3.L) : ℂ) := by
    have e : ![(x : ℂ), (y : ℂ)] = algebraMap AllOrNone.Claim3.L ℂ ∘ ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact MvPolynomial.aeval_algebraMap_apply ℂ ![x, y] q
  have hab : aeval ![a, b] q = algebraMap ℚ AllOrNone.Claim3.L k :=
    Subtype.ext ((down a b).symm.trans h)
  have had : aeval ![a, d] q = algebraMap ℚ AllOrNone.Claim3.L k := by
    have e : ![a, d] = fun i => σ (![a, b] i) := by
      funext i
      fin_cases i
      · exact h1.symm
      · exact h2.symm
    rw [e, ← σ.commutes k, ← hab]
    exact (MvPolynomial.comp_aeval_apply _ σ.toAlgHom q).symm
  exact (down a d).trans (congrArg Subtype.val had)

/-- A homomorphism sends the value of the formula for `e` to the value of the same formula. -/
theorem map_e {R F : Type*} [CommRing R] [Field F] [Algebra ℚ R] [Algebra ℚ F] (ψ : R →ₐ[ℚ] F)
    (s t : R) : ψ ((1 / 9 : ℚ) • ((2 * s ^ 2 + s - 4) * (t ^ 2 + s * t + s ^ 2 - 3))) =
      1 / 9 * ((2 * ψ s ^ 2 + ψ s - 4) * (ψ t ^ 2 + ψ s * ψ t + ψ s ^ 2 - 3)) := by
  simp only [map_smul, map_mul, map_sub, map_add, map_pow, map_ofNat]
  rw [Algebra.smul_def]
  norm_num

/-- The claim `m6`. -/
theorem certificate :
    -- let `c = 2 cos 40°` and `L = ℚ(c)`
    (∀ c : ℝ, c = 2 * Real.cos (40 * Real.pi / 180) →
      ∀ s t e : ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯, s = gen ℚ c ⊗ₜ 1 → t = 1 ⊗ₜ gen ℚ c →
      e = (1 / 9 : ℚ) • ((2 * s ^ 2 + s - 4) * (t ^ 2 + s * t + s ^ 2 - 3)) →
      -- `L` has three automorphisms; `Φ` is the map with `Φ(a ⊗ b) = (a g(b))_g`
      Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 3 ∧
      (∃! Φ : ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯ →ₐ[ℚ] ((ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) → ℚ⟮c⟯),
        ∀ a b g, Φ (a ⊗ₜ b) g = a * g b) ∧
      -- the coordinates of `e`
      ∀ Φ : ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯ →ₐ[ℚ] ((ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) → ℚ⟮c⟯),
        (∀ a b g, Φ (a ⊗ₜ b) g = a * g b) → Φ e 1 = 1 ∧ ∀ g, g ≠ 1 → Φ e g = 0) ∧
    -- let `s` be any complex cube root of 2
    ∀ (q : MvPolynomial (Fin 2) ℚ) (s ω : ℂ), s ^ 3 = 2 →
      ω = Complex.exp (2 * Real.pi * Complex.I / 3) →
      (aeval ![s, ω * s] q = 1 → aeval ![s, ω ^ 2 * s] q = 1) ∧
      ¬ (aeval ![s, ω * s] q = 1 ∧ aeval ![s, ω ^ 2 * s] q = 0) := by
  constructor
  · rintro c hc s t e rfl rfl rfl
    have hroot : c ^ 3 - 3 * c + 1 = 0 := by
      have e := Real.cos_three_mul (40 * Real.pi / 180)
      rw [show 3 * (40 * Real.pi / 180) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three] at e
      rw [hc]
      linear_combination -2 * e
    have hg : gen ℚ c ^ 3 - 3 * gen ℚ c + 1 = 0 := Subtype.ext hroot
    refine ⟨(W7Symmetry.HowMany.step2_three hroot).2,
      ⟨(W7Symmetry.Tensor.Φ ℚ ℚ⟮c⟯).restrictScalars ℚ, W7Symmetry.Tensor.Φ_tmul ℚ ℚ⟮c⟯,
        fun Ψ hΨ => Algebra.TensorProduct.ext' fun a b => funext fun g => hΨ a b g⟩, fun Φ hΦ => ?_⟩
    -- the coordinate of `e` at `g`
    have coord (g : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) :
        Φ ((1 / 9 : ℚ) • ((2 * (gen ℚ c ⊗ₜ 1) ^ 2 + gen ℚ c ⊗ₜ 1 - 4) *
          ((1 ⊗ₜ gen ℚ c) ^ 2 + (gen ℚ c ⊗ₜ 1) * (1 ⊗ₜ gen ℚ c) + (gen ℚ c ⊗ₜ 1) ^ 2 - 3))) g =
        1 / 9 * ((2 * gen ℚ c ^ 2 + gen ℚ c - 4) *
          (g (gen ℚ c) ^ 2 + gen ℚ c * g (gen ℚ c) + gen ℚ c ^ 2 - 3)) := by
      let ψ : ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯ →ₐ[ℚ] ℚ⟮c⟯ := (Pi.evalAlgHom ℚ (fun _ => ℚ⟮c⟯) g).comp Φ
      have h1 : ψ (gen ℚ c ⊗ₜ 1) = gen ℚ c := (hΦ _ _ g).trans (by rw [map_one, mul_one])
      have h2 : ψ (1 ⊗ₜ gen ℚ c) = g (gen ℚ c) := (hΦ _ _ g).trans (one_mul _)
      refine (map_e (R := ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯) (F := ℚ⟮c⟯) ψ _ _).trans ?_
      rw [h1, h2]
    refine ⟨?_, fun g hne => ?_⟩
    · rw [coord, AlgEquiv.one_apply]
      linear_combination (1 / 9 : ℚ⟮c⟯) * (6 * gen ℚ c + 3) * hg
    · -- `c` and `g(c)` are two different roots
      have hne' : g (gen ℚ c) - gen ℚ c ≠ 0 := fun h =>
        hne (Claim1.determined (sub_eq_zero.1 h))
      have hg' : g (gen ℚ c) ^ 3 - 3 * g (gen ℚ c) + 1 = 0 := by
        have h := congrArg g hg
        simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] using h
      have h0 : g (gen ℚ c) ^ 2 + gen ℚ c * g (gen ℚ c) + gen ℚ c ^ 2 - 3 = 0 := by
        apply mul_left_cancel₀ hne'
        linear_combination hg' - hg
      rw [coord, h0, mul_zero, mul_zero]
  · rintro q s ω hs rfl
    have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
      simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have h (h1 : aeval ![s, Complex.exp (2 * Real.pi * Complex.I / 3) * s] q = (1 : ℂ)) :
        aeval ![s, Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * s] q = (1 : ℂ) := by
      have := same_value q hs hω 1 (by rw [h1, Rat.cast_one])
      rwa [Rat.cast_one] at this
    exact ⟨h, fun h2 => one_ne_zero ((h h2.1).symm.trans h2.2)⟩

end Arche.Developments.OneCoordinateEach.Claim6
