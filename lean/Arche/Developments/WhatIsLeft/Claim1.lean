import Arche.Developments.WhichPermutations.Claim1

set_option autoImplicit false

namespace Arche.Developments.WhatIsLeft.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.symmetry.larger-base.what-is-left`, stated in the
opening.

`root c` is the list `c`, `ic`, `-c`, `-ic` of the four roots of `X⁴ - 2`
(`WhichPermutations.Claim1`), numbered by `Fin 4`, and a permutation of the roots is a permutation
of the places 0, 1, 2, 3. An equation between the roots with real coefficients is `P(r₀, …, r₃) = 0`
for a polynomial `P` in four variables with real coefficients.
-/

open IntermediateField Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Symmetry
open Arche.Developments.WhichPermutations.Claim1
open Complex (I)
open MvPolynomial (aeval)

section
variable {c : ℝ} (hpos : 0 < c) (hc : c ^ 4 = 2)

include hc

/-- The real numbers in `ℚ(c, i)` form a field between `ℚ(c)`, of degree 4, and `ℚ(c, i)`, of degree
8. It is not the whole field, because `i` is not real. So it is `ℚ(c)`. -/
theorem real_part {x : ℂ} (hx : x ∈ ℚ⟮(c : ℂ), I⟯) (h : x.im = 0) : x ∈ ℚ⟮(c : ℂ)⟯ := by
  let R : IntermediateField ℚ ℂ := ℚ⟮(c : ℂ), I⟯ ⊓ (Complex.ofRealAm.restrictScalars ℚ).fieldRange
  have h8 := FourthRoot.closure_degree hc
  have h4 := FourthRoot.degree hc
  have fL : FiniteDimensional ℚ ℚ⟮(c : ℂ), I⟯ := FiniteDimensional.of_finrank_pos (by omega)
  have hle : R ≤ ℚ⟮(c : ℂ), I⟯ := inf_le_left
  have hge : ℚ⟮(c : ℂ)⟯ ≤ R := le_inf FourthRoot.le_closure (adjoin_simple_le_iff.mpr ⟨c, rfl⟩)
  have fR : FiniteDimensional ℚ R :=
    FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion hle).injective
  have d1 := finrank_dvd_of_le_right hle
  have d2 := finrank_dvd_of_le_right hge
  have ne : Module.finrank ℚ R ≠ 8 := fun e => by
    have hI : I ∈ R := by
      rw [eq_of_le_of_finrank_eq hle (e.trans h8.symm)]
      exact subset_adjoin ℚ _ (by simp)
    obtain ⟨y, hy⟩ := hI.2
    have : ((y : ℝ) : ℂ) = I := hy
    simpa using congrArg Complex.im this
  rw [h8] at d1
  rw [h4] at d2
  have le := Nat.le_of_dvd (by norm_num) d1
  have e : Module.finrank ℚ R = 4 := by
    generalize Module.finrank ℚ R = d at *
    interval_cases d <;> omega
  rw [eq_of_le_of_finrank_eq hge (h4.trans e.symm)]
  exact ⟨hx, x.re, Complex.ext rfl (by simp [h])⟩

end

/-- The exchange of `ic` and `-ic` is the complex conjugation on the roots. -/
theorem root_conj (c : ℝ) (i : Fin 4) :
    root c (Equiv.swap 1 3 i) = Complex.conjAe (root c i) := by
  fin_cases i
  · exact (Complex.conj_ofReal c).symm
  · change -(I * c) = (starRingEnd ℂ) (I * c)
    simp
  · change -(c : ℂ) = (starRingEnd ℂ) (-c)
    simp
  · change I * (c : ℂ) = (starRingEnd ℂ) (-(I * c))
    simp

/-- A permutation that fixes the place 0 and the place 2 is one of two. -/
theorem two_left : ∀ π : Equiv.Perm (Fin 4), π 0 = 0 → π 2 = 2 → π = 1 ∨ π = Equiv.swap 1 3 := by
  decide

/-- The claim `m1`. -/
theorem certificate :
    -- there is exactly one positive real number `c` with `c⁴ = 2`
    (∃! c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧
    ∀ c : ℝ, 0 < c → c ^ 4 = 2 → ∀ L : IntermediateField ℚ ℂ, L = ℚ⟮(c : ℂ), I⟯ →
      -- the numbers of `L` that are real form the field `ℚ(c)`
      (∀ x : ℂ, (x ∈ L ∧ ∃ r : ℝ, x = r) ↔ x ∈ ℚ⟮(c : ℂ)⟯) ∧
      -- `L` has eight automorphisms; `τ` is the restriction of the complex conjugation
      Nat.card (L ≃ₐ[ℚ] L) = 8 ∧
      (∃ τ : L ≃ₐ[ℚ] L, (∀ x, (τ x : ℂ) = (starRingEnd ℂ) x) ∧ τ ≠ 1 ∧
        -- exactly the identity and `τ` fix `c`
        ∀ σ : L ≃ₐ[ℚ] L, (∀ x : L, (x : ℂ) = c → σ x = x) ↔ σ = 1 ∨ σ = τ) ∧
      -- and an automorphism fixes `c` exactly if it is the restriction of one of `ℂ` over `ℝ`
      (∀ σ : L ≃ₐ[ℚ] L, (∀ x : L, (x : ℂ) = c → σ x = x) ↔
        ∃ φ : ℂ ≃ₐ[ℝ] ℂ, ∀ x : L, (σ x : ℂ) = φ x) ∧
      -- the four numbers are the roots of `X⁴ - 2`, and they are different
      (∀ x : ℂ, x ^ 4 = 2 ↔ ∃ i, x = root c i) ∧ Function.Injective (root c) ∧
      -- a permutation keeps all equations between the roots with real coefficients exactly if it is
      -- the identity or the exchange of `ic` and `-ic`
      root c 1 = I * c ∧ root c 3 = -(I * c) ∧
      ∀ π : Equiv.Perm (Fin 4),
        (∀ P : MvPolynomial (Fin 4) ℝ,
          aeval (root c) P = 0 → aeval (fun i => root c (π i)) P = 0) ↔
        π = 1 ∨ π = Equiv.swap 1 3 := by
  refine ⟨WhichPermutations.Claim1.certificate.1, ?_⟩
  rintro c hpos hc L rfl
  obtain ⟨τ, ⟨⟨hτc, hτi⟩, hτ, -⟩, -⟩ := Square.reflection hpos hc
  have hi0 : Square.iL c ≠ 0 := fun h => by simpa [h] using Square.iL_sq c
  have fixc (σ : Square.L c ≃ₐ[ℚ] Square.L c) :
      (∀ x : Square.L c, (x : ℂ) = c → σ x = x) ↔ σ (Square.cL c) = Square.cL c := by
    refine ⟨fun h => h _ rfl, fun h x hx => ?_⟩
    rwa [show x = Square.cL c from Subtype.ext hx]
  have two (σ : Square.L c ≃ₐ[ℚ] Square.L c) :
      (∀ x : Square.L c, (x : ℂ) = c → σ x = x) ↔ σ = 1 ∨ σ = τ := by
    rw [fixc]
    constructor
    · intro h
      -- the image of `i` is `i` or `-i`
      have hs : σ (Square.iL c) ^ 2 = Square.iL c ^ 2 := by
        rw [← map_pow, Square.iL_sq, map_neg, map_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h'
      · exact Or.inl (Square.determined h h')
      · exact Or.inr (Square.determined (h.trans hτc.symm) (h'.trans hτi.symm))
    · rintro (rfl | rfl)
      exacts [rfl, hτc]
  refine ⟨fun x => ⟨?_, fun h => ⟨FourthRoot.le_closure h, x.re, ?_⟩⟩, Square.card_aut hpos hc,
    ⟨τ, hτ, ?_, two⟩, fun σ => ⟨fun h => ?_, ?_⟩, fun x => ?_, root_injective hpos, rfl, rfl,
    fun π => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨h, r, rfl⟩
    exact real_part hc h (Complex.ofReal_im r)
  · exact Complex.ext rfl (by simp [FourthRoot.real_of_mem h])
  · rintro rfl
    exact hi0 (self_eq_neg.mp hτi)
  · rcases (two σ).mp h with rfl | rfl
    · exact ⟨AlgEquiv.refl, fun _ => rfl⟩
    · exact ⟨Complex.conjAe, hτ⟩
  · rintro ⟨φ, hφ⟩ x hx
    refine Subtype.ext ((hφ x).trans ?_)
    rw [hx]
    exact φ.commutes c
  · rw [(WhichPermutations.Claim1.certificate.2 c hpos hc).1]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr rfl))]
  · -- the equation `r₀ - c = 0` and the equation `r₀ + r₂ = 0`
    have h0 := h (MvPolynomial.X 0 - MvPolynomial.C c) (by simp [root])
    have h2 := h (MvPolynomial.X 0 + MvPolynomial.X 2) (by simp [root])
    simp only [map_add, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h0 h2
    have e0 : π 0 = 0 := root_injective hpos (sub_eq_zero.mp h0)
    exact two_left π e0 (((sum_zero hpos _ _).mp h2).trans (by rw [e0]; rfl))
  · rintro (rfl | rfl) P hP
    · exact hP
    · simp only [root_conj]
      have h := MvPolynomial.comp_aeval_apply (f := root c) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) P
      rw [hP, map_zero] at h
      exact h.symm

end Arche.Developments.WhatIsLeft.Claim1
