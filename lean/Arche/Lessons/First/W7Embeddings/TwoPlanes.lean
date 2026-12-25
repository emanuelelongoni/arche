import Arche.Lessons.First.W7Embeddings.OneRoot
import Mathlib.RingTheory.AdjoinRoot

/-!
# Two copies of the complex numbers

Certifies `fld.embeddings.eg-two-planes`.
-/

namespace Arche.Lessons.First.W7Embeddings.TwoPlanes

open Polynomial IntermediateField W7Extensions.MinimalPolynomial
open Module (finrank)

noncomputable section

/-- The polynomial `X² + 1`. -/
def f : ℝ[X] := X ^ 2 + 1

/-- The polynomial `Y² + Y + 1`. -/
def g : ℝ[X] := X ^ 2 + X + 1

theorem f_deg : f.natDegree = 2 := by unfold f; compute_degree!
theorem g_deg : g.natDegree = 2 := by unfold g; compute_degree!
theorem f_monic : f.Monic := by unfold f; monicity!
theorem g_monic : g.Monic := by unfold g; monicity!

/-- Neither polynomial has a real root. -/
theorem no_real_root (r : ℝ) : f.eval r ≠ 0 ∧ g.eval r ≠ 0 := by
  constructor
  · have : f.eval r = r ^ 2 + 1 := by simp [f]
    rw [this]
    positivity
  · have : g.eval r = (r + 1 / 2) ^ 2 + 3 / 4 := by simp [g]; ring
    rw [this]
    positivity

theorem irreducible {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 2) (hr : ∀ r, p.eval r ≠ 0) :
    Irreducible p := by
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (hd.le.trans (by norm_num))]
  exact Multiset.eq_zero_of_forall_notMem fun r h => hr r (mem_roots'.1 h).2

instance f_irr : Fact (Irreducible f) := ⟨irreducible f_monic f_deg fun r => (no_real_root r).1⟩
instance g_irr : Fact (Irreducible g) := ⟨irreducible g_monic g_deg fun r => (no_real_root r).2⟩

/-- The field `A = ℝ[X]/(X² + 1)`. -/
abbrev A := AdjoinRoot f

/-- The field `B = ℝ[Y]/(Y² + Y + 1)`. -/
abbrev B := AdjoinRoot g

/-- The class of `X`. -/
def x : A := AdjoinRoot.root f

/-- The class of `Y`. -/
def y : B := AdjoinRoot.root g

theorem A_deg : finrank ℝ A = 2 := by
  rw [(AdjoinRoot.powerBasis f_irr.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim, f_deg]

theorem B_deg : finrank ℝ B = 2 := by
  rw [(AdjoinRoot.powerBasis g_irr.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim, g_deg]

theorem x_sq : x ^ 2 = -1 := by
  have h : aeval x (X ^ 2 + 1 : ℝ[X]) = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem y_sq : y ^ 2 = -y - 1 := by
  have h : aeval y (X ^ 2 + X + 1 : ℝ[X]) = 0 :=
    (AdjoinRoot.aeval_eq g).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h

theorem square : (2 * y + 1) ^ 2 = -3 := by
  calc (2 * y + 1) ^ 2 = 4 * y ^ 2 + 4 * y + 1 := by ring
    _ = 4 * (-y - 1) + 4 * y + 1 := by rw [y_sq]
    _ = -3 := by ring

/-- The root `(2y + 1)/√3` of `X² + 1` in `B`. -/
def r : B := (2 * y + 1) / algebraMap ℝ B (√3)

theorem r_sq : r ^ 2 = -1 := by
  have h3 : (algebraMap ℝ B (√3)) ^ 2 = 3 := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have : (3 : B) ≠ 0 := by
    have := (algebraMap ℝ B).injective.ne (show (3 : ℝ) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  rw [r, div_pow, square, h3, div_eq_iff this]
  ring

section Roots
variable {F : Type*} [Field F] [Algebra ℝ F]

omit [Algebra ℝ F] in
/-- One root of `X² + 1` gives both. -/
theorem roots {i : F} (hi : i ^ 2 = -1) (z : F) : z ^ 2 = -1 ↔ z = i ∨ z = -i := by
  rw [← hi, sq_eq_sq_iff_eq_or_eq_neg]

theorem ne_neg {i : F} (hi : i ^ 2 = -1) : i ≠ -i := by
  intro h
  have two : (2 : F) ≠ 0 := by
    have := (algebraMap ℝ F).injective.ne (show (2 : ℝ) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have : i = 0 := (mul_eq_zero.1 (show 2 * i = 0 by linear_combination h)).resolve_left two
  rw [this] at hi
  simp at hi

theorem x_alg : IsAlgebraic ℝ x ∧ minpoly ℝ x = X ^ 2 - C (-1) ∧ finrank ℝ ℝ⟮x⟯ = 2 :=
  OneRoot.square (by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]) (by rw [x_sq]; simp)

theorem fin_A : FiniteDimensional ℝ A := Module.finite_of_finrank_pos (by rw [A_deg]; norm_num)
theorem fin_B : FiniteDimensional ℝ B := Module.finite_of_finrank_pos (by rw [B_deg]; norm_num)

theorem x_top : ℝ⟮x⟯ = ⊤ := by
  have := fin_A
  exact eq_of_le_of_finrank_eq le_top (by rw [x_alg.2.2, finrank_top', A_deg])

/-- An embedding of `A` that fixes `ℝ` is the choice of a root of `X² + 1`, by
`fld.embeddings.one-root`. -/
theorem choice {b : F} (hb : b ^ 2 = -1) :
    ∃! τ : A →+* F, (∀ c, τ (algebraMap ℝ A c) = algebraMap ℝ F c) ∧ τ x = b :=
  OneRoot.generated (algebraMap ℝ F) x_alg.1 x_top (by simp [x_alg.2.1, hb])

omit [Algebra ℝ F] in
theorem image_root (τ : A →+* F) : (τ x) ^ 2 = -1 := by
  rw [← map_pow, x_sq, map_neg, map_one]

/-- An embedding of `A` in a field of degree 2 over `ℝ` is onto. -/
theorem onto (hF : finrank ℝ F = 2) (τ : A →+* F)
    (hτ : ∀ c, τ (algebraMap ℝ A c) = algebraMap ℝ F c) : Function.Bijective τ := by
  have := fin_A
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  let φ : A →ₐ[ℝ] F := { τ with commutes' := hτ }
  exact ⟨τ.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) (A_deg.trans hF.symm)).1 τ.injective⟩

/-- For each root there is exactly one isomorphism with this value. -/
theorem iso (hF : finrank ℝ F = 2) {b : F} (hb : b ^ 2 = -1) : ∃! e : A ≃ₐ[ℝ] F, e x = b := by
  obtain ⟨τ, ⟨h1, h2⟩, uniq⟩ := choice hb
  refine ⟨AlgEquiv.ofCommutes (RingEquiv.ofBijective τ (onto hF τ h1)) h1, h2, fun e he => ?_⟩
  have := uniq e.toRingEquiv.toRingHom ⟨e.commutes, he⟩
  exact AlgEquiv.ext fun z => congrArg (fun ρ : A →+* F => ρ z) this

/-- The automorphism of a field `F` of degree 2 that exchanges the two roots. -/
theorem exchange (hF : finrank ℝ F = 2) {i : F} (hi : i ^ 2 = -1) :
    ∃ c : F ≃ₐ[ℝ] F, c i = -i ∧ c (-i) = i := by
  obtain ⟨e₁, h₁, -⟩ := iso hF hi
  obtain ⟨e₂, h₂, -⟩ := iso hF (b := -i) (by rw [neg_sq, hi])
  have h : (e₁.symm.trans e₂) i = -i := by
    rw [AlgEquiv.trans_apply, ← h₁, e₁.symm_apply_apply, h₂, h₁]
  exact ⟨e₁.symm.trans e₂, h, by rw [map_neg, h, neg_neg]⟩

/-- What is fixed by all automorphisms over `ℝ` does not tell the two roots apart. -/
theorem no_preference (hF : finrank ℝ F = 2) (S : Set F)
    (hS : ∀ (σ : F ≃ₐ[ℝ] F), ∀ z ∈ S, σ z ∈ S) {i : F} (hi : i ^ 2 = -1) : i ∈ S ↔ -i ∈ S := by
  obtain ⟨c, h1, h2⟩ := exchange hF hi
  exact ⟨fun h => h1 ▸ hS c _ h, fun h => h2 ▸ hS c _ h⟩

end Roots

/-- `fld.embeddings.eg-two-planes`. -/
theorem two_planes :
    -- Two fields
    ((∀ r : ℝ, f.eval r ≠ 0 ∧ g.eval r ≠ 0) ∧ IsField A ∧ IsField B ∧
      finrank ℝ A = 2 ∧ finrank ℝ B = 2 ∧ x ^ 2 = -1 ∧ y ^ 2 = -y - 1) ∧
    -- The isomorphisms
    ((∀ b : B, b ^ 2 = -1 → ∃! τ : A →+* B,
        (∀ c, τ (algebraMap ℝ A c) = algebraMap ℝ B c) ∧ τ x = b) ∧
      (∀ τ : A →+* B, (τ x) ^ 2 = -1) ∧
      (∀ τ : A →+* B, (∀ c, τ (algebraMap ℝ A c) = algebraMap ℝ B c) → Function.Bijective τ) ∧
      (2 * y + 1) ^ 2 = -3 ∧
      (∀ b : B, b ^ 2 = -1 ↔ b = (2 * y + 1) / algebraMap ℝ B (√3) ∨
        b = -((2 * y + 1) / algebraMap ℝ B (√3))) ∧
      ∃ e₁ e₂ : A ≃ₐ[ℝ] B, e₁ x = (2 * y + 1) / algebraMap ℝ B (√3) ∧
        e₂ x = -((2 * y + 1) / algebraMap ℝ B (√3)) ∧ e₁ ≠ e₂ ∧ (∀ e, e = e₁ ∨ e = e₂) ∧
        -- No preferred one: the two differ by the automorphism `x ↦ -x`
        ∃ c : A ≃ₐ[ℝ] A, c x = -x ∧ e₂ = c.trans e₁ ∧ e₁ = c.trans e₂) ∧
    ((∀ z : A, z ^ 2 = -1 ↔ z = x ∨ z = -x) ∧ x ≠ -x ∧
      (∃ c : A ≃ₐ[ℝ] A, c x = -x ∧ c (-x) = x) ∧
      (∀ i : B, i ^ 2 = -1 → i ≠ -i ∧ ∃ c : B ≃ₐ[ℝ] B, c i = -i ∧ c (-i) = i) ∧
      (∀ S : Set A, (∀ (σ : A ≃ₐ[ℝ] A), ∀ z ∈ S, σ z ∈ S) → (x ∈ S ↔ -x ∈ S)) ∧
      ∀ S : Set B, (∀ (σ : B ≃ₐ[ℝ] B), ∀ z ∈ S, σ z ∈ S) →
        ∀ i : B, i ^ 2 = -1 → (i ∈ S ↔ -i ∈ S)) := by
  refine ⟨⟨no_real_root, Field.toIsField A, Field.toIsField B, A_deg, B_deg, x_sq, y_sq⟩,
    ⟨fun b hb => choice hb, image_root, onto B_deg, square, roots r_sq, ?_⟩,
    ⟨roots x_sq, ne_neg x_sq, exchange A_deg x_sq,
      fun i hi => ⟨ne_neg hi, exchange B_deg hi⟩, fun S hS => no_preference A_deg S hS x_sq,
      fun S hS i hi => no_preference B_deg S hS hi⟩⟩
  obtain ⟨e₁, h₁, u₁⟩ := iso B_deg r_sq
  obtain ⟨e₂, h₂, u₂⟩ := iso B_deg (b := -r) (by rw [neg_sq, r_sq])
  obtain ⟨c, hc, hc'⟩ := exchange A_deg x_sq
  refine ⟨e₁, e₂, h₁, h₂, fun h => ne_neg r_sq (by rw [h, h₂] at h₁; exact h₁.symm), fun e => ?_, c, hc,
    (u₂ _ ?_).symm, (u₁ _ ?_).symm⟩
  · exact ((roots r_sq _).1 (image_root e.toRingEquiv.toRingHom)).imp (u₁ e) (u₂ e)
  · change e₁ (c x) = -r
    rw [hc, map_neg, h₁]
  · change e₂ (c x) = r
    rw [hc, map_neg, h₂, neg_neg]

end

end Arche.Lessons.First.W7Embeddings.TwoPlanes
