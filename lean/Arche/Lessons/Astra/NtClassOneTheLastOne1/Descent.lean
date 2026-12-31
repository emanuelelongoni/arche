import Arche.Lessons.Astra.NtClassOneTheLastOne1.Fields
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Descent
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open Polynomial IntermediateField Arche.Lessons.Astra.NtClassOneTheLastOne1.Cubic
open scoped ComplexConjugate

variable {p : ℕ} {j : ℤ}

lemma fixed {x y : ℂ} (h : ∀ σ : Sym, σ x = x → σ y = y) : y ∈ ℚ⟮x⟯ := by
  obtain ⟨a,ha⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed
    (K := ↥ℚ⟮x⟯) y).mpr fun σ => h σ.toRingEquiv (σ.commutes (AdjoinSimple.gen ℚ x))
  exact ha ▸ a.property

lemma pm_delta (σ : Sym) (p : ℕ) : σ (delta p) = delta p ∨ σ (delta p) = -delta p := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, delta_sq, map_neg, map_natCast]

/-- The irreducible cubic over K gives a symmetry over K moving x to t. -/
lemma move (hj : (j:ℝ) < -15^3) (h : PrimeData p) {x : ℂ} {t : ℝ}
    (hx : (x-16)^3 = (j:ℂ)*x) (ht : (t-16)^3 = (j:ℝ)*t) :
    ∃ σ : Sym, σ (delta p) = delta p ∧ σ x = t := by
  have hi := Fields.integral_root p hx
  let _ := adjoin.finiteDimensional hi
  let r : {u // u ∈ (minpoly (quad p) x).aroots ℂ} := ⟨t, by
    rw [Fields.minpoly_root h hj hx]
    exact mem_aroots.mpr ⟨(Cubic.monic _ j).ne_zero,
      Fields.aeval_root p (by exact_mod_cast ht)⟩⟩
  let f := (algHomAdjoinIntegralEquiv (quad p) hi).symm r
  obtain ⟨σ,hσ⟩ := (Fields.RootField p x).exists_algEquiv_apply_eq_of_isAlgebraic f
  exact ⟨σ.toRingEquiv,σ.commutes (AdjoinSimple.gen ℚ (delta p)),
    (hσ (AdjoinSimple.gen (quad p) x)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen (quad p) hi r)⟩

lemma real_descent {t : ℝ} (hj : (j:ℝ) < -15^3) (h : PrimeData p)
    (ht : (t-16)^3 = (j:ℝ)*t) (ht0 : 0 < t)
    {w : ℂ} (h4 : w^4 = t)
    (hw : ∀ τ : Sym, τ (delta p) = delta p → τ t = t → τ w = w) :
    w ∈ ℚ⟮(t:ℂ)⟯ := by
  have hc : conj (delta p) = -delta p := by simp [delta]
  have hu (σ : Sym) (hσ : σ (delta p) = -delta p) (he : σ t = t) :
      σ w = conj w := by
    have hh := hw (σ.trans Complex.conjAe.toRingEquiv)
      (by change conj (σ (delta p)) = _; rw [hσ, map_neg, hc, neg_neg])
      (by change conj (σ t) = _; rw [he, Complex.conj_ofReal])
    change conj (σ w) = w at hh
    simpa using congrArg (starRingEnd ℂ) hh
  have hr : (w^2)^2 = (↑(Real.sqrt t):ℂ)^2 := by
    rw [← pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt ht0.le]
    exact h4
  have hs : conj w ^ 2 = w^2 := by
    rw [← map_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with hl|hl <;> simp [hl]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · apply fixed
    intro σ ht
    rcases pm_delta σ p with h|h
    · exact hw σ h ht
    · exact (hu σ h ht).trans he
  · have hy : w / delta p ∈ ℚ⟮(t:ℂ)⟯ := by
      apply fixed
      intro σ ht
      rw [map_div₀]
      rcases pm_delta σ p with h|h
      · rw [hw σ h ht,h]
      · rw [hu σ h ht,h,he,neg_div_neg_eq]
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast h.prime.ne_zero
    exfalso
    refine norm_obstruction h.prime hj (by exact_mod_cast ht) hy ?_
    rw [div_pow, h4, show delta p^4 = (delta p^2)^2 by ring, delta_sq, neg_sq]
    field_simp

/-- Return from the embedded field in ℂ to the real field ℚ(t). -/
lemma over_reals {t : ℝ} (hd : Module.finrank ℚ ℚ⟮(t:ℂ)⟯ = 3)
    {w : ℂ} (hw : w ∈ ℚ⟮(t:ℂ)⟯) (h4 : w^4 = (t:ℂ)) :
    Module.finrank ℚ ℚ⟮t⟯ = 3 ∧ ∃ x ∈ ℚ⟮t⟯, x^4 = t := by
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom
  have he : ℚ⟮t⟯.map f = ℚ⟮(t:ℂ)⟯ := by rw [adjoin_map, Set.image_singleton]; rfl
  rw [← he] at hd hw
  obtain ⟨x,hx,rfl⟩ := (mem_map _).mp hw
  refine ⟨(ℚ⟮t⟯.equivMap f).toLinearEquiv.finrank_eq.trans hd, x,hx,?_⟩
  apply f.injective
  rw [map_pow]
  exact h4

theorem descend (h : PrimeData p) (hj : (j:ℝ) < -15^3) {x : ℂ}
    (hx : (x-16)^3 = (j:ℂ)*x)
    (M : IntermediateField (quad p) ℂ) (hM : M = Fields.RootField p x)
    (stable : ∀ σ : Sym, σ (delta p) = delta p → ∀ u ∈ M, σ u ∈ M)
    (hfix : ∃ w ∈ M, w^4 = x) :
    ∃ t : ℝ, (t-16)^3 = (j:ℝ)*t ∧ 0 < t ∧ t < 1 ∧
      (∀ y : ℝ, (y-16)^3 = (j:ℝ)*y → y = t) ∧ Module.finrank ℚ ℚ⟮t⟯ = 3 ∧
      ∃ w ∈ ℚ⟮t⟯, w^4 = t := by
  obtain ⟨t,ht,ht0,ht1,hu⟩ := real_root hj
  obtain ⟨σ,hs,hm⟩ := move hj h hx ht
  obtain ⟨w,hf,hw⟩ := hfix
  have h4 : σ w ^ 4 = t := by rw [← map_pow, hw, hm]
  have hin : (t:ℂ) ∈ M := by
    rw [← hm]
    exact stable σ hs _ (by rw [hM]; exact mem_adjoin_simple_self _ _)
  have hm3 : Module.finrank (quad p) M = 3 := by rw [hM, Fields.rank h hj hx]
  let _ := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank (quad p) M by omega)
  have hv : Fields.RootField p t = M := by
    apply IntermediateField.eq_of_le_of_finrank_eq
    · exact IntermediateField.adjoin_le_iff.mpr (singleton_subset_iff.mpr hin)
    rw [hm3,Fields.rank h hj (by exact_mod_cast ht)]
  have hwM : σ w ∈ Fields.RootField p t := by rw [hv]; exact stable σ hs _ hf
  refine ⟨t,ht,ht0,ht1,hu,over_reals (rank hj (by exact_mod_cast ht))
    (real_descent hj h ht ht0 h4 ?_) h4⟩
  exact fun τ hd e => Fields.fixed_mem hwM τ (by simp [om,map_ofNat,hd]) e
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Descent

