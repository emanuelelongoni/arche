import Arche.Lessons.Transcendental.FunctionDegree

/-! The automorphisms of the field of rational functions in one variable. -/

namespace Arche.Lessons.Transcendental.Moebius
open Polynomial IntermediateField Module FunctionDegree

variable {K : Type*} [Field K]

/-- The function `(ax+b)/(cx+d)`. -/
noncomputable def mob (a b c d : K) : RatFunc K := frac (C a * X + C b) (C c * X + C d)

/-- Step 1: every `r` that is not constant is the image of `x` under exactly one homomorphism. -/
theorem existsUnique_hom {r : RatFunc K} (hK : r ∉ (algebraMap K (RatFunc K)).range) :
    ∃! σ : RatFunc K →ₐ[K] RatFunc K, σ RatFunc.X = r := by
  obtain ⟨p, q, hq, hpq, hr⟩ := exists_lowest r
  have inj : Function.Injective (aeval r : K[X] →ₐ[K] RatFunc K) :=
    transcendental_iff_injective.mp (transcendental_r hq hr hK)
  have h0 : nonZeroDivisors K[X] ≤ (nonZeroDivisors (RatFunc K)).comap (aeval r : K[X] →ₐ[K] _) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ inj
  refine ⟨RatFunc.liftAlgHom (aeval r) h0, ?_, fun σ hσ => ?_⟩
  · have := RatFunc.liftAlgHom_apply_div (φ := (aeval r : K[X] →ₐ[K] RatFunc K)) h0 X 1
    simpa using this
  · -- the value on a fraction `f/g` is `f(r)/g(r)`
    have key (τ : RatFunc K →ₐ[K] RatFunc K) (hτ : τ RatFunc.X = r) (z : RatFunc K) :
        τ z = aeval r z.num / aeval r z.denom := by
      have hz (f : K[X]) : τ (algebraMap K[X] (RatFunc K) f) = aeval r f := by
        rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algHom_apply, hτ]
      conv_lhs => rw [← z.num_div_denom]
      rw [map_div₀, hz, hz]
    refine AlgHom.ext fun z => ?_
    rw [key σ hσ, key _ ?_ z]
    have := RatFunc.liftAlgHom_apply_div (φ := (aeval r : K[X] →ₐ[K] RatFunc K)) h0 X 1
    simpa using this

/-- Step 1: the image of `x` under an automorphism is not constant. -/
lemma image_X (σ : RatFunc K ≃ₐ[K] RatFunc K) :
    σ RatFunc.X ∉ (algebraMap K (RatFunc K)).range := by
  rintro ⟨c, hc⟩
  have hX : (algebraMap K (RatFunc K) c) = RatFunc.X := σ.injective (by rw [σ.commutes, hc])
  exact transcendental_X (hX ▸ isAlgebraic_algebraMap c)

/-- Step 2: the image of `σ` is `K(σ x)`. -/
lemma fieldRange_eq (σ : RatFunc K →ₐ[K] RatFunc K) : σ.fieldRange = K⟮σ RatFunc.X⟯ := by
  have h := adjoin_map K {(RatFunc.X : RatFunc K)} σ
  rw [Set.image_singleton] at h
  rw [← h, AlgHom.fieldRange_eq_map]
  congr 1
  refine (eq_top_iff.mpr fun z _ => (mem_adjoin_simple_iff K z).mpr ⟨z.num, z.denom, ?_⟩).symm
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.num_div_denom]

/-- Step 2: `σ` is surjective exactly if `σ x` has degree one in lowest terms. -/
lemma surjective_iff (σ : RatFunc K →ₐ[K] RatFunc K) {p q : K[X]} (hq : q ≠ 0)
    (hpq : IsCoprime p q) (hσ : σ RatFunc.X = frac p q)
    (hK : frac p q ∉ (algebraMap K (RatFunc K)).range) :
    Function.Surjective σ ↔ max p.natDegree q.natDegree = 1 := by
  rw [← (function_degree p q hq (fun d hp hq' =>
      natDegree_eq_zero_of_isUnit (hpq.isUnit_of_dvd' hp hq')) hK).2.2, IntermediateField.finrank_eq_one_iff_eq_top,
    ← hσ, ← fieldRange_eq, ← AlgHom.fieldRange_eq_top]

/-- Step 2: `ad - bc ≠ 0` exactly if `ax+b` and `cx+d` are in lowest terms of degree one. -/
lemma det_iff (a b c d : K) : a * d - b * c ≠ 0 ↔
    IsCoprime (C a * X + C b) (C c * X + C d) ∧ C c * X + C d ≠ 0 ∧ ¬ (a = 0 ∧ c = 0) := by
  have comb : C c * (C a * X + C b) - C a * (C c * X + C d) = C (b * c - a * d) := by
    simp only [C_sub, C_mul]; ring
  constructor
  · intro h
    have h' : b * c - a * d ≠ 0 := fun e => h (by rw [← neg_sub, e, neg_zero])
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨C (b * c - a * d)⁻¹ * C c, -(C (b * c - a * d)⁻¹ * C a), ?_⟩
      rw [neg_mul, ← sub_eq_add_neg, mul_assoc, mul_assoc, ← mul_sub, comb, ← C_mul,
        inv_mul_cancel₀ h', C_1]
    · intro e
      have h1 := congrArg (fun f : K[X] => f.coeff 1) e
      have h0 := congrArg (fun f : K[X] => f.coeff 0) e
      simp at h1 h0
      exact h (by rw [h1, h0]; ring)
    · rintro ⟨rfl, rfl⟩; exact h (by ring)
  · rintro ⟨hc, h0, hac⟩ e
    have e' : C c * (C a * X + C b) = C a * (C c * X + C d) := by
      rw [← sub_eq_zero, comb, ← neg_sub, e, neg_zero, C_0]
    by_cases c0 : c = 0
    · -- then `a ≠ 0` and `q = 0`
      have a0 : a ≠ 0 := fun h => hac ⟨h, c0⟩
      rw [c0, C_0, zero_mul, eq_comm, mul_eq_zero] at e'
      rw [c0, C_0] at h0
      exact e'.elim (fun h => a0 (C_eq_zero.mp h)) h0
    · -- then `p = (a/c) q`, and `q` is a common divisor of degree one
      have dvd : C c * X + C d ∣ C a * X + C b := by
        refine ⟨C (a / c), ?_⟩
        have : C c * (C a * X + C b) = C c * ((C c * X + C d) * C (a / c)) := by
          rw [e', mul_comm (C c * X + C d), ← mul_assoc, ← C_mul, mul_div_cancel₀ _ c0]
        exact mul_left_cancel₀ (C_ne_zero.mpr c0) this
      have := natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd' dvd dvd_rfl)
      rw [natDegree_linear c0] at this
      exact one_ne_zero this

/-- For `ad - bc ≠ 0` the degree is one. -/
lemma natDegree_max {a b c d : K} (h : ¬ (a = 0 ∧ c = 0)) :
    max (C a * X + C b).natDegree (C c * X + C d).natDegree = 1 := by
  apply le_antisymm (max_le natDegree_linear_le natDegree_linear_le)
  by_cases ha : a = 0
  · exact (natDegree_linear (b := d) fun hc => h ⟨ha, hc⟩).ge.trans (le_max_right _ _)
  · exact (natDegree_linear (b := b) ha).ge.trans (le_max_left _ _)

/-- A fraction in lowest terms of degree one is not constant. -/
lemma mob_not_const {a b c d : K} (h : a * d - b * c ≠ 0) :
    mob a b c d ∉ (algebraMap K (RatFunc K)).range := by
  obtain ⟨-, h0, -⟩ := (det_iff a b c d).mp h
  rintro ⟨k, hk⟩
  rw [mob, frac, eq_div_iff (RatFunc.algebraMap_ne_zero h0),
    IsScalarTower.algebraMap_apply K K[X] (RatFunc K), algebraMap_eq, ← map_mul] at hk
  have e := RatFunc.algebraMap_injective K hk
  have h1 := congrArg (fun f : K[X] => f.coeff 1) e
  have h2 := congrArg (fun f : K[X] => f.coeff 0) e
  simp at h1 h2
  exact h (by rw [← h1, ← h2]; ring)

/-- Step 3: two fractions `(ax+b)/(cx+d)` agree exactly if the coefficients are proportional. -/
lemma mob_eq_iff {a b c d a' b' c' d' : K} (h : a * d - b * c ≠ 0) (h' : a' * d' - b' * c' ≠ 0) :
    mob a' b' c' d' = mob a b c d ↔
      ∃ l : K, l ≠ 0 ∧ a' = l * a ∧ b' = l * b ∧ c' = l * c ∧ d' = l * d := by
  obtain ⟨hpq, h0, -⟩ := (det_iff a b c d).mp h
  obtain ⟨hpq', h0', -⟩ := (det_iff a' b' c' d').mp h'
  constructor
  · intro e
    rw [mob, mob, frac, frac, div_eq_div_iff (RatFunc.algebraMap_ne_zero h0')
      (RatFunc.algebraMap_ne_zero h0), ← map_mul, ← map_mul] at e
    have e := RatFunc.algebraMap_injective K e
    have d1 : C c * X + C d ∣ C c' * X + C d' :=
      hpq.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ e)
    have d2 : C c' * X + C d' ∣ C c * X + C d :=
      hpq'.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ (by rw [← e]))
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd d1 d2
    obtain ⟨l, hl, hlu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hlu] at hu
    have hp : C a' * X + C b' = (C a * X + C b) * C l := by
      refine mul_right_cancel₀ h0 ?_
      rw [e, ← hu]; ring
    have coef {s t s' t' : K} (e : (C s * X + C t) * C l = C s' * X + C t') :
        s' = l * s ∧ t' = l * t := by
      have h1 := congrArg (fun f : K[X] => f.coeff 1) e
      have h2 := congrArg (fun f : K[X] => f.coeff 0) e
      simp at h1 h2
      exact ⟨by rw [← h1, mul_comm], by rw [← h2, mul_comm]⟩
    exact ⟨l, hl.ne_zero, (coef hp.symm).1, (coef hp.symm).2, (coef hu).1, (coef hu).2⟩
  · rintro ⟨l, hl, rfl, rfl, rfl, rfl⟩
    have hf (s t : K) : C (l * s) * X + C (l * t) = C l * (C s * X + C t) := by
      simp only [C_mul]; ring
    rw [mob, mob, frac, frac, hf, hf, map_mul, map_mul, mul_div_mul_left]
    exact RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hl)

/-- `x.fld.transcendental.moebius.solution`. The automorphisms of `K(x)` over `K` are the maps with
`x ↦ (ax+b)/(cx+d)` and `ad - bc ≠ 0`. Two of them are equal exactly if the coefficients are
proportional. -/
theorem automorphisms :
    (∀ σ : RatFunc K ≃ₐ[K] RatFunc K, ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      σ RatFunc.X = mob a b c d) ∧
    (∀ a b c d : K, a * d - b * c ≠ 0 →
      ∃! σ : RatFunc K ≃ₐ[K] RatFunc K, σ RatFunc.X = mob a b c d) ∧
    (∀ (a b c d a' b' c' d' : K) (σ σ' : RatFunc K ≃ₐ[K] RatFunc K),
      a * d - b * c ≠ 0 → a' * d' - b' * c' ≠ 0 →
      σ RatFunc.X = mob a b c d → σ' RatFunc.X = mob a' b' c' d' →
      (σ' = σ ↔ ∃ l : K, l ≠ 0 ∧ a' = l * a ∧ b' = l * b ∧ c' = l * c ∧ d' = l * d)) := by
  have ext (σ τ : RatFunc K ≃ₐ[K] RatFunc K) (h : σ RatFunc.X = τ RatFunc.X) : σ = τ := by
    have := (existsUnique_hom (image_X τ)).unique (y₁ := (σ : _ →ₐ[K] _)) (y₂ := (τ : _ →ₐ[K] _)) h rfl
    exact AlgEquiv.ext fun z => DFunLike.congr_fun this z
  refine ⟨fun σ => ?_, fun a b c d h => ?_, fun a b c d a' b' c' d' σ σ' h h' hσ hσ' => ?_⟩
  · obtain ⟨p, q, hq, hpq, hr⟩ := exists_lowest (σ RatFunc.X)
    have deg := (surjective_iff (σ : _ →ₐ[K] _) hq hpq hr (hr ▸ image_X σ)).mp σ.surjective
    have hp1 := eq_X_add_C_of_natDegree_le_one ((le_max_left _ _).trans deg.le)
    have hq1 := eq_X_add_C_of_natDegree_le_one ((le_max_right _ _).trans deg.le)
    refine ⟨p.coeff 1, p.coeff 0, q.coeff 1, q.coeff 0, (det_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← hp1, ← hq1]; exact hpq
    · rw [← hq1]; exact hq
    · rintro ⟨h1, h2⟩
      rw [h1, C_0, zero_mul, zero_add] at hp1
      rw [h2, C_0, zero_mul, zero_add] at hq1
      rw [hp1, hq1, natDegree_C, natDegree_C] at deg
      exact absurd deg (by simp)
    · rw [mob, ← hp1, ← hq1, hr]
  · obtain ⟨hpq, h0, hac⟩ := (det_iff a b c d).mp h
    obtain ⟨σ, hσ, -⟩ := existsUnique_hom (mob_not_const h)
    have surj := (surjective_iff σ h0 hpq hσ (mob_not_const h)).mpr (natDegree_max hac)
    let e := AlgEquiv.ofBijective σ ⟨σ.toRingHom.injective, surj⟩
    exact ⟨e, hσ, fun τ hτ => ext τ e (hτ.trans hσ.symm)⟩
  · rw [← mob_eq_iff h h', ← hσ, ← hσ']
    exact ⟨fun e => by rw [e], ext σ' σ⟩

end Arche.Lessons.Transcendental.Moebius
