import Arche.Lessons.FredholmOperators.Index

noncomputable section
open Filter Topology Submodule Module
open scoped InnerProductSpace InnerProduct unitInterval
namespace Arche.Lessons.FredholmOperators.Perturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem index_one : index (1 : H →L[ℂ] H) = 0 := (fredholm_of_isUnit isUnit_one).2

/-- The opening paragraph: an inverse `S` up to finite rank is a Fredholm operator, and its index
is `-ind T`. -/
theorem opening {T : H →L[ℂ] H} (hT : Fredholm T) : ∃ S E E' : H →L[ℂ] H,
    FiniteRank E ∧ FiniteRank E' ∧ S * T = 1 - E ∧ T * S = 1 - E' ∧
    Fredholm S ∧ index S + index T = 0 := by
  obtain ⟨S, a, b, -⟩ := Atkinson.parametrix hT
  have hS : Fredholm S := Atkinson.of_finiteRank b a
  refine ⟨S, 1 - S * T, 1 - T * S, a, b, by abel, by abel, hS, ?_⟩
  rw [← (Index.product hS hT).2]
  have h := (Index.one_add a.neg).2
  rwa [show 1 + -(1 - S * T) = S * T by abel] at h

omit [CompleteSpace H] in
/-- Step 1. An invertible operator plus one of finite rank has the index 0. -/
theorem invertible_add {R F : H →L[ℂ] H} (hR : IsUnit R) (hF : FiniteRank F) :
    Fredholm (R + F) ∧ index (R + F) = 0 := by
  obtain ⟨u, rfl⟩ := hR
  have e : (u : H →L[ℂ] H) + F = u * (1 + (↑u⁻¹ : H →L[ℂ] H) * F) := by
    rw [mul_add, mul_one, ← mul_assoc, u.mul_inv, one_mul]
  obtain ⟨a, i⟩ := fredholm_of_isUnit u.isUnit
  obtain ⟨b, j⟩ := Index.one_add (hF.mul_left (↑u⁻¹ : H →L[ℂ] H))
  obtain ⟨c, k⟩ := Index.product a b
  rw [e]
  exact ⟨c, by rw [k, i, j, add_zero]⟩

/-- Step 2. Compact perturbations. -/
theorem compact {T K : H →L[ℂ] H} (hT : Fredholm T) (hK : Compact K) :
    Fredholm (T + K) ∧ index (T + K) = index T := by
  obtain ⟨S, E, E', hE, hE', l, r, hS, s⟩ := opening hT
  have c : Compact (E - S * K) := hE.compact.sub (hK.clm_comp S)
  have c' : Compact (E' - K * S) := hE'.compact.sub (hK.comp_clm S)
  have e : 1 - S * (T + K) = E - S * K := by rw [mul_add, l]; abel
  have e' : 1 - (T + K) * S = E' - K * S := by rw [add_mul, r]; abel
  have f : Fredholm (T + K) := Atkinson.of_inverses (e ▸ c) (e' ▸ c')
  obtain ⟨R, F, hR, hF, d⟩ := Atkinson.factor c
  have z : index (S * (T + K)) = 0 := by
    rw [show S * (T + K) = R + -F by rw [← sub_eq_add_neg, ← d, ← e]; abel]
    exact (invertible_add hR hF.neg).2
  rw [(Index.product hS f).2] at z
  exact ⟨f, by linarith⟩

/-- Step 3. Small perturbations, with the bound of the text. -/
theorem small {T : H →L[ℂ] H} (hT : Fredholm T) : ∃ S : H →L[ℂ] H,
    ∀ A : H →L[ℂ] H, ‖S‖ * ‖A‖ < 1 → Fredholm (T + A) ∧ index (T + A) = index T := by
  obtain ⟨S, E, E', hE, hE', l, r, hS, s⟩ := opening hT
  refine ⟨S, fun A hA => ?_⟩
  have u : IsUnit (1 + S * A) := isUnit_one_add ((norm_mul_le _ _).trans_lt hA)
  have u' : IsUnit (1 + A * S) :=
    isUnit_one_add ((norm_mul_le _ _).trans_lt (by rwa [mul_comm]))
  have e : S * (T + A) = (1 + S * A) + -E := by rw [mul_add, l]; abel
  have e' : (T + A) * S = (1 + A * S) + -E' := by rw [add_mul, r]; abel
  obtain ⟨a, i⟩ := invertible_add u hE.neg
  obtain ⟨b, -⟩ := invertible_add u' hE'.neg
  rw [← e] at a i
  rw [← e'] at b
  have f : Fredholm (T + A) := by
    constructor
    · have := a.ker
      have le : (T + A).ker ≤ (S * (T + A)).ker := fun x hx =>
        (congrArg S (show (T + A) x = 0 from hx)).trans (map_zero S)
      exact Module.Finite.of_injective (inclusion le) (inclusion_injective le)
    · have := b.coker
      have le : ((T + A) * S).range ≤ (T + A).range := by rintro _ ⟨x, rfl⟩; exact ⟨S x, rfl⟩
      exact Module.Finite.of_surjective (Submodule.factor le) (Submodule.factor_surjective le)
  rw [(Index.product hS f).2] at i
  exact ⟨f, by linarith⟩

/-- Part (b): the bound as a number. -/
theorem radius {T : H →L[ℂ] H} (hT : Fredholm T) : ∃ ε : ℝ, 0 < ε ∧
    ∀ A : H →L[ℂ] H, ‖A‖ < ε → Fredholm (T + A) ∧ index (T + A) = index T := by
  obtain ⟨S, h⟩ := small hT
  by_cases hS : S = 0
  · exact ⟨1, one_pos, fun A _ => h A (by simp [hS])⟩
  · have p : 0 < ‖S‖ := norm_pos_iff.mpr hS
    refine ⟨‖S‖⁻¹, inv_pos.mpr p, fun A hA => h A ?_⟩
    rwa [← lt_inv_mul_iff₀ p, mul_one]

/-- Step 4. The index is locally constant along a path, hence continuous with integer values, and
the intermediate value theorem makes it constant. -/
theorem path (T : I → H →L[ℂ] H) (hc : Continuous T) (hT : ∀ t, Fredholm (T t)) (s t : I) :
    index (T s) = index (T t) := by
  have cont : Continuous fun t => (index (T t) : ℝ) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨ε, hε, h⟩ := radius (hT t)
    have near : ∀ᶠ r in 𝓝 t, ‖T r - T t‖ < ε := by
      filter_upwards [hc.continuousAt (Metric.ball_mem_nhds (T t) hε)] with r hr
      rwa [← dist_eq_norm_sub]
    refine continuousAt_const.congr (f := fun _ => (index (T t) : ℝ)) ?_
    filter_upwards [near] with r hr
    have h := (h _ hr).2
    rw [add_sub_cancel] at h
    exact_mod_cast h.symm
  have key (s t : I) : ¬ index (T s) < index (T t) := by
    intro lt
    have lt' : (index (T s) : ℝ) + 1 ≤ index (T t) := by exact_mod_cast lt
    -- a number between two consecutive integers would be a value
    obtain ⟨r, hr⟩ := intermediate_value_univ s t cont
      (show (index (T s) : ℝ) + 1 / 2 ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    have h₁ : (index (T s) : ℝ) < index (T r) := by dsimp only at hr; linarith
    have h₂ : (index (T r) : ℝ) < index (T s) + 1 := by dsimp only at hr; linarith
    have h₁' : index (T s) < index (T r) := by exact_mod_cast h₁
    have h₂' : index (T r) < index (T s) + 1 := by exact_mod_cast h₂
    omega
  exact le_antisymm (not_lt.mp (key t s)) (not_lt.mp (key s t))

/-- ana.fredholm.perturbation.proof, parts (a), (b) and (c). -/
theorem perturbation :
    (∀ T : H →L[ℂ] H, Fredholm T →
      (∀ K : H →L[ℂ] H, Compact K → Fredholm (T + K) ∧ index (T + K) = index T) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ A : H →L[ℂ] H, ‖A‖ < ε → Fredholm (T + A) ∧ index (T + A) = index T) ∧
    (∀ T : I → H →L[ℂ] H, Continuous T → (∀ t, Fredholm (T t)) → index (T 0) = index (T 1)) :=
  ⟨fun _ h => ⟨fun _ => compact h, radius h⟩, fun T c h => path T c h 0 1⟩

end Arche.Lessons.FredholmOperators.Perturbation
