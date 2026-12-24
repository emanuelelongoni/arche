import Arche.Lessons.Adeles.StrongApproximation

/-!
# Lifting matrices of determinant one modulo a number

At each prime one entry can be corrected, and strong approximation finds one matrix for all
primes.
-/

open Set Filter Topology IsDedekindDomain NumberField Matrix
open scoped RestrictedProduct
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.StrongApproximation
noncomputable section
namespace Arche.Lessons.Adeles.SlTwo

/-- The rational numbers in the completion at a prime number. -/
abbrev emb (v : FinPlace ℚ) : ℚ →+* v.adicCompletion ℚ := FinitePlace.embedding v

/-- A number of the field that is integral at all finite places is an integer of the field. -/
theorem mem_integers {K : Type*} [Field K] [NumberField K] (x : K)
    (h : ∀ v : FinPlace K, ‖FinitePlace.embedding v x‖ ≤ 1) : ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = x := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v => ?_
  have h1 := (mem_integers_iff v _).2 (h v)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h1
  rwa [FinitePlace.embedding_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h1

/-- A rational number that is integral at all primes is an integer. -/
theorem exists_int (x : ℚ) (h : ∀ v : FinPlace ℚ, ‖emb v x‖ ≤ 1) : ∃ z : ℤ, (z : ℚ) = x := by
  obtain ⟨r, hr⟩ := mem_integers x h
  refine ⟨Rat.ringOfIntegersEquiv r, ?_⟩
  rw [← hr]
  have e : ((Rat.ringOfIntegersEquiv r : ℤ) : 𝓞 ℚ) = r := by
    have := Rat.ringOfIntegersEquiv.symm_apply_apply r
    rwa [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id]
  conv_rhs => rw [← e]
  rw [map_intCast]

theorem norm_int_le (v : FinPlace ℚ) (z : ℤ) : ‖(z : v.adicCompletion ℚ)‖ ≤ 1 := by
  have := norm_int_le_one v (z : 𝓞 ℚ)
  have e : FinitePlace.embedding v (algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ)) = (z : v.adicCompletion ℚ) := by
    rw [map_intCast, map_intCast]
  rw [← e]
  exact this

/-- Part (a), the first step. Let `a d - b c ≡ 1` modulo `N`. At every prime there is a matrix of
determinant one with entries in `ℤ_p` that is congruent to the given one modulo `N ℤ_p`. If `a` is
a unit, the entry `d` is corrected; otherwise `b` is a unit, and the entry `c` is corrected. -/
theorem local_lift {N : ℤ} {a b c d : ℤ} (h : N ∣ a * d - b * c - 1) (v : FinPlace ℚ)
    (hN : ‖(N : v.adicCompletion ℚ)‖ < 1) :
    ∃ c' d' : v.adicCompletion ℚ, (a : v.adicCompletion ℚ) * d' - b * c' = 1 ∧
      ‖c' - c‖ ≤ ‖(N : v.adicCompletion ℚ)‖ ∧ ‖d' - d‖ ≤ ‖(N : v.adicCompletion ℚ)‖ := by
  obtain ⟨t, ht⟩ := h
  have ht' : (a : v.adicCompletion ℚ) * d - b * c - 1 = N * t := by exact_mod_cast congrArg _ ht
  have small : ‖(N : v.adicCompletion ℚ) * t‖ ≤ ‖(N : v.adicCompletion ℚ)‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v t)
  rcases (norm_int_le v a).lt_or_eq with ha | ha
  · -- `a` is divisible by the prime, so `b c` is not
    have hbc : ‖(b : v.adicCompletion ℚ) * c‖ = 1 := by
      refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_int_le v b)).trans (norm_int_le v c)
      · have e : (1 : v.adicCompletion ℚ) = a * d + (-(b * c) + -(N * t)) := by
          linear_combination -ht'
        have h1 : ‖(a : v.adicCompletion ℚ) * d‖ < 1 := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v d)).trans_lt ha
        have h2 := norm_add_le_max' v (a * d) (-(b * c) + -(N * t))
        have h3 := norm_add_le_max' v (-((b : v.adicCompletion ℚ) * c)) (-(N * t))
        rw [← e, norm_one] at h2
        rw [norm_neg, norm_neg] at h3
        exact absurd (h2.trans_lt (max_lt h1 (h3.trans_lt (max_lt hlt (small.trans_lt hN)))))
          (lt_irrefl _)
    have hb : ‖(b : v.adicCompletion ℚ)‖ = 1 := by
      refine le_antisymm (norm_int_le v b) ?_
      rw [← hbc, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v c)
    have hb0 : (b : v.adicCompletion ℚ) ≠ 0 := norm_pos_iff.1 (hb ▸ one_pos)
    refine ⟨(a * d - 1) / b, d, ?_, ?_, by rw [sub_self, norm_zero]; exact norm_nonneg _⟩
    · rw [mul_div_cancel₀ _ hb0]; ring
    · have e : (a * d - 1) / (b : v.adicCompletion ℚ) - c = N * t / b := by
        rw [← ht']; field_simp; ring
      rw [e, norm_div, hb, div_one]
      exact small
  · have ha0 : (a : v.adicCompletion ℚ) ≠ 0 := norm_pos_iff.1 (ha ▸ one_pos)
    refine ⟨c, (1 + b * c) / a, ?_, by rw [sub_self, norm_zero]; exact norm_nonneg _, ?_⟩
    · rw [mul_div_cancel₀ _ ha0]; ring
    · have e : (1 + b * c) / (a : v.adicCompletion ℚ) - d = -(N * t) / a := by
        rw [← ht']; field_simp; ring
      rw [e, norm_div, ha, div_one, norm_neg]
      exact small

/-- The place at infinity of the rational numbers, which is left out. -/
abbrev infinity : Place ℚ := Sum.inl Rat.infinitePlace

/-- The finite places are the places different from the infinite one. -/
abbrev fin (v : FinPlace ℚ) : FinAway infinity := ⟨v, by simp⟩

/-- A family of elements of the rings `ℤ_p` is an adele without the infinite place. -/
def ofIntegral (y : ∀ v : FinPlace ℚ, v.adicCompletion ℚ) (hy : ∀ v, ‖y v‖ ≤ 1) :
    Away infinity :=
  (0, ⟨fun v => y v.1, Eventually.of_forall fun v => (mem_integers_iff v.1 _).2 (hy v.1)⟩)

theorem ext_fin (x y : Away infinity) (h : ∀ v : FinPlace ℚ, x.2 (fin v) = y.2 (fin v)) : x = y :=
  Prod.ext (funext fun v => absurd (congrArg Sum.inl (Subsingleton.elim v.1 Rat.infinitePlace)) v.2)
    (RestrictedProduct.ext _ _ fun v => h v.1)

/-- To be congruent to a given element modulo `N ℤ_p` at all primes is an open condition. -/
theorem isOpen_congruent {N : ℤ} (hN : N ≠ 0) (y : Away infinity) :
    IsOpen {x : Away infinity | ∀ v : FinPlace ℚ,
      ‖x.2 (fin v) - y.2 (fin v)‖ ≤ ‖(N : v.adicCompletion ℚ)‖} := by
  have o := RestrictedProduct.isOpen_forall_mem (R := fun v : FinAway infinity =>
    v.1.adicCompletion ℚ) (A := fun v => (v.1.adicCompletionIntegers ℚ : Set _))
    (fun v => isOpen_integers v.1)
  have c : Continuous fun x : Away infinity => (diag infinity (N : ℚ)⁻¹ * (x - y)).2 :=
    continuous_snd.comp (continuous_const.mul (continuous_id.sub continuous_const))
  convert o.preimage c using 1
  ext x
  have hNv (v : FinPlace ℚ) : (N : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_intCast (emb v)]; exact (map_ne_zero _).2 (by exact_mod_cast hN)
  have key (v : FinPlace ℚ) : (diag infinity (N : ℚ)⁻¹ * (x - y)).2 (fin v) ∈
      v.adicCompletionIntegers ℚ ↔ ‖x.2 (fin v) - y.2 (fin v)‖ ≤ ‖(N : v.adicCompletion ℚ)‖ := by
    rw [mem_integers_iff]
    change ‖emb v (N : ℚ)⁻¹ * (x.2 (fin v) - y.2 (fin v))‖ ≤ 1 ↔ _
    rw [map_inv₀, map_intCast, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (hNv v)),
      mul_one]
  exact ⟨fun h v => (key v.1).2 (h v.1), fun h v => (key v).1 (h (fin v))⟩

/-- Part (a). Reduction modulo `N` maps `SL₂(ℤ)` onto `SL₂(ℤ / N ℤ)`. -/
theorem surjective_SL {N : ℕ} (hN : 1 ≤ N) : Function.Surjective
    (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) := by
  classical
  intro A
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hN).ne'
  choose B hB using fun i j : Fin 2 => ZMod.intCast_surjective (A i j)
  have hdet : (N : ℤ) ∣ B 0 0 * B 1 1 - B 0 1 * B 1 0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hB, hB, hB, hB, ← Matrix.det_fin_two, A.2, sub_self]
  -- the matrices `g_p`
  have loc (v : FinPlace ℚ) : ∃ g : SpecialLinearGroup (Fin 2) (v.adicCompletion ℚ),
      (∀ i j, ‖g i j‖ ≤ 1) ∧ (‖((N : ℤ) : v.adicCompletion ℚ)‖ < 1 →
        ∀ i j, ‖g i j - B i j‖ ≤ ‖((N : ℤ) : v.adicCompletion ℚ)‖) := by
    by_cases h : ‖((N : ℤ) : v.adicCompletion ℚ)‖ < 1
    · obtain ⟨c, d, h1, h2, h3⟩ := local_lift hdet v h
      let g : SpecialLinearGroup (Fin 2) (v.adicCompletion ℚ) :=
        ⟨!![(B 0 0 : v.adicCompletion ℚ), B 0 1; c, d], by rw [Matrix.det_fin_two_of]; exact h1⟩
      have cong (i j) : ‖g i j - B i j‖ ≤ ‖((N : ℤ) : v.adicCompletion ℚ)‖ := by
        change ‖!![(B 0 0 : v.adicCompletion ℚ), B 0 1; c, d] i j - B i j‖ ≤ _
        fin_cases i <;> fin_cases j
        · simp
        · simp
        · exact h2
        · exact h3
      refine ⟨g, fun i j => ?_, fun _ => cong⟩
      have := norm_add_le_max' v (g i j - B i j) (B i j)
      rw [sub_add_cancel] at this
      exact this.trans (max_le ((cong i j).trans h.le) (norm_int_le v _))
    · refine ⟨1, fun i j => ?_, fun h' => absurd h' h⟩
      rw [SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs <;> simp
  choose g hg1 hg2 using loc
  -- the element `g` of `SL₂` over the adeles without the infinite place
  let E : Matrix (Fin 2) (Fin 2) (Away infinity) :=
    Matrix.of fun i j => ofIntegral (fun v => g v i j) fun v => hg1 v i j
  have hE : E.det = 1 := by
    rw [Matrix.det_fin_two]
    refine ext_fin _ _ fun v => ?_
    change g v 0 0 * g v 1 1 - g v 0 1 * g v 1 0 = 1
    rw [← Matrix.det_fin_two]; exact (g v).2
  let O : Set (SpecialLinearGroup (Fin 2) (Away infinity)) := {h | ∀ i j, ∀ v : FinPlace ℚ,
    ‖(h i j).2 (fin v) - (E i j).2 (fin v)‖ ≤ ‖((N : ℤ) : v.adicCompletion ℚ)‖}
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have c : Continuous fun h : SpecialLinearGroup (Fin 2) (Away infinity) => h i j :=
      (continuous_apply_apply i j).comp continuous_subtypeVal
    have := (isOpen_congruent hN0 (E i j)).preimage c
    simpa only [ofPred_forall, preimage_iInter, preimage_ofPred_eq] using this
  obtain ⟨x, hx⟩ := (strongApproximation ℚ infinity).2.exists_mem_open hO ⟨⟨E, hE⟩, fun i j v => by
    change ‖(E i j).2 (fin v) - (E i j).2 (fin v)‖ ≤ _
    rw [sub_self, norm_zero]; exact norm_nonneg _⟩
  have hx' (i j) (v : FinPlace ℚ) :
      ‖emb v (x i j) - g v i j‖ ≤ ‖((N : ℤ) : v.adicCompletion ℚ)‖ := hx i j v
  -- the entries of `x` are integers
  have int (i j) : ∃ z : ℤ, (z : ℚ) = x i j := exists_int _ fun v => by
    have := norm_add_le_max' v (emb v (x i j) - g v i j) (g v i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((hx' i j v).trans (norm_int_le v _)) (hg1 v i j))
  choose z hz using int
  have hzdet : (Matrix.of z).det = 1 := by
    have h1 : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact x.2
    rw [← hz, ← hz, ← hz, ← hz] at h1
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    exact_mod_cast h1
  -- they are congruent to the given ones modulo `N`
  have cong (i j) : (N : ℤ) ∣ z i j - B i j := by
    have hNQ : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN0
    obtain ⟨w, hw⟩ := exists_int (((z i j - B i j : ℤ) : ℚ) / ((N : ℤ) : ℚ)) fun v => by
      have hNv : ((N : ℤ) : v.adicCompletion ℚ) ≠ 0 := by
        rw [← map_intCast (emb v)]; exact (map_ne_zero _).2 hNQ
      rw [map_div₀, map_intCast, map_intCast, norm_div, div_le_one (norm_pos_iff.2 hNv)]
      by_cases h : ‖((N : ℤ) : v.adicCompletion ℚ)‖ < 1
      · have h1 := hx' i j v
        rw [← hz, map_intCast] at h1
        have h2 := norm_add_le_max' v (z i j - g v i j) (g v i j - B i j)
        rw [sub_add_sub_cancel] at h2
        rw [Int.cast_sub]
        exact h2.trans (max_le h1 (hg2 v h i j))
      · exact (norm_int_le v _).trans (not_lt.1 h)
    refine ⟨w, ?_⟩
    rw [eq_div_iff hNQ] at hw
    have : w * (N : ℤ) = z i j - B i j := by exact_mod_cast hw
    rw [← this, mul_comm]
  refine ⟨⟨Matrix.of z, hzdet⟩, ?_⟩
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change ((z i j : ℤ) : ZMod N) = A i j
  rw [← hB]
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (cong i j)).symm

/-- Part (b). The matrix with the rows `(2, 0)` and `(0, 1)`. -/
def two : GL (Fin 2) (ZMod 5) := 
  ⟨!![2, 0; 0, 1], !![3, 0; 0, 1], by decide, by decide⟩

/-- x.nt.adeles.sl2-mod.solution. (a) For `N ≥ 1` reduction modulo `N` maps `SL₂(ℤ)` onto
`SL₂(ℤ / N ℤ)`. (b) Reduction modulo `5` does not map `GL₂(ℤ)` onto `GL₂(ℤ / 5 ℤ)`: a matrix in
the image has the determinant `1` or `4`, and there is a matrix with the determinant `2`. -/
theorem solution :
    (∀ N : ℕ, 1 ≤ N → Function.Surjective
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N)))) ∧
    ¬ Function.Surjective (GeneralLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 5))) := by
  refine ⟨fun N hN => surjective_SL hN, fun h => ?_⟩
  obtain ⟨A, hA⟩ := h two
  have h1 : (Int.castRingHom (ZMod 5)) (Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ)) = 2 := by
    rw [RingHom.map_det]
    have := congrArg (fun m : GL (Fin 2) (ZMod 5) => Matrix.det (m : Matrix (Fin 2) (Fin 2) (ZMod 5))) hA
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · change Matrix.det !![(2 : ZMod 5), 0; 0, 1] = 2
      rw [Matrix.det_fin_two_of]; decide
  have h2 : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ)) :=
    (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  rcases Int.isUnit_iff.1 h2 with e | e
  · rw [e] at h1; revert h1; decide
  · rw [e] at h1; revert h1; decide

end Arche.Lessons.Adeles.SlTwo
