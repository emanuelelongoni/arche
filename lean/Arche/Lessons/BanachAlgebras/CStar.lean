import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Tactic

/-!
The norm of a normal element is its spectral radius, self-adjoint elements have real spectrum,
and a commutative C*-algebra is the algebra of continuous functions on its characters.
The Mathlib theorems with these conclusions are not used.
-/

open Filter Topology WeakDual Complex
open scoped ENNReal NNReal ComplexConjugate

namespace Arche.Lessons.BanachAlgebras.CStar

section Norm
variable {A : Type*} [CStarAlgebra A]

/-- The involution preserves the norm: cancel in `‖a‖² = ‖a* a‖ ≤ ‖a*‖ ‖a‖`. -/
lemma normStar (a : A) : ‖star a‖ = ‖a‖ := by
  have key : ∀ x : A, ‖x‖ ≤ ‖star x‖ := fun x => by
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ h
      rw [← CStarRing.norm_star_mul_self]
      exact norm_mul_le _ _
  have back := key (star a)
  rw [star_star] at back
  exact le_antisymm back (key a)

/-- For `h = h*` squaring repeatedly squares the norm. -/
lemma normPowSelf {h : A} (hh : star h = h) (k : ℕ) : ‖h ^ 2 ^ k‖ = ‖h‖ ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : star (h ^ 2 ^ k) = h ^ 2 ^ k := by rw [star_pow, hh]
    have h2 : h ^ 2 ^ (k + 1) = star (h ^ 2 ^ k) * h ^ 2 ^ k := by
      rw [hs, ← pow_add]; congr 1; ring
    rw [h2, CStarRing.norm_star_mul_self, ih, ← pow_add]; congr 1; ring

/-- Step 1, before the roots are taken: use `h = a* a`. -/
lemma normPowNormal {a : A} (ha : a * star a = star a * a) (k : ℕ) :
    ‖a ^ 2 ^ k‖ = ‖a‖ ^ 2 ^ k := by
  have hc : Commute (star a) a := ha.symm
  have hh : star (star a * a) = star a * a := by simp
  have e : ‖a ^ 2 ^ k‖ * ‖a ^ 2 ^ k‖ = ‖a‖ ^ 2 ^ k * ‖a‖ ^ 2 ^ k := by
    rw [← CStarRing.norm_star_mul_self, star_pow, ← hc.mul_pow, normPowSelf hh,
      CStarRing.norm_star_mul_self, mul_pow]
  exact (mul_self_inj (norm_nonneg _) (by positivity)).1 e

/-- Step 1. The limit exists for every element, and the powers of two compute it. -/
theorem radius {a : A} (ha : a * star a = star a * a) :
    Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 ‖a‖) ∧
      spectralRadius ℂ a = ENNReal.ofReal ‖a‖ := by
  have lim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  have sub := lim.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < 2))
  have const : ((fun n : ℕ => ENNReal.ofReal (‖a ^ n‖ ^ (1 / n : ℝ))) ∘ fun k => 2 ^ k)
      = fun _ => ENNReal.ofReal ‖a‖ := by
    funext k
    have h0 : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    rw [normPowNormal ha, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel h0, Real.rpow_one]
  rw [const] at sub
  have r : spectralRadius ℂ a = ENNReal.ofReal ‖a‖ :=
    tendsto_nhds_unique sub tendsto_const_nhds
  refine ⟨?_, r⟩
  rw [r] at lim
  have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp lim
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at this
  refine this.congr fun n => ?_
  exact ENNReal.toReal_ofReal (by positivity)

variable [Nontrivial A]

/-- Step 2, the estimate for one real `t`. -/
lemma shifted {a : A} (ha : star a = a) {z : ℂ} (hz : z ∈ spectrum ℂ a) (t : ℝ) :
    z.re ^ 2 + (z.im + t) ^ 2 ≤ ‖a‖ ^ 2 + t ^ 2 := by
  set b : A := a + algebraMap ℂ A (t * I) with hb
  have mem : z + t * I ∈ spectrum ℂ b := by
    rw [spectrum.mem_iff] at hz ⊢
    convert hz using 2
    rw [hb, map_add]; abel
  have hs : star b = a - algebraMap ℂ A (t * I) := by
    rw [hb, star_add, ha, ← algebraMap_star_comm]
    simp [sub_eq_add_neg]
  have prod : star b * b = a * a + algebraMap ℂ A ((t : ℂ) ^ 2) := by
    have c := Algebra.commutes (t * I : ℂ) a
    have i2 : algebraMap ℂ A (t * I) * algebraMap ℂ A (t * I)
        = - algebraMap ℂ A ((t : ℂ) ^ 2) := by
      rw [← map_mul, ← map_neg]; congr 1
      linear_combination (t : ℂ) ^ 2 * I_mul_I
    rw [hs, hb, sub_mul, mul_add, mul_add, i2, c]; abel
  have n1 : ‖z + t * I‖ ^ 2 = z.re ^ 2 + (z.im + t) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  calc z.re ^ 2 + (z.im + t) ^ 2 = ‖z + t * I‖ ^ 2 := n1.symm
    _ ≤ ‖b‖ ^ 2 := by
        gcongr; exact spectrum.norm_le_norm_of_mem mem
    _ = ‖a * a + algebraMap ℂ A ((t : ℂ) ^ 2)‖ := by
        rw [← prod, CStarRing.norm_star_mul_self, sq]
    _ ≤ ‖a * a‖ + ‖algebraMap ℂ A ((t : ℂ) ^ 2)‖ := norm_add_le _ _
    _ ≤ ‖a‖ ^ 2 + t ^ 2 := by
        gcongr
        · rw [sq]; exact norm_mul_le _ _
        · rw [norm_algebraMap']; simp

/-- Step 2. A bound for all real `t` forces the imaginary part to vanish. -/
theorem realSpectrum {a : A} (ha : star a = a) {z : ℂ} (hz : z ∈ spectrum ℂ a) : z.im = 0 := by
  by_contra h
  have k := shifted ha hz ((‖a‖ ^ 2 + 1) / (2 * z.im))
  have e : 2 * z.im * ((‖a‖ ^ 2 + 1) / (2 * z.im)) = ‖a‖ ^ 2 + 1 := by field_simp
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

end Norm

section Commutative
variable {A : Type*} [CommCStarAlgebra A]

/-- A character is real on a self-adjoint element, since its value is spectral. -/
lemma realValue [Nontrivial A] {h : A} (hh : star h = h) (χ : characterSpace ℂ A) :
    conj (χ h) = χ h :=
  conj_eq_iff_im.2 (realSpectrum hh (CharacterSpace.apply_mem_spectrum χ h))

/-- Step 3, first part. Write `a = h + i k` with self-adjoint `h` and `k`. -/
theorem charStar [Nontrivial A] (χ : characterSpace ℂ A) (a : A) : χ (star a) = conj (χ a) := by
  let h : A := (1 / 2 : ℂ) • (a + star a)
  let k : A := (1 / (2 * I) : ℂ) • (a - star a)
  have c2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have cI : star (1 / (2 * I) : ℂ) = -(1 / (2 * I)) := by simp
  have hh : star h = h := by
    simp only [h, star_smul, c2, star_add, star_star, add_comm]
  have hk : star k = k := by
    simp only [k, star_smul, cI, star_sub, star_star]
    rw [neg_smul, ← smul_neg, neg_sub]
  have i1 : I * (1 / (2 * I)) = (1 / 2 : ℂ) := by field_simp
  have half : ∀ x : A, (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = x := fun x => by
    rw [← add_smul]; norm_num
  have ea : a = h + I • k := by
    simp only [h, k, smul_smul, i1, smul_add, smul_sub]
    nth_rw 1 [← half a]; abel
  have es : star a = h - I • k := by
    simp only [h, k, smul_smul, i1, smul_add, smul_sub]
    nth_rw 1 [← half (star a)]; abel
  clear_value h k
  rw [es, map_sub, map_smul]
  conv_rhs => rw [ea, map_add, map_smul]
  simp only [smul_eq_mul, map_add, map_mul, conj_I, realValue hh, realValue hk]
  ring

/-- Step 3, second part. The maximum of the transform is the spectral radius, hence the norm. -/
theorem transformNorm [Nontrivial A] (a : A) : ‖gelfandTransform ℂ A a‖ = ‖a‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun χ => ?_
    exact spectrum.norm_le_norm_of_mem (CharacterSpace.apply_mem_spectrum χ a)
  · obtain ⟨z, hz, hr⟩ := spectrum.exists_eNorm_eq_spectralRadius a
    obtain ⟨χ, rfl⟩ := CharacterSpace.mem_spectrum_iff_exists.1 hz
    rw [(radius (mul_comm a (star a))).2, ← ofReal_norm,
      ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)] at hr
    rw [← hr]
    exact (gelfandTransform ℂ A a).norm_coe_le_norm χ

/-- The image of the transform. It contains the conjugate of each of its functions. -/
noncomputable def image (A : Type*) [CommCStarAlgebra A] [Nontrivial A] :
    StarSubalgebra ℂ C(characterSpace ℂ A, ℂ) where
  toSubalgebra := (gelfandTransform ℂ A).range
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨star a, ContinuousMap.ext fun χ => charStar χ a⟩

/-- Step 3, end. The image is closed, contains conjugates and separates points, so by the theorem
of Stone and Weierstrass it is everything. -/
theorem transformBijective [Nontrivial A] : Function.Bijective (gelfandTransform ℂ A) := by
  have iso : Isometry (gelfandTransform ℂ A) :=
    AddMonoidHomClass.isometry_of_norm _ transformNorm
  refine ⟨iso.injective, ?_⟩
  have closed : IsClosed (image A : Set C(characterSpace ℂ A, ℂ)) :=
    iso.isClosedEmbedding.isClosed_range
  have separates : (image A).toSubalgebra.SeparatesPoints := by
    intro χ ψ ne
    by_contra! same
    exact ne (CharacterSpace.ext fun a => same _ ⟨gelfandTransform ℂ A a, ⟨a, rfl⟩, rfl⟩)
  have dense :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (image A) separates
  intro f
  have hf : f ∈ (image A).topologicalClosure := by rw [dense]; trivial
  have : f ∈ closure (image A : Set C(characterSpace ℂ A, ℂ)) := hf
  rw [closed.closure_eq] at this
  exact this

end Commutative

/-- ana.banach-algebras.c-star.proof. Part (a) in every C*-algebra, with the spectral radius both
as the limit of the roots and as the largest modulus in the spectrum, and part (b) in every
commutative one. -/
theorem cStar :
    (∀ (A : Type*) [CStarAlgebra A] [Nontrivial A] (a : A),
      (a * star a = star a * a →
        Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 ‖a‖) ∧
          spectralRadius ℂ a = ENNReal.ofReal ‖a‖) ∧
      (star a = a → ∀ z ∈ spectrum ℂ a, z.im = 0)) ∧
    (∀ (A : Type*) [CommCStarAlgebra A] [Nontrivial A],
      Function.Bijective (gelfandTransform ℂ A) ∧
      ∀ a : A, ‖gelfandTransform ℂ A a‖ = ‖a‖ ∧
        ∀ χ : characterSpace ℂ A,
          gelfandTransform ℂ A (star a) χ = conj (gelfandTransform ℂ A a χ)) :=
  ⟨fun _ _ _ _ => ⟨radius, fun h _ hz => realSpectrum h hz⟩,
    fun _ _ _ => ⟨transformBijective, fun a => ⟨transformNorm a, fun χ => charStar χ a⟩⟩⟩

end Arche.Lessons.BanachAlgebras.CStar
