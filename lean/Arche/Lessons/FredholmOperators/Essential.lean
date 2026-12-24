import Arche.Lessons.FredholmOperators.Perturbation
import Arche.Lessons.HilbertSpaces.FalseEigenvalue

noncomputable section
open Filter Topology Submodule Module
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators.Essential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The essential spectrum of ana.fredholm.essential. -/
def essentialSpectrum (A : H →L[ℂ] H) : Set ℂ := {μ | ¬ Fredholm (A - μ • (1 : H →L[ℂ] H))}

theorem mem_spectrum {A : H →L[ℂ] H} {μ : ℂ} :
    μ ∈ spectrum ℂ A ↔ ¬ IsUnit (A - μ • (1 : H →L[ℂ] H)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub]

/-- The essential spectrum is contained in the spectrum. -/
theorem subset_spectrum (A : H →L[ℂ] H) : essentialSpectrum A ⊆ spectrum ℂ A :=
  fun _ h => mem_spectrum.mpr fun u => h (fredholm_of_isUnit u).1

section Bounded
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- An operator that is bounded below on a complete space has a closed image. -/
theorem closed_of_below [CompleteSpace V] (B : V →L[ℂ] W) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖B x‖) : IsClosed (B.range : Set W) := by
  have a : AntilipschitzWith (Real.toNNReal c⁻¹) B := by
    refine AddMonoidHomClass.antilipschitz_of_bound B fun x => ?_
    rw [Real.coe_toNNReal _ (inv_pos.mpr hc).le, le_inv_mul_iff₀ hc]
    exact h x
  exact a.isClosed_range B.uniformContinuous

/-- If it is also surjective, its inverse is bounded. -/
theorem isUnit_of_below (B : V →L[ℂ] V) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖B x‖) (s : Function.Surjective B) : IsUnit B := by
  have i : Function.Injective B := (injective_iff_map_eq_zero B).mpr fun x hx => by
    have b := h x
    rw [hx, norm_zero] at b
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right b hc)
  let e := LinearEquiv.ofBijective B.toLinearMap ⟨i, s⟩
  have r (y : V) : B (e.symm y) = y := e.apply_symm_apply y
  let C : V →L[ℂ] V := e.symm.toLinearMap.mkContinuous c⁻¹ fun y => by
    rw [le_inv_mul_iff₀ hc]
    exact (h _).trans_eq (congrArg norm (r y))
  exact ⟨⟨B, C, ContinuousLinearMap.ext r, ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩

/-- ana.contract.perturbation: the invertible operators form an open set. -/
theorem isUnit_near [CompleteSpace V] {B : V →L[ℂ] V} (h : IsUnit B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℂ, ‖ν‖ < ε → IsUnit (B - ν • (1 : V →L[ℂ] V)) := by
  have c : Continuous fun ν : ℂ => B - ν • (1 : V →L[ℂ] V) := by fun_prop
  have z : B - (0 : ℂ) • (1 : V →L[ℂ] V) = B := by rw [zero_smul, sub_zero]
  have n : ∀ᶠ ν : ℂ in 𝓝 0, IsUnit (B - ν • (1 : V →L[ℂ] V)) :=
    c.continuousAt.eventually_mem (Units.isOpen.mem_nhds (z.symm ▸ h))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp n
  exact ⟨ε, hε, fun ν hν => h (by simpa using hν)⟩

end Bounded

variable [CompleteSpace H]

private theorem adj {A : H →L[ℂ] H} (hA : A† = A) (μ : ℂ) :
    (A - μ • (1 : H →L[ℂ] H))† = A - star μ • (1 : H →L[ℂ] H) := by
  rw [← ContinuousLinearMap.star_eq_adjoint] at hA ⊢
  simp only [star_sub, star_smul, star_one, hA]

/-- Step 1, the estimate `|β| ‖x‖ ≤ ‖(A - λ) x‖` for `λ = α + iβ`. -/
theorem below {A : H →L[ℂ] H} (hA : A† = A) (μ : ℂ) (x : H) :
    |μ.im| * ‖x‖ ≤ ‖(A - μ • (1 : H →L[ℂ] H)) x‖ := by
  let D := A - (μ.re : ℂ) • (1 : H →L[ℂ] H)
  have hD : D† = D := by
    have h := adj hA (μ.re : ℂ)
    rwa [show star (μ.re : ℂ) = μ.re from Complex.conj_ofReal _] at h
  have real : (⟪D x, x⟫_ℂ).im = 0 := by
    have h := D.adjoint_inner_left x x
    rw [hD, ← inner_conj_symm x (D x)] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have e : (A - μ • (1 : H →L[ℂ] H)) x = D x - ((μ.im : ℂ) * Complex.I) • x := by
    change A x - μ • x = (A x - (μ.re : ℂ) • x) - _
    rw [sub_sub, ← add_smul, Complex.re_add_im]
  have sq : ‖(A - μ • (1 : H →L[ℂ] H)) x‖ ^ 2 = ‖D x‖ ^ 2 + μ.im ^ 2 * ‖x‖ ^ 2 := by
    rw [e, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
    have z : RCLike.re ((μ.im : ℂ) * Complex.I * ⟪D x, x⟫_ℂ) = 0 := by
      change (((μ.im : ℂ) * Complex.I) * ⟪D x, x⟫_ℂ).re = 0
      simp [Complex.mul_re, real]
    rw [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq, mul_pow, sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Step 1. If `λ` is not real, `A - λ` is invertible. -/
theorem nonreal {A : H →L[ℂ] H} (hA : A† = A) {μ : ℂ} (hμ : μ.im ≠ 0) :
    IsUnit (A - μ • (1 : H →L[ℂ] H)) := by
  let B := A - μ • (1 : H →L[ℂ] H)
  have p : 0 < |μ.im| := abs_pos.mpr hμ
  have closed : IsClosed (B.range : Set H) := closed_of_below B p (below hA μ)
  have : CompleteSpace B.range := closed.completeSpace_coe
  have perp : B.rangeᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => ?_
    have h := (mem_orthogonal_range B y).mp hy
    rw [adj hA] at h
    have b := below hA (star μ) y
    rw [h, norm_zero, show (star μ).im = -μ.im from Complex.conj_im μ, abs_neg] at b
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right b p)
  exact isUnit_of_below B p (below hA μ)
    (LinearMap.range_eq_top.mp ((orthogonal_eq_bot_iff).mp perp))

/-- Step 2, the convergence `F e_n → 0` for an operator of finite rank. -/
theorem finiteRank_tendsto {F : H →L[ℂ] H} (hF : FiniteRank F) {e : ℕ → H}
    (he : Orthonormal ℂ e) : Tendsto (fun n => F (e n)) atTop (𝓝 0) := by
  have : FiniteDimensional ℂ F.range := hF
  have weak (y : H) : Tendsto (fun n => ‖⟪y, F (e n)⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    refine (he.inner_products_summable ((F†) y)).tendsto_atTop_zero.congr fun n => ?_
    rw [F.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
  let b := stdOrthonormalBasis ℂ F.range
  have s (n : ℕ) : ‖F (e n)‖ ^ 2 = ∑ i, ‖⟪(b i : H), F (e n)⟫_ℂ‖ ^ 2 :=
    (b.sum_sq_norm_inner_right (⟨F (e n), ⟨e n, rfl⟩⟩ : F.range)).symm
  have t : Tendsto (fun n => ‖F (e n)‖ ^ 2) atTop (𝓝 0) := by
    simp only [s]
    simpa using tendsto_finsetSum Finset.univ fun i _ => weak (b i)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using t.sqrt

/-- Step 2. If `B` is a Fredholm operator, `B e_n` does not tend to zero for any orthonormal
sequence. -/
theorem no_sequence {B : H →L[ℂ] H} (hB : Fredholm B) {e : ℕ → H} (he : Orthonormal ℂ e) :
    ¬ Tendsto (fun n => ‖B (e n)‖) atTop (𝓝 0) := by
  intro h
  obtain ⟨S, hF, -⟩ := Atkinson.parametrix hB
  have a : Tendsto (fun n => S (B (e n))) atTop (𝓝 0) := by
    have t := (S.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr h)
    rwa [map_zero] at t
  have b := a.add (finiteRank_tendsto hF he)
  have c : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simpa using b.norm
  simp only [he.1] at c
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds c)

/-- Step 3, the case in which `B = B*` is bounded below on the complement of a space of finite
dimension. -/
theorem fredholm_of_below {B : H →L[ℂ] H} (hB : B† = B) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] {c : ℝ} (hc : 0 < c) (h : ∀ x ∈ Eᗮ, c * ‖x‖ ≤ ‖B x‖) :
    Fredholm B := by
  -- the kernel meets the complement of `E` only in zero
  have ker : FiniteDimensional ℂ B.ker := by
    let p : B.ker →ₗ[ℂ] E := E.orthogonalProjectionOnto.toLinearMap.domRestrict B.ker
    refine Module.Finite.of_injective p ((injective_iff_map_eq_zero p).mpr fun x hx => ?_)
    have o : (x : H) ∈ Eᗮ := E.orthogonalProjectionOnto_eq_zero_iff.mp hx
    have b := h x o
    rw [show B x = 0 from x.2, norm_zero] at b
    exact Subtype.ext (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right b hc))
  -- the image is the sum of a closed space and one of finite dimension
  have closed : IsClosed (B.range : Set H) := by
    let R := B.comp Eᗮ.subtypeL
    have cR : IsClosed (R.range : Set H) := closed_of_below R hc fun x => h x x.2
    have e : B.range = R.range ⊔ E.map B.toLinearMap := by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · rintro _ ⟨x, rfl⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
          (E.sup_orthogonal_of_hasOrthogonalProjection ▸ mem_top : x ∈ E ⊔ Eᗮ)
        exact Submodule.mem_sup.mpr
          ⟨B v, ⟨⟨v, hv⟩, rfl⟩, B u, ⟨u, hu, rfl⟩, by rw [add_comm]; exact (map_add B u v).symm⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro _ ⟨x, -, rfl⟩
        exact ⟨x, rfl⟩
    rw [e]
    exact isClosed_sup_finiteDimensional _ _ cR
  -- its perpendicular complement is the kernel of `B* = B`
  have : CompleteSpace B.range := closed.completeSpace_coe
  have perp : B.rangeᗮ = B.ker := by
    ext y
    rw [mem_orthogonal_range, hB]
    rfl
  have dec : IsCompl B.range B.ker := perp ▸ B.range.isCompl_orthogonal
  exact ⟨ker, (quotientEquivOfIsCompl _ _ dec).symm.finiteDimensional⟩

/-- Step 3, the choice of the sequence. The chosen vectors are stored with their numbers. -/
theorem sequence {B : H →L[ℂ] H} (hB : B† = B) (h : ¬ Fredholm B) :
    ∃ e : ℕ → H, Orthonormal ℂ e ∧ ∀ n, ‖B (e n)‖ < 1 / (n + 1 : ℝ) := by
  have step (E : Submodule ℂ H) [FiniteDimensional ℂ E] {c : ℝ} (hc : 0 < c) :
      ∃ x ∈ Eᗮ, ‖x‖ = 1 ∧ ‖B x‖ < c := by
    by_contra! no
    refine h (fredholm_of_below hB E hc fun x hx => ?_)
    rcases eq_or_ne x 0 with rfl | ne
    · simp
    have b := no (((‖x‖⁻¹ : ℝ) : ℂ) • x) (Eᗮ.smul_mem _ hx) (by
      simpa using norm_smul_inv_norm (𝕜 := ℂ) ne)
    rwa [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      le_inv_mul_iff₀ (norm_pos_iff.mpr ne), mul_comm] at b
  obtain ⟨u, hu⟩ := Set.seq_of_forall_finite_exists
    (P := fun (p : ℕ × H) (s : Set (ℕ × H)) => (∀ q ∈ s, q.1 < p.1) ∧
      p.2 ∈ (span ℂ (Prod.snd '' s))ᗮ ∧ ‖p.2‖ = 1 ∧ ‖B p.2‖ < 1 / (p.1 + 1 : ℝ)) (by
    intro s hs
    obtain ⟨N, hN⟩ := (hs.image Prod.fst).bddAbove
    have : FiniteDimensional ℂ (span ℂ (Prod.snd '' s)) :=
      Module.Finite.span_of_finite ℂ (hs.image _)
    obtain ⟨x, o, n, b⟩ := step (span ℂ (Prod.snd '' s))
      (c := 1 / ((N + 1 : ℕ) + 1 : ℝ)) (by positivity)
    exact ⟨(N + 1, x), fun q hq => Nat.lt_succ_of_le (hN ⟨q, hq, rfl⟩), o, n, b⟩)
  have mono : StrictMono fun n => (u n).1 := fun m n hmn => (hu n).1 _ ⟨m, hmn, rfl⟩
  have perp (m n : ℕ) (hmn : m < n) : ⟪(u m).2, (u n).2⟫_ℂ = 0 :=
    (hu n).2.1 _ (subset_span ⟨u m, ⟨m, hmn, rfl⟩, rfl⟩)
  refine ⟨fun n => (u n).2, ⟨fun n => (hu n).2.2.1, fun m n ne => ?_⟩, fun n => ?_⟩
  · rcases lt_or_gt_of_ne ne with l | l
    · exact perp m n l
    · exact inner_eq_zero_symm.mp (perp n m l)
  · refine (hu n).2.2.2.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    have : (n : ℝ) ≤ (u n).1 := by exact_mod_cast mono.le_apply
    linarith

/-- Steps 2 and 3 together, part (a) of the theorem. -/
theorem weyl {A : H →L[ℂ] H} (hA : A† = A) (μ : ℂ) : μ ∈ essentialSpectrum A ↔
    ∃ e : ℕ → H, Orthonormal ℂ e ∧ Tendsto (fun n => ‖A (e n) - μ • e n‖) atTop (𝓝 0) := by
  constructor
  · intro h
    have real : μ.im = 0 := by
      by_contra ne
      exact h (fredholm_of_isUnit (nonreal hA ne)).1
    have hB : (A - μ • (1 : H →L[ℂ] H))† = A - μ • (1 : H →L[ℂ] H) := by
      rw [adj hA, show star μ = μ from Complex.conj_eq_iff_im.mpr real]
    obtain ⟨e, he, b⟩ := sequence hB h
    exact ⟨e, he, squeeze_zero (fun _ => norm_nonneg _) (fun n => (b n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · rintro ⟨e, he, t⟩ h
    exact no_sequence h he t

/-- Step 4. A compact operator does not change the essential spectrum. -/
theorem compact (A : H →L[ℂ] H) {K : H →L[ℂ] H} (hK : Compact K) :
    essentialSpectrum (A + K) = essentialSpectrum A := by
  ext μ
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have g := (Perturbation.compact h (show Compact (-K) from hK.neg)).1
    rwa [show A + K - μ • (1 : H →L[ℂ] H) + -K = A - μ • 1 by abel] at g
  · have g := (Perturbation.compact h hK).1
    rwa [show A - μ • (1 : H →L[ℂ] H) + K = A + K - μ • 1 by abel] at g

/-- Step 5 for `B = B*`: a Fredholm operator that is not invertible has a kernel different from
zero, and `B - ν` is invertible for all small `ν ≠ 0`. -/
theorem isolated {B : H →L[ℂ] H} (hB : B† = B) (hF : Fredholm B) (nu : ¬ IsUnit B) :
    B.ker ≠ ⊥ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℂ, ν ≠ 0 → ‖ν‖ < ε →
      IsUnit (B - ν • (1 : H →L[ℂ] H)) := by
  -- `H = ker B ⊕ BH`
  have closed : IsClosed (B.range : Set H) := (Atkinson.inverse hF).1
  have : CompleteSpace B.range := closed.completeSpace_coe
  have perp : B.rangeᗮ = B.ker := by
    ext y
    rw [mem_orthogonal_range, hB]
    rfl
  have ran : B.kerᗮ = B.range := by rw [← perp, orthogonal_orthogonal]
  have split (x : H) : ∃ k ∈ B.ker, ∃ r : B.range, x = k + r := by
    obtain ⟨r, hr, k, hk, e⟩ := Submodule.mem_sup.mp
      (B.range.sup_orthogonal_of_hasOrthogonalProjection ▸ mem_top : x ∈ B.range ⊔ B.rangeᗮ)
    exact ⟨k, perp ▸ hk, ⟨r, hr⟩, by rw [← e, add_comm]⟩
  -- `B₁ : BH → BH` is bounded below by the inverse up to finite rank, and surjective
  let B₁ : B.range →L[ℂ] B.range :=
    (B.comp B.range.subtypeL).codRestrict B.range fun x => ⟨x, rfl⟩
  have hB₁ (r : B.range) : (B₁ r : H) = B r := rfl
  obtain ⟨S, -, -, hS, -⟩ := Atkinson.parametrix hF
  have left (r : B.range) : S (B r) = r := by
    have h : (r : H) - S (B r) = B.ker.starProjection r := DFunLike.congr_fun hS (r : H)
    rw [(starProjection_apply_eq_zero_iff _).mpr (ran.symm ▸ r.2)] at h
    exact (sub_eq_zero.mp h).symm
  have p : 0 < ‖S‖ + 1 := by positivity
  have low (r : B.range) : (‖S‖ + 1)⁻¹ * ‖r‖ ≤ ‖B₁ r‖ := by
    rw [inv_mul_le_iff₀ p]
    calc ‖r‖ = ‖S (B r)‖ := by rw [left]; rfl
      _ ≤ ‖S‖ * ‖B r‖ := S.le_opNorm _
      _ ≤ (‖S‖ + 1) * ‖B₁ r‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have onto : Function.Surjective B₁ := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨k, hk, r, rfl⟩ := split x
    refine ⟨r, Subtype.ext ?_⟩
    change B r = B (k + r)
    rw [map_add, show B k = 0 from hk, zero_add]
  have unit : IsUnit B₁ := isUnit_of_below B₁ (inv_pos.mpr p) low onto
  constructor
  · -- if the kernel is zero, `B` is invertible
    intro k
    have r : B.range = ⊤ := by rw [← ran, k, bot_orthogonal_eq_top]
    exact nu (isUnit_of_bijective ⟨LinearMap.ker_eq_bot.mp k, LinearMap.range_eq_top.mp r⟩)
  obtain ⟨ε, hε, h⟩ := isUnit_near unit
  refine ⟨ε, hε, fun ν ne small => isUnit_of_bijective ?_⟩
  obtain ⟨inj, sur⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp (h ν small)
  -- `B - ν` is `-ν` on the kernel and `B₁ - ν` on the image
  have act (k : H) (hk : k ∈ B.ker) (r : B.range) : (B - ν • (1 : H →L[ℂ] H)) (k + r) =
      -(ν • k) + ((B₁ - ν • (1 : B.range →L[ℂ] B.range)) r : B.range) := by
    change B (k + r) - ν • (k + (r : H)) = -(ν • k) + (B r - ν • (r : H))
    rw [map_add, show B k = 0 from hk, smul_add]
    abel
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨k, hk, r, rfl⟩ := split x
    rw [act k hk r] at hx
    have dis : Disjoint B.ker B.range := perp ▸ B.range.orthogonal_disjoint.symm
    have z : ν • k = 0 := by
      refine disjoint_def.mp dis _ (B.ker.smul_mem _ hk) ?_
      rw [neg_add_eq_zero.mp hx]
      exact Subtype.property _
    rw [z, neg_zero, zero_add, ZeroMemClass.coe_eq_zero] at hx
    have hr : r = 0 := inj (hx.trans (map_zero _).symm)
    rw [(smul_eq_zero.mp z).resolve_left ne, hr, ZeroMemClass.coe_zero, add_zero]
  · intro y
    obtain ⟨k, hk, r, rfl⟩ := split y
    obtain ⟨s, rfl⟩ := sur r
    refine ⟨-(ν⁻¹ • k) + s, ?_⟩
    rw [act _ (B.ker.neg_mem (B.ker.smul_mem _ hk)), smul_neg, neg_neg, smul_inv_smul₀ ne]

/-- Step 5, part (c) of the theorem. -/
theorem discrete {A : H →L[ℂ] H} (hA : A† = A) {μ : ℂ} (hs : μ ∈ spectrum ℂ A)
    (he : μ ∉ essentialSpectrum A) : (∃ x : H, x ≠ 0 ∧ A x = μ • x) ∧
      FiniteDimensional ℂ (A - μ • (1 : H →L[ℂ] H)).ker ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ κ ∈ spectrum ℂ A, ‖κ - μ‖ < ε → κ = μ := by
  have nu := mem_spectrum.mp hs
  have hF : Fredholm (A - μ • (1 : H →L[ℂ] H)) := not_not.mp he
  have real : μ.im = 0 := by
    by_contra ne
    exact nu (nonreal hA ne)
  have hB : (A - μ • (1 : H →L[ℂ] H))† = A - μ • (1 : H →L[ℂ] H) := by
    rw [adj hA, show star μ = μ from Complex.conj_eq_iff_im.mpr real]
  obtain ⟨k, ε, hε, h⟩ := isolated hB hF nu
  obtain ⟨x, hx, ne⟩ := exists_mem_ne_zero_of_ne_bot k
  refine ⟨⟨x, ne, sub_eq_zero.mp hx⟩, hF.ker, ε, hε, fun κ hκ small => ?_⟩
  by_contra d
  refine mem_spectrum.mp hκ ?_
  have u := h (κ - μ) (sub_ne_zero.mpr d) small
  rwa [sub_sub, ← add_smul, add_sub_cancel] at u

/-- ana.fredholm.essential.proof: the inclusion in the spectrum and parts (a), (b) and (c). -/
theorem essential (A : H →L[ℂ] H) (hA : A† = A) :
    essentialSpectrum A ⊆ spectrum ℂ A ∧
    (∀ μ : ℂ, μ ∈ essentialSpectrum A ↔ ∃ e : ℕ → H, Orthonormal ℂ e ∧
      Tendsto (fun n => ‖A (e n) - μ • e n‖) atTop (𝓝 0)) ∧
    (∀ K : H →L[ℂ] H, Compact K → K† = K → essentialSpectrum (A + K) = essentialSpectrum A) ∧
    (∀ μ ∈ spectrum ℂ A, μ ∉ essentialSpectrum A →
      (∃ x : H, x ≠ 0 ∧ A x = μ • x) ∧ FiniteDimensional ℂ (A - μ • (1 : H →L[ℂ] H)).ker ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ κ ∈ spectrum ℂ A, ‖κ - μ‖ < ε → κ = μ) :=
  ⟨subset_spectrum A, weyl hA, fun _ hK _ => compact A hK, fun _ => discrete hA⟩

open MeasureTheory in
/-- The remarks, for the operator `(A f)(t) = t f(t)` on `L²([0,1])`: its essential spectrum is
`[0,1]`, also after a self-adjoint compact perturbation; it has no eigenvalues, but a perturbation
of this kind can have one. -/
theorem remarks : let L := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let A : L →L[ℂ] L := HilbertSpaces.FalseEigenvalue.T
    essentialSpectrum A = Complex.ofReal '' Set.Icc (0 : ℝ) 1 ∧
    (∀ K : L →L[ℂ] L, Compact K → K† = K →
      essentialSpectrum (A + K) = Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∧
    (∀ (z : ℂ) (f : L), A f = z • f → f = 0) ∧
    ∃ K : L →L[ℂ] L, Compact K ∧ K† = K ∧ ∃ f : L, f ≠ 0 ∧ (A + K) f = (0 : ℂ) • f := by
  intro L A
  obtain ⟨⟨g, g', hne⟩, -, -, sym, none, spec, -⟩ := HilbertSpaces.FalseEigenvalue.counterexample
  have hA : A† = A := ((ContinuousLinearMap.eq_adjoint_iff A A).mpr sym).symm
  have ess : essentialSpectrum A = Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
    rw [← spec]
    refine (subset_spectrum A).antisymm fun μ hμ => ?_
    by_contra h
    obtain ⟨⟨x, ne, e⟩, -⟩ := discrete hA hμ h
    exact ne (none μ x e)
  refine ⟨ess, fun K hK _ => (compact A hK).trans ess, none, ?_⟩
  -- with the projection `P` to one vector, `A + K = (1 - P) A (1 - P)`
  let f := g - g'
  let P := (span ℂ {f}).starProjection
  have hP : star P = P := isSelfAdjoint_starProjection _
  have fP : FiniteRank P := FiniteRank.of_le (span ℂ {f}) (starProjection_apply_mem _)
  have hf : P f = f := starProjection_eq_self_iff.mpr (mem_span_singleton_self f)
  refine ⟨-(P * A) + (-(A * P) + P * A * P), FiniteRank.compact
    ((fP.mul_right A).neg.add ((fP.mul_left A).neg.add (fP.mul_left (P * A)))), ?_, f,
    sub_ne_zero.mpr hne, ?_⟩
  · rw [← ContinuousLinearMap.star_eq_adjoint] at hA ⊢
    simp only [star_add, star_neg, star_mul, hA, hP, mul_assoc]
    abel
  · change A f + (-P (A f) + (-A (P f) + P (A (P f)))) = _
    rw [hf, zero_smul]
    abel

end Arche.Lessons.FredholmOperators.Essential
