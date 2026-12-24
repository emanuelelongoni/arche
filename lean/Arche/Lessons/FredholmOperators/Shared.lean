import Arche.Lessons.HilbertSpaces.CompactOperators

/-!
Definitions of ana.fredholm.operator and the lemmas that several files of this folder use.
An operator is a bounded linear map `H →L[ℂ] H` on a complex Hilbert space.
-/

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The image of the operator has finite dimension. -/
def FiniteRank (T : H →L[ℂ] H) : Prop := FiniteDimensional ℂ T.range

/-- A compact operator, in the sense of Mathlib. By `compactSeq` and `compact_of_seq` this is the
notion of ana.hilbert.compact: the images of a bounded sequence have a convergent subsequence. -/
abbrev Compact (K : H →L[ℂ] H) : Prop := IsCompactOperator (K : H → H)

/-- ana.fredholm.operator: the kernel has finite dimension and the image has finite codimension.
Nothing is asked about the topology of the image. -/
structure Fredholm (T : H →L[ℂ] H) : Prop where
  ker : FiniteDimensional ℂ T.ker
  coker : FiniteDimensional ℂ (H ⧸ T.range)

/-- ana.fredholm.operator: the index `dim ker T - dim H/TH`, an integer. -/
def index (T : H →L[ℂ] H) : ℤ :=
  (Module.finrank ℂ T.ker : ℤ) - (Module.finrank ℂ (H ⧸ T.range) : ℤ)

namespace FiniteRank

theorem of_le {T : H →L[ℂ] H} (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (h : ∀ x, T x ∈ W) : FiniteRank T := by
  have le : T.range ≤ W := by rintro _ ⟨x, rfl⟩; exact h x
  exact Module.Finite.of_injective (inclusion le) (inclusion_injective le)

theorem mul_left {F : H →L[ℂ] H} (hF : FiniteRank F) (A : H →L[ℂ] H) : FiniteRank (A * F) := by
  have : FiniteDimensional ℂ F.range := hF
  exact of_le (F.range.map A.toLinearMap) fun x => ⟨F x, ⟨x, rfl⟩, rfl⟩

theorem mul_right {F : H →L[ℂ] H} (hF : FiniteRank F) (A : H →L[ℂ] H) : FiniteRank (F * A) := by
  have : FiniteDimensional ℂ F.range := hF
  exact of_le F.range fun x => ⟨A x, rfl⟩

theorem neg {F : H →L[ℂ] H} (hF : FiniteRank F) : FiniteRank (-F) := by
  have : FiniteDimensional ℂ F.range := hF
  exact of_le F.range fun x => F.range.neg_mem ⟨x, rfl⟩

theorem add {F G : H →L[ℂ] H} (hF : FiniteRank F) (hG : FiniteRank G) : FiniteRank (F + G) := by
  have : FiniteDimensional ℂ F.range := hF
  have : FiniteDimensional ℂ G.range := hG
  exact of_le (F.range ⊔ G.range) fun x => add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

/-- An operator of finite rank is compact. -/
theorem compact {F : H →L[ℂ] H} (hF : FiniteRank F) : Compact F := by
  have : FiniteDimensional ℂ F.range := hF
  have : ProperSpace F.range := FiniteDimensional.proper ℂ _
  let G : H →L[ℂ] F.range := F.codRestrict F.range fun x => ⟨x, rfl⟩
  have h : IsCompactOperator (fun y : F.range => (y : H)) := by
    refine ⟨Subtype.val '' Metric.closedBall (0 : F.range) 1,
      (isCompact_closedBall _ _).image continuous_subtypeVal, ?_⟩
    exact mem_of_superset (Metric.closedBall_mem_nhds _ one_pos) (Set.subset_preimage_image _ _)
  exact h.comp_clm G

/-- The adjoint of an operator of finite rank has finite rank. -/
theorem adjoint [CompleteSpace H] {F : H →L[ℂ] H} (hF : FiniteRank F) : FiniteRank (F†) := by
  have : FiniteDimensional ℂ F.range := hF
  refine of_le (F.range.map (F†).toLinearMap) fun y => ?_
  refine ⟨F.range.starProjection y, F.range.starProjection_apply_mem y, ?_⟩
  refine ext_inner_right ℂ fun x => ?_
  change ⟪(F†) (F.range.starProjection y), x⟫_ℂ = ⟪(F†) y, x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (show F x ∈ F.range from ⟨x, rfl⟩)]

end FiniteRank

/-- Compactness by neighbourhoods implies compactness by sequences, as in ana.hilbert.compact. -/
theorem compactSeq {K : H →L[ℂ] H} (hK : Compact K) :
    HilbertSpaces.CompactOperators.CompactSeq K.toLinearMap := by
  intro u C hu
  obtain ⟨M, hM, hs⟩ := hK.image_closedBall_subset_compact C
  obtain ⟨z, _, d, hd, hz⟩ := hM.tendsto_subseq (x := fun n => K (u n))
    (fun n => hs ⟨u n, by simpa using hu n, rfl⟩)
  exact ⟨z, d, hd, hz⟩

/-- The other direction: the two notions of a compact operator agree. -/
theorem compact_of_seq [CompleteSpace H] {K : H →L[ℂ] H}
    (hK : HilbertSpaces.CompactOperators.CompactSeq K.toLinearMap) : Compact K := by
  have h := (HilbertSpaces.CompactOperators.characterization K).mp hK
  choose F hF b using fun n : ℕ => h (1 / (n + 1 : ℝ)) (by positivity)
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_
    (Eventually.of_forall fun n => FiniteRank.compact (hF n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact b n)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- ana.contract.perturbation at the identity. -/
theorem isUnit_one_sub [CompleteSpace H] {A : H →L[ℂ] H} (h : ‖A‖ < 1) : IsUnit (1 - A) :=
  (Units.oneSub A h).isUnit

theorem isUnit_one_add [CompleteSpace H] {A : H →L[ℂ] H} (h : ‖A‖ < 1) : IsUnit (1 + A) := by
  simpa using isUnit_one_sub (A := -A) (by simpa using h)

theorem bijective_of_isUnit {R : H →L[ℂ] H} (h : IsUnit R) : Function.Bijective R := by
  obtain ⟨u, rfl⟩ := h
  exact Function.bijective_iff_has_inverse.mpr ⟨(↑u⁻¹ : H →L[ℂ] H),
    fun x => DFunLike.congr_fun u.inv_mul x, fun x => DFunLike.congr_fun u.mul_inv x⟩

/-- ana.measure.open-mapping: a bijective operator is invertible. -/
theorem isUnit_of_bijective [CompleteSpace H] {R : H →L[ℂ] H} (h : Function.Bijective R) :
    IsUnit R := by
  let e := ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)
  exact ⟨⟨R, e.symm, ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩

theorem fredholm_of_bijective {R : H →L[ℂ] H} (h : Function.Bijective R) :
    Fredholm R ∧ index R = 0 := by
  have k : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr h.1
  have r : R.range = ⊤ := LinearMap.range_eq_top.mpr h.2
  have : Subsingleton (H ⧸ R.range) := Submodule.Quotient.subsingleton_iff.mpr r
  have : Subsingleton R.ker := by rw [k]; infer_instance
  exact ⟨⟨inferInstance, inferInstance⟩, by
    simp [index, Module.finrank_zero_of_subsingleton]⟩

/-- ana.fredholm.operator: an invertible operator is a Fredholm operator of index 0. -/
theorem fredholm_of_isUnit {R : H →L[ℂ] H} (h : IsUnit R) : Fredholm R ∧ index R = 0 :=
  fredholm_of_bijective (bijective_of_isUnit h)

/-- A vector is perpendicular to the image if and only if the adjoint sends it to zero. -/
theorem mem_orthogonal_range [CompleteSpace H] (T : H →L[ℂ] H) (y : H) :
    y ∈ T.rangeᗮ ↔ (T†) y = 0 := by
  constructor
  · intro h
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    change ⟪T x, y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]

end Arche.Lessons.FredholmOperators
