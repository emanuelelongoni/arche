import Arche.Lessons.TateThesis.OnePlace

/-!
# The volume of `J^1 / K^×` for the rational numbers

Part of nt.tate.eg-volumes: `F = {1} × Ẑ^×` contains one element of each coset, and `κ = 1`.
-/

open Set Filter Topology MeasureTheory NumberField NumberField.mixedEmbedding IsDedekindDomain
open scoped Classical NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.ClassNumber
open Arche.Lessons.TateThesis.Shared Arche.Lessons.TateThesis.Transform
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.IdeleMeasure
open Arche.Lessons.TateThesis.FiniteIdeles Arche.Lessons.TateThesis.CosetSum
open Arche.Lessons.TateThesis.NormOne Arche.Lessons.TateThesis.Measure
open Arche.Lessons.TateThesis.Fundamental Arche.Lessons.TateThesis.Dedekind
open Arche.Lessons.TateThesis.OnePlace Arche.Lessons.TateThesis.RationalField
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.RationalVolume

variable {K : Type*} [Field K] [NumberField K]

lemma infU_mul (a b : 𝔸[K]ˣ) : infU (a * b) = infU a * infU b :=
  congrArg Prod.fst (map_mul (split K) a b)

lemma finU_mul (a b : 𝔸[K]ˣ) : finU (a * b) = finU a * finU b :=
  congrArg Prod.snd (map_mul (split K) a b)

lemma infU_join (c : Ei K) (b : Jf K) : infU (join c b) = c := Units.ext (inf_mk' _ _)

lemma finU_join (c : Ei K) (b : Jf K) : finU (join c b) = b := Units.ext rfl

lemma idl_finU (a : 𝔸[K]ˣ) : idl (finU a) = ideal a := rfl

lemma nF_U {b : Jf K} (hb : b ∈ U K) : nF b = 1 := by
  rw [nF_apply]; exact (finprod_congr fun v => mem_U.1 hb v).trans finprod_one

lemma infU_principal (x : Kˣ) : (infU (principal x : 𝔸[K]ˣ)).1 = mixedEmbedding K x :=
  (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm

/-- The measure of the set of the ideles whose finite part belongs to `Ô^×` and for which `c` in
the splitting `J^1 = K_∞^1 × J_f` belongs to `B`. -/
lemma db_box {B : Set (E1 K)} {A : Set (J1 K)} (hA : MeasurableSet A)
    (h : ∀ c b, splitJ K (c, b) ∈ A ↔ c ∈ B ∧ b ∈ U K) : db K A = dc K B := by
  have m : Measurable fun p => splitJ K p := (splitJ K).continuous.measurable
  have h1 : db K A = ((dc K).prod (muF K)) ((fun p => splitJ K p) ⁻¹' A) := Measure.map_apply m hA
  have h2 : (fun p => splitJ K p) ⁻¹' A = B ×ˢ (U K : Set (Jf K)) := by
    ext p; exact h p.1 p.2
  rw [h1, h2, Measure.prod_prod, muF_U, mul_one]

lemma continuous_infU : Continuous fun a : J1 K => infU a.1 :=
  continuous_fst.comp ((split K).continuous.comp continuous_subtypeVal)

lemma continuous_finU : Continuous fun a : J1 K => finU a.1 :=
  continuous_snd.comp ((split K).continuous.comp continuous_subtypeVal)

/-! ### The rational numbers -/

/-- The set `{1} × Ẑ^×`. -/
def FQ : Set (J1 ℚ) := {a | infU a.1 = 1 ∧ finU a.1 ∈ U ℚ}

lemma measurable_FQ : MeasurableSet FQ :=
  ((isClosed_singleton (x := (1 : Ei ℚ))).preimage continuous_infU).measurableSet.inter
    (isOpen_U.preimage continuous_finU).measurableSet

lemma db_FQ : db ℚ FQ = 1 := by
  rw [db_box (B := {1}) measurable_FQ fun c b => ?_, dc_one r₁_rat r₂_rat]
  change infU (join (c.1 * iE (-Real.log (nF b))) b) = 1 ∧ finU (join _ b) ∈ U ℚ ↔ _
  rw [infU_join, finU_join]
  refine and_congr_left fun hb => ?_
  rw [nF_U hb, Real.log_one, neg_zero, iE_zero, mul_one, mem_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

instance : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective

/-- For a principal ideal domain every fractional ideal is principal. -/
lemma exists_principal [IsPrincipalIdealRing (𝓞 K)] (I : Frac K) : ∃ x : Kˣ, ideal (principal x) = I := by
  have h1 : classNumber K = 1 := classNumber_eq_one_iff.2 inferInstance
  have h2 : Subsingleton (ClassGroup (𝓞 K)) := (Fintype.card_eq_one_iff_nonempty_unique.1 h1).elim
    fun u => @Unique.instSubsingleton _ u
  have h3 := (ClassGroup.equiv (R := 𝓞 K) K).symm.injective.subsingleton
  have h4 : (I : Frac K ⧸ (toPrincipalIdeal (𝓞 K) K).range) = 1 := Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).1 h4
  exact ⟨x, (ideal_principal x).trans hx⟩

/-- A finite idele of `ℚ` is `q u` with `q ∈ ℚ^×` and `u ∈ Ẑ^×`. -/
lemma exists_qu (b : Jf ℚ) : ∃ q : ℚˣ, ∃ u ∈ U ℚ, b = finU (principal q) * u := by
  obtain ⟨q, hq⟩ := exists_principal (idl b)
  refine ⟨q, (finU (principal q))⁻¹ * b, ?_, by rw [mul_inv_cancel_left]⟩
  rw [← idl_eq_one, map_mul, map_inv, idl_finU, hq, inv_mul_cancel]

/-- The absolute value of the real component. -/
lemma nE_rat (q : ℚˣ) : nE (infU (principal q : 𝔸[ℚ]ˣ)) = |((q : ℚ) : ℝ)| := by
  rw [nE_apply, infU_principal, norm_eq_norm]
  simp

lemma unit_rat {q : ℚˣ} (h : finU (principal q : 𝔸[ℚ]ˣ) ∈ U ℚ) : q = 1 ∨ q = -1 := by
  have h1 : ideleAbs (principal q : 𝔸[ℚ]ˣ) = 1 := (pJ q).2
  rw [ideleAbs_split, nF_U h, mul_one, nE_rat] at h1
  have h2 : |(q : ℚ)| = 1 := by exact_mod_cast h1
  rcases (abs_eq zero_le_one).1 h2 with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

/-- The two elements of `K_∞^1` for `ℚ`. -/
lemma E1_rat (c : Ei ℚ) (hc : nE c = 1) : c = 1 ∨ c = -1 := by
  obtain ⟨v, hv⟩ := exists_real (K := ℚ) r₁_rat
  have e := isEmpty_complex (K := ℚ) r₂_rat
  have sub : Subsingleton {w : InfinitePlace ℚ // w.IsReal} :=
    ⟨fun a b => (hv a).trans (hv b).symm⟩
  rw [nE_apply, norm_eq_prods, Fintype.prod_subsingleton _ v, Fintype.prod_empty, mul_one] at hc
  rcases (abs_eq zero_le_one).1 hc with h | h
  · exact Or.inl (Units.ext (Prod.ext (funext fun w => by rw [hv w, h]; rfl)
      (funext fun w => isEmptyElim w)))
  · exact Or.inr (Units.ext (Prod.ext (funext fun w => by rw [hv w, h]; rfl)
      (funext fun w => isEmptyElim w)))

lemma infU_neg_one : infU (principal (-1 : ℚˣ) : 𝔸[ℚ]ˣ) = -1 := by
  refine Units.ext ?_
  rw [infU_principal, Units.val_neg, Units.val_one, map_neg, map_one]; rfl

lemma finU_neg_one : finU (principal (-1 : ℚˣ) : 𝔸[ℚ]ˣ) ∈ U ℚ := by
  rw [mem_U]; intro v
  have : (finU (principal (-1 : ℚˣ) : 𝔸[ℚ]ˣ)).1 v = -1 := by
    change ((algebraMap ℚ 𝔸ᶠ[ℚ]) ((-1 : ℚˣ) : ℚ)) v = -1
    rw [Units.val_neg, Units.val_one, map_neg, map_one]; rfl
  rw [this, norm_neg, norm_one]

lemma dc_point {c : E1 ℚ} : dc ℚ {c} = 1 := by
  rw [← dc_one r₁_rat r₂_rat, ← measure_preimage_mul (dc ℚ) c⁻¹ {1}]
  congr 1
  ext x
  rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, inv_mul_eq_one, eq_comm]

lemma nE_neg_one : nE (-1 : Ei ℚ) = 1 := by
  rw [← infU_neg_one, nE_rat]; simp

/-- `F = {1} × Ẑ^×` contains exactly one element of each coset of `ℚ^×`. -/
theorem isFund_FQ : IsFund pJ FQ := by
  refine ⟨measurable_FQ, fun a => ?_⟩
  have key : ∃ x : ℚˣ, pJ x * a ∈ FQ := by
    obtain ⟨q, u, hu, hb⟩ := exists_qu (finU a.1)
    have h1 : finU (principal q⁻¹ * a.1) = u := by
      rw [finU_mul, hb, ← mul_assoc, ← finU_mul, ← map_mul, inv_mul_cancel, map_one]
      have : finU (1 : 𝔸[ℚ]ˣ) = 1 := congrArg Prod.snd (map_one (split ℚ))
      rw [this, one_mul]
    have h2 : nE (infU (principal q⁻¹ * a.1)) = 1 := by
      have h3 : ideleAbs (principal q⁻¹ * a.1) = 1 := (pJ q⁻¹ * a).2
      rwa [ideleAbs_split, h1, nF_U hu, mul_one] at h3
    rcases E1_rat _ h2 with h | h
    · exact ⟨q⁻¹, h, by change finU (principal q⁻¹ * a.1) ∈ _; rwa [h1]⟩
    · refine ⟨-1 * q⁻¹, ?_, ?_⟩
      · change infU (principal (-1 * q⁻¹ : ℚˣ) * a.1) = 1
        rw [map_mul, mul_assoc, infU_mul, h, infU_neg_one, neg_mul_neg, one_mul]
      · change finU (principal (-1 * q⁻¹ : ℚˣ) * a.1) ∈ U ℚ
        rw [map_mul, mul_assoc, finU_mul, h1]
        exact mul_mem finU_neg_one hu
  obtain ⟨x, hx⟩ := key
  refine ⟨x, hx, fun y hy => ?_⟩
  have h1 : infU (principal y * a.1) = infU (principal x * a.1) := hy.1.trans hx.1.symm
  rw [infU_mul, infU_mul, mul_left_inj] at h1
  refine Units.ext (mixedEmbedding_injective ℚ ?_)
  rw [← infU_principal, ← infU_principal, h1]

theorem kappa_rat : kappa ℚ = 1 := by
  have h := measure_fund isFund_FQ
  rw [db_FQ, eq_comm, ENNReal.ofReal_eq_one] at h
  exact h

end Arche.Lessons.TateThesis.RationalVolume
