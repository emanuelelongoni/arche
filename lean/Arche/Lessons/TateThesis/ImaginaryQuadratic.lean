import Arche.Lessons.TateThesis.RationalVolume

/-!
# The volume of `J^1 / K^×` for imaginary quadratic fields

Part of nt.tate.eg-volumes: `J^1` is the union of `h` sets `K^× g_i U`, a part of `g_i U` with one
element for each class modulo the `w` units has the measure `2π/w`, and `κ = 2πh/w`.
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
open Arche.Lessons.TateThesis.RationalVolume
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.ImaginaryQuadratic

variable {K : Type*} [Field K] [NumberField K]

/-- If there is only one infinite place, the units of `𝒪` are the roots of unity. -/
lemma units_finite (hR : r₁ K + r₂ K = 1) :
    Finite (𝓞 K)ˣ ∧ Nat.card (𝓞 K)ˣ = Units.torsionOrder K := by
  have h1 : Units.rank K = 0 := by
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    change Fintype.card (InfinitePlace K) = r₁ K + r₂ K at this
    rw [Units.rank, this, hR]
  have h2 := Units.closure_fundSystem_sup_torsion_eq_top K
  have h3 : IsEmpty (Fin (Units.rank K)) := by rw [h1]; infer_instance
  rw [Set.range_eq_empty, Subgroup.closure_empty, bot_sup_eq] at h2
  have h4 : Finite (⊤ : Subgroup (𝓞 K)ˣ) := by rw [← h2]; infer_instance
  refine ⟨Finite.of_equiv _ Subgroup.topEquiv.toEquiv, ?_⟩
  rw [← Subgroup.card_top, ← h2]; rfl

/-- The units of `𝒪` as elements of `K^×`. -/
def un : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

lemma un_injective : Function.Injective (un (K := K)) :=
  Units.map_injective (RingOfIntegers.coe_injective)

/-- The ideal of `x` is `𝒪` if and only if `x` is a unit of `𝒪`. -/
lemma ideal_eq_one (x : Kˣ) : ideal (principal x) = 1 ↔ x ∈ range (un (K := K)) := by
  have key : ∀ y : Kˣ, ideal (principal y) = 1 → ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = y := fun y hy => by
    have h1 : (y : K) ∈ ((ideal (principal y) : Frac K) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [span_unit]; exact FractionalIdeal.mem_spanSingleton_self _ _
    rw [hy, Units.val_one, FractionalIdeal.mem_one_iff] at h1
    exact h1
  constructor
  · intro h
    obtain ⟨a, ha⟩ := key x h
    obtain ⟨b, hb⟩ := key x⁻¹ (by rw [map_inv, map_inv, h, inv_one])
    have h1 : a * b = 1 := RingOfIntegers.coe_injective (by
      rw [map_mul, ha, hb, x.mul_inv, map_one])
    exact ⟨⟨a, b, h1, by rw [mul_comm, h1]⟩, Units.ext ha⟩
  · rintro ⟨u, rfl⟩
    rw [ideal_principal, toPrincipalIdeal_eq_iff, Units.val_one]
    refine le_antisymm (FractionalIdeal.spanSingleton_le_iff_mem.2
      ((FractionalIdeal.mem_one_iff _).2 ⟨u, rfl⟩)) ?_
    rw [FractionalIdeal.one_le]
    refine (FractionalIdeal.mem_spanSingleton _).2 ⟨(u⁻¹ : (𝓞 K)ˣ), ?_⟩
    rw [Algebra.smul_def]
    change algebraMap (𝓞 K) K _ * algebraMap (𝓞 K) K _ = 1
    rw [← map_mul, Units.inv_mul, map_one]

/-- The group of the fractional ideals modulo the principal ones. -/
abbrev Cl (K : Type*) [Field K] [NumberField K] := Frac K ⧸ (toPrincipalIdeal (𝓞 K) K).range

lemma card_Cl : Nat.card (Cl K) = classNumber K := by
  rw [← Nat.card_congr (ClassGroup.equiv (R := 𝓞 K) K).toEquiv, Nat.card_eq_fintype_card]; rfl

instance : Finite (Cl K) := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 K) K).toEquiv

/-- An element `g_i` of `J^1` for each ideal class. -/
lemma exists_g (C : Cl K) : ∃ g : J1 K, ((ideal g.1 : Frac K) : Cl K) = C := by
  obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective C
  obtain ⟨a, ha, rfl⟩ := ideal_onto I
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The set `g_i U`, where `U` is the group of the ideles with the finite part in `Ô^×`. -/
def gU (g : J1 K) : Set (J1 K) := {a | ideal a.1 = ideal g.1}

lemma measurable_gU (g : J1 K) : MeasurableSet (gU g) :=
  (measurable_idl.comp continuous_finU.measurable) (measurableSet_singleton (ideal g.1))

lemma mem_gU_one {a : J1 K} : a ∈ gU 1 ↔ finU a.1 ∈ U K := by
  rw [← idl_eq_one, idl_finU]
  change ideal a.1 = ideal (1 : 𝔸[K]ˣ) ↔ _
  rw [map_one]

/-- The group `U` has the measure of `K_∞^1`, and so has `g_i U`. -/
lemma db_gU (g : J1 K) : db K (gU g) = dc K univ := by
  have h1 : db K (gU (1 : J1 K)) = dc K univ :=
    db_box (measurable_gU 1) fun c b => by
      rw [mem_gU_one]
      change finU (join _ b) ∈ U K ↔ _
      rw [finU_join]; simp
  rw [← h1, ← measure_preimage_mul (db K) g⁻¹ (gU 1)]
  congr 1
  ext a
  change ideal a.1 = ideal g.1 ↔ ideal (g.1⁻¹ * a.1) = ideal (1 : 𝔸[K]ˣ)
  rw [map_mul, map_inv, map_one, inv_mul_eq_one, eq_comm]

/-- A measurable part of `g U` that contains one element of each class modulo the units of `𝒪`. -/
structure IsPiece (g : J1 K) (A : Set (J1 K)) : Prop where
  meas : MeasurableSet A
  sub : A ⊆ gU g
  uniq : ∀ a ∈ gU g, ∃! u : (𝓞 K)ˣ, pJ (un u) * a ∈ A

lemma ideal_mul (x : Kˣ) (a : J1 K) : ideal (pJ x * a).1 = ideal (principal x) * ideal a.1 :=
  map_mul ideal (principal x) a.1

/-- Two elements `a`, `x a` of `g U` differ by a unit of `𝒪`, and conversely. -/
lemma mem_gU_mul {g a : J1 K} (ha : a ∈ gU g) (x : Kˣ) :
    pJ x * a ∈ gU g ↔ x ∈ range (un (K := K)) := by
  rw [← ideal_eq_one]
  change ideal (pJ x * a).1 = ideal g.1 ↔ _
  rw [ideal_mul, ← show ideal a.1 = ideal g.1 from ha, mul_eq_right]

/-- An element of each class of `K^×` modulo the units of `𝒪`. -/
def rep (x : Kˣ) : Kˣ := (QuotientGroup.mk (s := (un (K := K)).range) x).out

lemma rep_unit (u : (𝓞 K)ˣ) (x : Kˣ) : rep (un u * x) = rep x := by
  rw [rep, rep]; congr 1
  refine QuotientGroup.eq.2 ⟨u⁻¹, ?_⟩
  rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul, map_inv]

lemma exists_rep (x : Kˣ) : ∃ u : (𝓞 K)ˣ, rep x = un u * x := by
  obtain ⟨u, hu⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (un (K := K)).range) x)).symm
  exact ⟨u, by rw [hu, mul_comm, mul_inv_cancel_left]; rfl⟩

/-- Such a part exists. -/
lemma exists_piece (g : J1 K) : ∃ A, IsPiece g A := by
  have hF := isFund_FF (K := K)
  refine ⟨gU g ∩ ⋃ x : Kˣ, ⋃ _ : rep x = x, (pJ x⁻¹ * ·) ⁻¹' FF K, ⟨(measurable_gU g).inter
    (MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => measurable_const_mul _ hF.meas),
    inter_subset_left, fun a ha => ?_⟩⟩
  obtain ⟨y, hy, hu⟩ := hF.uniq a
  obtain ⟨u, hu'⟩ := exists_rep y⁻¹
  have key (v : (𝓞 K)ˣ) : (pJ (un v) * a ∈ gU g ∩ ⋃ x : Kˣ, ⋃ _ : rep x = x, (pJ x⁻¹ * ·) ⁻¹' FF K) ↔
      un v * y⁻¹ = rep y⁻¹ := by
    rw [mem_inter_iff, mem_gU_mul ha]
    simp only [mem_range_self, true_and, mem_iUnion, mem_preimage, exists_prop]
    constructor
    · rintro ⟨x, hx, h⟩
      rw [← mul_assoc, ← map_mul] at h
      have h1 : x = un v * y⁻¹ := by rw [← hu _ h]; group
      rw [← h1, ← hx, h1, rep_unit]
    · intro h
      refine ⟨un v * y⁻¹, by rw [rep_unit, h], ?_⟩
      rw [← mul_assoc, ← map_mul]
      convert hy using 3
      group
  refine ⟨u, (key u).2 hu'.symm, fun v hv => un_injective ?_⟩
  exact mul_right_cancel (((key v).1 hv).trans hu')

/-- A part of `g U` with one element of each class modulo the `w` units has `1/w` of the measure
of `K_∞^1`. -/
lemma piece_measure (hR : r₁ K + r₂ K = 1) {g : J1 K} {A : Set (J1 K)} (h : IsPiece g A) :
    Units.torsionOrder K * db K A = dc K univ := by
  obtain ⟨hf, hc⟩ := units_finite hR
  have m (u : (𝓞 K)ˣ) : MeasurableSet ((pJ (un u) * ·) ⁻¹' A : Set (J1 K)) :=
    measurable_const_mul _ h.meas
  have e : gU g = ⋃ u : (𝓞 K)ˣ, (pJ (un u) * ·) ⁻¹' A := by
    ext a
    rw [mem_iUnion]
    constructor
    · intro ha; exact (h.uniq a ha).exists
    · rintro ⟨u, hu⟩
      have h1 := (mem_gU_mul (h.sub hu) (un u⁻¹)).2 (mem_range_self _)
      change pJ (un u⁻¹) * (pJ (un u) * a) ∈ _ at h1
      rwa [map_inv, map_inv, inv_mul_cancel_left] at h1
  have d : Pairwise (Function.onFun Disjoint fun u : (𝓞 K)ˣ => (pJ (un u) * ·) ⁻¹' A) :=
    fun u v huv => Set.disjoint_left.2 fun a hu hv => huv
      ((h.uniq a (e ▸ mem_iUnion.2 ⟨u, hu⟩)).unique hu hv)
  rw [← db_gU g, e, measure_iUnion d m]
  simp only [measure_preimage_mul]
  rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, hc]; rfl

/-- `J^1` is the union of the `h` sets `K^× g_i U`, so parts of the sets `g_i U` give together one
element of each coset of `K^×`. -/
theorem isFund_pieces {g : Cl K → J1 K} (hg : ∀ C, ((ideal (g C).1 : Frac K) : Cl K) = C)
    {A : Cl K → Set (J1 K)} (h : ∀ C, IsPiece (g C) (A C)) : IsFund pJ (⋃ C, A C) := by
  refine ⟨MeasurableSet.iUnion fun C => (h C).meas, fun b => ?_⟩
  have cls {C : Cl K} {x : Kˣ} (hx : pJ x * b ∈ gU (g C)) : C = ((ideal b.1 : Frac K) : Cl K) := by
    rw [← hg C, ← show ideal (pJ x * b).1 = ideal (g C).1 from hx, ideal_mul, mul_comm]
    refine QuotientGroup.eq.2 ⟨x⁻¹, ?_⟩
    rw [map_inv, ← ideal_principal, mul_inv_rev, inv_mul_cancel_right]
  obtain ⟨x, hx⟩ := QuotientGroup.eq.1 (hg ((ideal b.1 : Frac K) : Cl K)).symm
  have h1 : pJ x * b ∈ gU (g ((ideal b.1 : Frac K) : Cl K)) := by
    change ideal (pJ x * b).1 = _
    rw [ideal_mul, ideal_principal, hx, mul_comm, mul_inv_cancel_left]
  obtain ⟨u, hu, hu'⟩ := (h _).uniq _ h1
  refine ⟨un u * x, mem_iUnion.2 ⟨_, by rwa [map_mul, mul_assoc]⟩, fun y hy => ?_⟩
  obtain ⟨C, hC⟩ := mem_iUnion.1 hy
  obtain rfl := cls ((h C).sub hC)
  have h2 : pJ (y * x⁻¹) * (pJ x * b) = pJ y * b := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
  obtain ⟨v, hv⟩ := (mem_gU_mul h1 (y * x⁻¹)).1 (by rw [h2]; exact (h _).sub hC)
  rw [← hu' v (by change pJ (un v) * _ ∈ _; rwa [hv, h2]), hv, inv_mul_cancel_right]

/-- `w κ = h dc(K_∞^1)`. -/
theorem class_count (hR : r₁ K + r₂ K = 1) :
    Units.torsionOrder K * ENNReal.ofReal (kappa K) = classNumber K * dc K univ := by
  choose g hg using exists_g (K := K)
  choose A hA using fun C => exists_piece (g C)
  have d : Pairwise (Function.onFun Disjoint A) := fun C C' hC => Set.disjoint_left.2 fun a h h' =>
    hC (by rw [← hg C, ← hg C', ← show ideal a.1 = ideal (g C).1 from (hA C).sub h,
      ← show ideal a.1 = ideal (g C').1 from (hA C').sub h'])
  rw [← measure_fund (isFund_pieces hg hA), measure_iUnion d fun C => (hA C).meas,
    ← ENNReal.tsum_mul_left]
  simp only [piece_measure hR (hA _)]
  rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, card_Cl]; rfl

/-- For an imaginary quadratic field `κ = 2πh/w`. -/
theorem kappa_quadratic (h1 : r₁ K = 0) (h2 : r₂ K = 1) :
    kappa K = 2 * Real.pi * classNumber K / Units.torsionOrder K := by
  have h := congrArg ENNReal.toReal (class_count (K := K) (by rw [h1, h2]))
  rw [dc_circle h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    kappa_pos.le, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at h
  have h0 : (Units.torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Units.torsionOrder_ne_zero K)
  rw [eq_div_iff h0]; linarith

end Arche.Lessons.TateThesis.ImaginaryQuadratic
