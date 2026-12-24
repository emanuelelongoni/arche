import Arche.Lessons.Adeles.Minkowski

/-!
# The ideles of absolute value one modulo the field

Numbers of the field bring both an idele and its inverse into one compact set, and only finitely
many corrections are possible. So the quotient of `J¹` by the multiplicative group is compact.
-/

open Set Filter Topology IsDedekindDomain NumberField
open scoped RestrictedProduct NumberField.AdeleRing Pointwise
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ProductFormula Arche.Lessons.Adeles.Adeles
open Arche.Lessons.Adeles.Minkowski
set_option linter.dupNamespace false
noncomputable section
namespace Arche.Lessons.Adeles.Ideles

variable {K : Type*} [Field K] [NumberField K]

/-- The units of `𝒪_v`, as a subgroup of the multiplicative group of `K_v`. -/
abbrev unitsAt (v : FinPlace K) : Subgroup (v.adicCompletion K)ˣ :=
  (Submonoid.ofClass (v.adicCompletionIntegers K)).units

theorem mem_unitsAt {v : FinPlace K} {u : (v.adicCompletion K)ˣ} :
    u ∈ unitsAt v ↔ (u : v.adicCompletion K) ∈ v.adicCompletionIntegers K ∧
      ((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K :=
  Iff.rfl

theorem isOpen_unitsAt (v : FinPlace K) : IsOpen (unitsAt v : Set (v.adicCompletion K)ˣ) :=
  ((isOpen_integers v).preimage Units.continuous_val).inter
    ((isOpen_integers v).preimage Units.continuous_coe_inv)

variable (K) in
/-- The idele group with the topology of its definition: the basic open sets are the products of
open sets in the groups `K_vˣ`, almost all of them equal to the group of the units of `𝒪_v`. -/
abbrev IdeleProduct := (∀ v : InfinitePlace K, v.Completionˣ) ×
  Πʳ v : FinPlace K, [(v.adicCompletion K)ˣ, (unitsAt v : Set (v.adicCompletion K)ˣ)]

/-- The components of an idele. -/
def components : 𝔸[K]ˣ ≃ IdeleProduct K where
  toFun a := (fun v => ⟨a.1.1 v, a⁻¹.1.1 v, congrArg (fun x : 𝔸[K] => x.1 v) a.mul_inv,
      congrArg (fun x : 𝔸[K] => x.1 v) a.inv_mul⟩,
    ⟨fun v => ⟨a.1.2 v, a⁻¹.1.2 v, congrArg (fun x : 𝔸[K] => x.2 v) a.mul_inv,
      congrArg (fun x : 𝔸[K] => x.2 v) a.inv_mul⟩, by
        filter_upwards [a.1.2.2, a⁻¹.1.2.2] with v h1 h2 using ⟨h1, h2⟩⟩)
  invFun b :=
    { val := (fun v => b.1 v, ⟨fun v => b.2 v, by filter_upwards [b.2.2] with v h using h.1⟩)
      inv := (fun v => ((b.1 v)⁻¹ : v.Completionˣ),
        ⟨fun v => ((b.2 v)⁻¹ : (v.adicCompletion K)ˣ), by
          filter_upwards [b.2.2] with v h using h.2⟩)
      val_inv := Prod.ext (funext fun v => (b.1 v).mul_inv)
        (FiniteAdeleRing.ext K fun v => (b.2 v).mul_inv)
      inv_val := Prod.ext (funext fun v => (b.1 v).inv_mul)
        (FiniteAdeleRing.ext K fun v => (b.2 v).inv_mul) }
  left_inv a := Units.ext rfl
  right_inv b := Prod.ext (funext fun v => Units.ext rfl)
    (RestrictedProduct.ext _ _ fun v => Units.ext rfl)

/-- Step 1, the first half: the inclusion of the ideles in the adeles and the inversion are
continuous for the topology of the ideles. -/
theorem continuous_components_symm : Continuous (components (K := K)).symm := by
  have cf (φ : ∀ v : FinPlace K, (v.adicCompletion K)ˣ → v.adicCompletion K)
      (hφ : ∀ v, Continuous (φ v)) (h : ∀ v, ∀ u ∈ unitsAt v, φ v u ∈ v.adicCompletionIntegers K) :
      Continuous (RestrictedProduct.map (𝓕 := cofinite)
        (C := fun v : FinPlace K => (unitsAt v : Set (v.adicCompletion K)ˣ))
        (D := fun v : FinPlace K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
        φ (Eventually.of_forall h)) :=
    RestrictedProduct.mapAlong_continuous (fun v : FinPlace K => (v.adicCompletion K)ˣ)
      (fun v : FinPlace K => v.adicCompletion K)
      (A₁ := fun v => (unitsAt v : Set (v.adicCompletion K)ˣ))
      (A₂ := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      id tendsto_id φ (Eventually.of_forall h) hφ
  have ci (v : InfinitePlace K) : Continuous fun b : IdeleProduct K => b.1 v :=
    (continuous_apply v).comp (continuous_fst (X := ∀ v : InfinitePlace K, v.Completionˣ))
  have cs : Continuous fun b : IdeleProduct K => b.2 := continuous_snd
  have i1 : Continuous fun b : IdeleProduct K => (fun v => (b.1 v : v.Completion) : K∞) :=
    continuous_pi fun v => Units.continuous_val.comp (ci v)
  have i2 : Continuous fun b : IdeleProduct K =>
      (fun v => (((b.1 v)⁻¹ : v.Completionˣ) : v.Completion) : K∞) :=
    continuous_pi fun v => Units.continuous_coe_inv.comp (ci v)
  have f1 := (cf (fun v u => u) (fun v => Units.continuous_val) fun v u hu => hu.1).comp cs
  have f2 := (cf (fun v u => (u⁻¹ : (v.adicCompletion K)ˣ)) (fun v => Units.continuous_coe_inv)
    fun v u hu => hu.2).comp cs
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact i1.prodMk f1
  · exact i2.prodMk f2

/-- Step 1, the second half: a basic open set of ideles is given by open conditions on the idele
and its inverse in the adele ring. -/
theorem continuous_components : Continuous (components (K := K)) := by
  refine Continuous.prodMk (continuous_pi fun v => Units.continuous_iff.2
    ⟨(continuous_inf v).comp Units.continuous_val,
      (continuous_inf v).comp Units.continuous_coe_inv⟩) (continuous_iff_continuousAt.2 fun a => ?_)
  intro U hU
  obtain ⟨T, V, hV, ha, hbox⟩ := exists_box (R := fun v : FinPlace K => (v.adicCompletion K)ˣ)
    (A := fun v => (unitsAt v : Set (v.adicCompletion K)ˣ)) isOpen_unitsAt _ hU
  have c (v : FinPlace K) : Continuous fun b : 𝔸[K]ˣ => (components b).2 v :=
    Units.continuous_iff.2 ⟨(continuous_fin v).comp Units.continuous_val,
      (continuous_fin v).comp Units.continuous_coe_inv⟩
  have n0 : ∀ᶠ b : 𝔸[K]ˣ in 𝓝 a, ∀ v ∈ T, (components b).2 v ∈ V v :=
    (Filter.eventually_all_finset T).2 fun v _ => (c v).continuousAt (hV v)
  have n1 : ∀ᶠ b : 𝔸[K]ˣ in 𝓝 a, ∀ v ∉ T, b.1.2 v ∈ v.adicCompletionIntegers K :=
    ((isOpen_integral_off (T : Set (FinPlace K))).preimage Units.continuous_val).mem_nhds
      fun v hv => (ha v hv).1
  have n2 : ∀ᶠ b : 𝔸[K]ˣ in 𝓝 a, ∀ v ∉ T, b⁻¹.1.2 v ∈ v.adicCompletionIntegers K :=
    ((isOpen_integral_off (T : Set (FinPlace K))).preimage Units.continuous_coe_inv).mem_nhds
      fun v hv => (ha v hv).2
  change ∀ᶠ b : 𝔸[K]ˣ in 𝓝 a, (components b).2 ∈ U
  filter_upwards [n0, n1, n2] with b h0 h1 h2
  exact hbox _ h0 fun v hv => ⟨h1 v hv, h2 v hv⟩

/-- Step 1. Mathlib's topology on the units of the adele ring, which is by definition the one
given by `a ↦ (a, a⁻¹)`, is the restricted product topology of the idele group. -/
def ideleHomeo : 𝔸[K]ˣ ≃ₜ IdeleProduct K where
  toEquiv := components
  continuous_toFun := continuous_components
  continuous_invFun := continuous_components_symm

/-- An idele and its inverse. -/
def pair (a : 𝔸[K]ˣ) : 𝔸[K] × 𝔸[K] := (a.1, a⁻¹.1)

/-- Step 1. The map `a ↦ (a, a⁻¹)` is a homeomorphism onto the closed set given by `x y = 1`. -/
theorem isClosedEmbedding_pair :
    IsClosedEmbedding (pair (K := K)) ∧ range (pair (K := K)) = {p | p.1 * p.2 = 1} := by
  have := topologicalRing (K := K)
  have := hausdorff (K := K)
  have r : range (pair (K := K)) = {p | p.1 * p.2 = 1} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨a, h⟩
      rw [← h]
      exact a.mul_inv
    · intro h
      exact ⟨⟨x, y, h, (mul_comm y x).trans h⟩, rfl⟩
  have ind : IsInducing (pair (K := K)) := by
    have h := (Homeomorph.prodCongr (Homeomorph.refl 𝔸[K])
      (MulOpposite.opHomeomorph (M := 𝔸[K])).symm).isInducing.comp
        (Units.isInducing_embedProduct (M := 𝔸[K]))
    exact h
  refine ⟨⟨⟨ind, fun a b h => Units.ext (congrArg Prod.fst h)⟩, ?_⟩, r⟩
  rw [r]
  exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

/-- Step 2. The group `J¹` is closed in the idele group. -/
theorem isClosed_J1 : IsClosed (J1 K : Set 𝔸[K]ˣ) :=
  isClosed_singleton.preimage continuous_ideleAbs

/-- The principal ideles, as a subgroup of `J¹`. -/
abbrev principalJ1 (K : Type*) [Field K] [NumberField K] : Subgroup (J1 K) :=
  (principal (K := K)).range.subgroupOf (J1 K)

/-- Step 2. The multiplicative group of the field is discrete in `J¹`, since the field is discrete
in the adele ring. -/
theorem discrete_principal : DiscreteTopology (principalJ1 K) := by
  have := discrete_field (K := K)
  let f : principalJ1 K → range (algebraMap K 𝔸[K]) := fun a => ⟨(a.1.1 : 𝔸[K]), by
    obtain ⟨x, hx⟩ := a.2
    exact ⟨x, congrArg Units.val hx⟩⟩
  have hf : Continuous f := (Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  refine DiscreteTopology.of_continuous_injective hf fun a b h => ?_
  exact Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))

/-- Step 3, the compact set `W` of the adeles that are at most as large as `b` at all places. -/
def box (b : 𝔸[K]ˣ) : Set 𝔸[K] :=
  {w | (∀ v, ‖w.1 v‖ ≤ ‖b.1.1 v‖) ∧ ∀ v, ‖w.2 v‖ ≤ ‖b.1.2 v‖}

theorem isCompact_box (b : 𝔸[K]ˣ) : IsCompact (box b) := by
  have h1 : IsCompact {x : K∞ | ∀ v, ‖x v‖ ≤ ‖b.1.1 v‖} := by
    have h := isCompact_univ_pi fun v : InfinitePlace K => isCompact_inf_ball v ‖b.1.1 v‖
    rwa [show univ.pi (fun v : InfinitePlace K => {x : v.Completion | ‖x‖ ≤ ‖b.1.1 v‖}) =
      {x : K∞ | ∀ v, ‖x v‖ ≤ ‖b.1.1 v‖} from Set.ext fun x => mem_univ_pi] at h
  have h2 (v : FinPlace K) : IsCompact {x : v.adicCompletion K | ‖x‖ ≤ ‖b.1.2 v‖} := by
    have hb := idele_ne_fin b v
    convert (isCompact_integers v).image (f := fun x => b.1.2 v * x)
      (continuous_const.mul continuous_id) using 1
    ext x
    refine ⟨fun hx => ⟨(b.1.2 v)⁻¹ * x, ?_, mul_inv_cancel_left₀ hb x⟩, ?_⟩
    · change ‖(b.1.2 v)⁻¹ * x‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hb), mul_one]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      change ‖b.1.2 v * y‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hy
  refine compact_adele_box _ h1 _ h2 ?_
  filter_upwards [idele_norm_eq_one b] with v hv x hx
  exact (mem_integers_iff v x).2 (hv ▸ hx)

variable (K) in
/-- Step 3. There are ideles of large absolute value. -/
theorem exists_large (c : ℝ) : ∃ b : 𝔸[K]ˣ, c ≤ ideleAbs b := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  have h0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  obtain ⟨b, h1, h2⟩ := exists_idele (fun v : InfinitePlace K => (((n + 1 : ℕ) : K) : v.Completion))
    (fun v : FinPlace K => (1 : v.adicCompletion K))
    (fun v => by rw [← norm_pos_iff, norm_nat_inf]; positivity) (fun v => one_ne_zero)
    (Eventually.of_forall fun v => norm_one)
  refine ⟨b, ?_⟩
  rw [ideleAbs_apply]
  simp only [h1, h2, absInf, norm_nat_inf, norm_one, finprod_one, mul_one,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have h3 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  calc c ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    _ ≤ _ := le_self_pow₀ h3 Module.finrank_pos.ne'

/-- Minkowski's theorem for ideles, with the conclusion as a statement on the box. -/
theorem exists_mul_mem_box (a b : 𝔸[K]ˣ) (h : bound K ≤ ideleAbs (a⁻¹ * b)) :
    ∃ x : Kˣ, ((principal x * a : 𝔸[K]ˣ) : 𝔸[K]) ∈ box b := by
  obtain ⟨x, hx, h1, h2⟩ := minkowski.2 _ h
  refine ⟨Units.mk0 x hx, fun v => ?_, fun v => ?_⟩
  · have h3 : ‖(x : v.Completion)‖ ≤ ‖a⁻¹.1.1 v * b.1.1 v‖ :=
      le_of_pow_le_pow_left₀ v.mult_ne_zero (norm_nonneg _) (h1 v)
    have e : a⁻¹.1.1 v * a.1.1 v = 1 := congrArg (fun x : 𝔸[K] => x.1 v) a.inv_mul
    change ‖(algebraMap K 𝔸[K] x).1 v * a.1.1 v‖ ≤ _
    rw [coe_inf, norm_mul]
    calc _ ≤ ‖a⁻¹.1.1 v * b.1.1 v‖ * ‖a.1.1 v‖ := by gcongr
      _ = ‖(a⁻¹.1.1 v * a.1.1 v) * b.1.1 v‖ := by rw [← norm_mul]; congr 1; ring
      _ = _ := by rw [e, one_mul]
  · have h3 : ‖(x : v.adicCompletion K)‖ ≤ ‖a⁻¹.1.2 v * b.1.2 v‖ := h2 v
    have e : a⁻¹.1.2 v * a.1.2 v = 1 := congrArg (fun x : 𝔸[K] => x.2 v) a.inv_mul
    change ‖(x : v.adicCompletion K) * a.1.2 v‖ ≤ _
    rw [norm_mul]
    calc _ ≤ ‖a⁻¹.1.2 v * b.1.2 v‖ * ‖a.1.2 v‖ := by gcongr
      _ = ‖(a⁻¹.1.2 v * a.1.2 v) * b.1.2 v‖ := by rw [← norm_mul]; congr 1; ring
      _ = _ := by rw [e, one_mul]

variable (K) in
/-- Step 3. There are a compact set `W` of adeles and a finite set `T` of numbers different from
zero such that every `a` in `J¹` has a multiple `x a` in `W` whose inverse is in `T⁻¹ W`. -/
theorem exists_two_small : ∃ W : Set 𝔸[K], IsCompact W ∧ ∃ T : Set Kˣ, T.Finite ∧
    ∀ a ∈ J1 K, ∃ x : Kˣ, ((principal x * a : 𝔸[K]ˣ) : 𝔸[K]) ∈ W ∧
      ∃ t ∈ T, ∃ w ∈ W, (((principal x * a)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) = (principal t⁻¹ : 𝔸[K]ˣ) * w := by
  have := topologicalRing (K := K)
  obtain ⟨b, hb⟩ := exists_large K (bound K)
  have cW := isCompact_box b
  refine ⟨box b, cW, {t : Kˣ | algebraMap K 𝔸[K] t ∈ box b * box b},
    (finite_of_compact (cW.mul cW)).preimage (f := ((↑) : Kˣ → K)) Units.val_injective.injOn,
    fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := exists_mul_mem_box a b (by
    rwa [map_mul, map_inv, mem_J1.1 ha, inv_one, one_mul])
  obtain ⟨y, hy⟩ := exists_mul_mem_box a⁻¹ b (by
    rwa [inv_inv, map_mul, mem_J1.1 ha, one_mul])
  have e : principal (x * y) = (principal x * a) * (principal y * a⁻¹) := by
    rw [map_mul, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  refine ⟨x, hx, x * y, ?_, _, hy, ?_⟩
  · exact ⟨_, hx, _, hy, (congrArg Units.val e).symm⟩
  · rw [← Units.val_mul, map_inv, e]
    rw [mul_inv (principal x * a), inv_mul_cancel_right]

variable (K) in
/-- Step 4. There is a compact set `E` in `J¹` with `J¹ = Kˣ E`. -/
theorem exists_compact_J1 : ∃ E : Set 𝔸[K]ˣ, IsCompact E ∧ E ⊆ J1 K ∧
    ∀ a ∈ J1 K, ∃ x : Kˣ, ∃ e ∈ E, a = principal x * e := by
  have := topologicalRing (K := K)
  obtain ⟨W, hW, T, hT, h⟩ := exists_two_small K
  let W' : Set 𝔸[K] := ⋃ t ∈ T, (fun w => ((principal t⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) * w) '' W
  have hW' : IsCompact W' := hT.isCompact_biUnion fun t _ => hW.image
    (continuous_const.mul continuous_id)
  refine ⟨pair ⁻¹' (W ×ˢ W') ∩ J1 K,
    (isClosedEmbedding_pair.1.isCompact_preimage (hW.prod hW')).inter_right isClosed_J1,
    inter_subset_right, fun a ha => ?_⟩
  obtain ⟨x, h1, t, ht, w, hw, h2⟩ := h a ha
  refine ⟨x⁻¹, principal x * a, ⟨⟨h1, mem_iUnion₂.2 ⟨t, ht, w, hw, h2.symm⟩⟩,
    mul_mem (principal_mem_J1 x) ha⟩, ?_⟩
  rw [map_inv, inv_mul_cancel_left]

/-- nt.adeles.ideles.proof. (a) `J¹` is closed in the idele group, and the multiplicative group of
the field is a discrete subgroup of `J¹`. (b) There is a compact set `E ⊆ J¹` with `J¹ = Kˣ E`,
and the quotient `J¹ / Kˣ` is compact. -/
theorem ideles :
    (IsClosed (J1 K : Set 𝔸[K]ˣ) ∧ (∀ x : Kˣ, principal x ∈ J1 K) ∧
      DiscreteTopology (principalJ1 K)) ∧
    (∃ E : Set 𝔸[K]ˣ, IsCompact E ∧ E ⊆ J1 K ∧
      ∀ a ∈ J1 K, ∃ x : Kˣ, ∃ e ∈ E, a = principal x * e) ∧
    CompactSpace (J1 K ⧸ principalJ1 K) := by
  refine ⟨⟨isClosed_J1, principal_mem_J1, discrete_principal⟩, exists_compact_J1 K, ⟨?_⟩⟩
  obtain ⟨E, hE, hEJ, h⟩ := exists_compact_J1 K
  have hE' : IsCompact ((↑) ⁻¹' E : Set (J1 K)) :=
    isClosed_J1.isClosedEmbedding_subtypeVal.isCompact_preimage hE
  have im := hE'.image (continuous_quotient_mk' (s := QuotientGroup.leftRel (principalJ1 K)))
  convert im
  refine (eq_univ_of_forall fun t => ?_).symm
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨x, e, he, hxe⟩ := h a a.2
  refine ⟨⟨e, hEJ he⟩, he, QuotientGroup.eq.2 ⟨x, ?_⟩⟩
  change principal x = e⁻¹ * (a : 𝔸[K]ˣ)
  rw [hxe, mul_comm (principal x), inv_mul_cancel_left]

/-- The remark of nt.adeles.ideles.proof: the whole quotient `J / Kˣ` is not compact, because the
absolute value is a continuous function on it that is not bounded. -/
theorem not_compact : ¬ CompactSpace (𝔸[K]ˣ ⧸ (principal (K := K)).range) := by
  intro hc
  let f : 𝔸[K]ˣ ⧸ (principal (K := K)).range → ℝ := QuotientGroup.lift _ (ideleAbs (K := K)) (by
    rintro _ ⟨x, rfl⟩; exact principal_mem_J1 x)
  have hf : Continuous f := continuous_ideleAbs.quotient_lift _
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  obtain ⟨b, hb⟩ := exists_large K (M + 1)
  have : ideleAbs b ≤ M := hM ⟨(b : 𝔸[K]ˣ ⧸ (principal (K := K)).range), rfl⟩
  linarith

end Arche.Lessons.Adeles.Ideles
