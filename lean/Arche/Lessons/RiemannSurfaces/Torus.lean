import Arche.Lessons.RiemannSurfaces.EgSphereTorus
import Arche.Lessons.RiemannSurfaces.Iso
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Topology.Homotopy.Lifting

/-!
Holomorphic maps between tori, by lifting to the plane.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Torus
open Shared Functions Degree Iso EgSphereTorus
set_option linter.unusedSectionVars false

variable {Λ Λ' : Submodule ℤ ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ']

/-! ### Step 1: the lift -/

lemma proj_covering : IsCoveringMap (proj Λ) :=
  (Λ.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    ⟨‹DiscreteTopology Λ›⟩).isCoveringMap

/-- A holomorphic map between tori comes from an entire function. -/
lemma lift {f : Tor Λ → Tor Λ'} (hf : Holo f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, f (proj Λ z) = proj Λ' (F z) := by
  obtain ⟨e₀, he⟩ := proj_surj (Λ := Λ') (f (proj Λ 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := proj_covering.existsUnique_continuousMap_lifts
    (⟨f ∘ proj Λ, hf.continuous.comp proj_cont⟩ : C(ℂ, Tor Λ')) 0 e₀ he
  have hF (z) : proj Λ' (F z) = f (proj Λ z) := congrFun hF z
  refine ⟨F, fun z => ?_, fun z => (hF z).symm⟩
  -- in charts `F` is `f`
  obtain ⟨e, he, hz, -, -, hk⟩ := chartFor (Λ := Λ') (F z)
  have h1 : HoloAt (fun w => e (f (proj Λ w))) z :=
    ContMDiffAt.comp z (g := e) (contMDiffAt_of_mem_maximalAtlas he (by rw [← hF]; exact hz))
      ((hf.comp proj_holo) z)
  have h2 : F =ᶠ[𝓝 z] fun w => e (f (proj Λ w)) := by
    filter_upwards [F.continuous.continuousAt.eventually hk] with w hw
    rw [← hF, hw]
  exact ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)).congr_of_eventuallyEq h2

/-- The lift is `z ↦ a z + b`, since its derivative is an elliptic function without poles. -/
lemma linear [IsZLattice ℝ Λ] {f : Tor Λ → Tor Λ'} (hf : Holo f) :
    ∃ a b : ℂ, (∀ l ∈ Λ, a * l ∈ Λ') ∧ ∀ z, f (proj Λ z) = proj Λ' (a * z + b) := by
  obtain ⟨F, hF, h⟩ := lift hf
  -- the differences are constant
  have diff (l : ℂ) (hl : l ∈ Λ) (z w : ℂ) : F (z + l) - F z = F (w + l) - F w := by
    have m (z) : F (z + l) - F z ∈ Λ' := by
      rw [← proj_eq, ← h, ← h, proj_add z hl]
    let g : ℂ → Λ' := fun z => ⟨F (z + l) - F z, m z⟩
    have cg : Continuous g := by
      have := hF.continuous
      exact Continuous.subtype_mk (by fun_prop) _
    exact congrArg Subtype.val
      (cg.isConst_of_preconnectedSpace z w)
  have per (z l : ℂ) (hl : l ∈ Λ) : deriv F (z + l) = deriv F z := by
    have e : (fun w => F (w + l)) = fun w => F w + (F (0 + l) - F 0) := by
      ext w; rw [← diff l hl w 0]; ring
    rw [← deriv_comp_add_const, e, deriv_add_const]
  have dd : Differentiable ℂ (deriv F) := hF.contDiff.differentiable_deriv_two
  have bd := (IsZLattice.isCompact_range_of_periodic Λ (deriv F) dd.continuous
    fun z w hw => per z w hw).isBounded
  have con (z) : deriv F z = deriv F 0 := dd.apply_eq_apply_of_bounded bd z 0
  have form (z) : F z = deriv F 0 * z + F 0 := by
    have d (z) : HasDerivAt (fun z => F z - deriv F 0 * z) 0 z := by
      have := (hF z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv F 0))
      rw [con z, mul_one, sub_self] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) z 0
    simp only [mul_zero, sub_zero] at this
    linear_combination this
  refine ⟨deriv F 0, F 0, fun l hl => ?_, fun z => by rw [h, form]⟩
  have : F (0 + l) - F 0 ∈ Λ' := by rw [← proj_eq, ← h, ← h, proj_add 0 hl]
  rw [zero_add, form l] at this
  simpa using this

/-- Conversely such maps are well defined and holomorphic. -/
lemma affine (a b : ℂ) (h : ∀ l ∈ Λ, a * l ∈ Λ') :
    ∃ f : Tor Λ → Tor Λ', Holo f ∧ ∀ z, f (proj Λ z) = proj Λ' (a * z + b) := by
  let f : Tor Λ → Tor Λ' := fun x => proj Λ' (a * surjInv proj_surj x + b)
  have hf (z) : f (proj Λ z) = proj Λ' (a * z + b) := by
    have := proj_eq.mp (surjInv_eq (proj_surj (Λ := Λ)) (proj Λ z))
    refine proj_eq.mpr ?_
    convert h _ this using 1; ring
  refine ⟨f, holo_of_plane ?_, hf⟩
  have e : f ∘ proj Λ = proj Λ' ∘ fun z => a * z + b := funext hf
  rw [e]
  exact proj_holo.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const : ContDiff ℂ ω fun z => a * z + b).contMDiff

lemma eq_of_plane {f g : Tor Λ → Tor Λ'} (h : ∀ z, f (proj Λ z) = g (proj Λ z)) : f = g := by
  ext1 x; obtain ⟨z, rfl⟩ := proj_surj x; exact h z

/-- For `a ≠ 0` there is no ramification. -/
lemma unramified {f : Tor Λ → Tor Λ'} (hf : Holo f) {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) (p : Tor Λ) : ram f p = 1 := by
  obtain ⟨z, rfl⟩ := proj_surj p
  let A : ℂ → ℂ := fun z => a * z + b
  have hA : Holo A := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hr : OpenPartialHomeomorph.refl ℂ ∈ Charts ℂ := IsManifold.subset_maximalAtlas (by simp)
  have rA : ram A z = 1 := by
    refine ram_one (hA z) hr hr (mem_univ _) (mem_univ _) ?_
    have : HasDerivAt A a z := by
      have := ((hasDerivAt_id z).const_mul a).add_const b
      rw [mul_one] at this; exact this
    exact (show deriv A z ≠ 0 by rw [this.deriv]; exact ha)
  have e : f ∘ proj Λ = proj Λ' ∘ A := funext h
  have r1 := ram_comp (hf (proj Λ z)) (proj_holo z)
  have r2 := ram_comp (proj_holo (Λ := Λ') (A z)) (hA z)
  rw [ram_proj, mul_one] at r1
  rw [ram_proj, rA] at r2
  rw [← r1, e, r2]

/-- The lattice `a Λ`. -/
def scaled (a : ℂ) (Λ : Submodule ℤ ℂ) : AddSubgroup ℂ :=
  Λ.toAddSubgroup.map (AddMonoidHom.mulLeft a)

lemma mem_scaled {a z : ℂ} : z ∈ scaled a Λ ↔ ∃ l ∈ Λ, a * l = z := Iff.rfl

lemma nonconst {f : Tor Λ → Tor Λ'} (hf : Holo f) {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) : ¬ ∃ q, ∀ x, f x = q := by
  rintro ⟨q, hq⟩
  have := punctured (proj Λ 0)
  have r := unramified hf ha h (proj Λ 0)
  have : ∃ᶠ x in 𝓝[≠] (proj Λ 0), f x = q := Frequently.of_forall hq
  have c : (fun _ => q) = f := (funext hq).symm
  rw [ram, analyticOrderNatAt, analyticOrderAt_eq_top.mpr (.of_forall fun z => by
    simp [inCharts, hq])] at r
  exact absurd r (by simp)

/-- For `a ≠ 0` the degree is the index of `a Λ` in `Λ'`. -/
lemma degree_index [IsZLattice ℝ Λ] {f : Tor Λ → Tor Λ'} (hf : Holo f)
    {a b : ℂ} (ha : a ≠ 0) (hl : ∀ l ∈ Λ, a * l ∈ Λ')
    (h : ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) :
    IsDegree f ((scaled a Λ).relIndex Λ'.toAddSubgroup) := by
  obtain ⟨-, -, d, -, hd⟩ := stepTwo hf (nonconst hf ha h)
  let φ : Λ'.toAddSubgroup →+ Tor Λ :=
    ((QuotientAddGroup.mk' Λ.toAddSubgroup).comp (AddMonoidHom.mulLeft a⁻¹)).comp
      Λ'.toAddSubgroup.subtype
  have φe (l) : φ l = proj Λ (a⁻¹ * l) := rfl
  have ker : φ.ker = (scaled a Λ).addSubgroupOf Λ'.toAddSubgroup := by
    ext l
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_scaled, φe,
      show (0 : Tor Λ) = proj Λ 0 from rfl, proj_eq]
    constructor
    · intro k
      exact ⟨a⁻¹ * l, by simpa using Λ.neg_mem k, by field_simp⟩
    · rintro ⟨m, hm, e⟩
      rw [← e]
      have : 0 - a⁻¹ * (a * m) = -m := by field_simp; ring
      rw [this]; exact Λ.neg_mem hm
  have fib : f ⁻¹' {proj Λ' b} = (φ.range : Set (Tor Λ)) := by
    ext x
    obtain ⟨z, rfl⟩ := proj_surj x
    rw [mem_preimage, mem_singleton_iff, h, proj_eq]
    constructor
    · intro k
      have k' : a * z ∈ Λ' := by simpa using Λ'.neg_mem k
      exact ⟨⟨a * z, k'⟩, by rw [φe]; congr 1; field_simp⟩
    · rintro ⟨l, k⟩
      rw [φe, proj_eq] at k
      have := Λ'.neg_mem (Λ'.add_mem (hl _ k) l.2)
      have e : -(a * (z - a⁻¹ * l) + l) = b - (a * z + b) := by field_simp; ring
      rwa [e] at this
  obtain ⟨fi, hs⟩ := hd (proj Λ' b)
  have : d = (scaled a Λ).relIndex Λ'.toAddSubgroup := by
    rw [← hs, finsum_mem_congr rfl fun x _ => unramified hf ha h x,
      finsum_mem_eq_finite_toFinset_sum _ fi, Finset.sum_const, smul_eq_mul, mul_one,
      ← ncard_eq_toFinset_card _ fi, fib, AddSubgroup.relIndex, ← ker, AddSubgroup.index_ker]
    rfl
  exact this ▸ hd

/-! ### Step 2: isomorphic tori -/

/-- If `Λ' = a Λ` with `a ≠ 0`, the map `[z] ↦ [a z]` is bijective. -/
lemma bijective {f : Tor Λ → Tor Λ'} {a b : ℂ} (ha : a ≠ 0)
    (hs : ∀ z, z ∈ Λ' ↔ ∃ l ∈ Λ, a * l = z) (h : ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) :
    Bijective f := by
  constructor
  · intro x y e
    obtain ⟨z, rfl⟩ := proj_surj x
    obtain ⟨w, rfl⟩ := proj_surj y
    rw [h, h, proj_eq, hs] at e
    obtain ⟨l, hl, e⟩ := e
    refine proj_eq.mpr ?_
    have : l = w - z := mul_left_cancel₀ ha (by linear_combination e)
    exact this ▸ hl
  · intro y
    obtain ⟨w, rfl⟩ := proj_surj y
    refine ⟨proj Λ (a⁻¹ * (w - b)), ?_⟩
    rw [h]; congr 1; field_simp; ring

/-- An isomorphism `[z] ↦ [a z + b]` has the degree `1`, so `a Λ = Λ'`. -/
lemma iso_scaled [IsZLattice ℝ Λ] {f : Tor Λ → Tor Λ'} (hf : IsIso f)
    {a b : ℂ} (hl : ∀ l ∈ Λ, a * l ∈ Λ') (h : ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) :
    a ≠ 0 ∧ ∀ z, z ∈ Λ' ↔ ∃ l ∈ Λ, a * l = z := by
  have ha : a ≠ 0 := by
    rintro rfl
    refine nonconstant hf.2.1 ⟨proj Λ' b, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := proj_surj x
    rw [h, zero_mul, zero_add]
  have := degree_unique (degree_index hf.1 ha hl h) (degree_one hf)
  rw [AddSubgroup.relIndex_eq_one] at this
  exact ⟨ha, fun z => ⟨fun hz => mem_scaled.mp (this hz), by rintro ⟨l, m, rfl⟩; exact hl l m⟩⟩

theorem isomorphic [IsZLattice ℝ Λ] : (∃ f : Tor Λ → Tor Λ', IsIso f) ↔
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z, z ∈ Λ' ↔ ∃ l ∈ Λ, a * l = z := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a, b, hl, h⟩ := linear hf.1
    exact ⟨a, iso_scaled hf hl h⟩
  · rintro ⟨a, ha, hs⟩
    obtain ⟨f, hf, h⟩ := affine a 0 fun l hl => (hs _).mpr ⟨l, hl, rfl⟩
    exact ⟨f, hf, bijective ha hs h⟩

/-! ### Step 3: automorphisms that fix the origin -/

variable (Λ) in
/-- The group of the automorphisms of the torus that fix `[0]`. -/
def Aut₀ : Subgroup (Equiv.Perm (Tor Λ)) where
  carrier := {σ | Holo σ ∧ σ (proj Λ 0) = proj Λ 0}
  one_mem' := ⟨contMDiff_id, rfl⟩
  mul_mem' := fun {σ τ} hσ hτ => ⟨hσ.1.comp hτ.1, by
    rw [Equiv.Perm.mul_apply, hτ.2, hσ.2]⟩
  inv_mem' := fun {σ} hσ => by
    refine ⟨?_, by rw [Equiv.Perm.inv_eq_iff_eq, hσ.2]⟩
    have := (inverse ⟨hσ.1, σ.bijective⟩).1
    convert this using 2
    ext1 x
    rw [Equiv.eq_symm_apply, Equiv.ofBijective_apply]
    exact σ.apply_symm_apply x

variable (Λ) in
/-- The numbers `a` with `a Λ = Λ`. -/
def mults : Subgroup ℂˣ where
  carrier := {a | ∀ z : ℂ, z ∈ Λ ↔ (a : ℂ) * z ∈ Λ}
  one_mem' := fun z => by simp
  mul_mem' := fun {a b} ha hb z => by
    rw [hb z, ha, Units.val_mul, mul_assoc]
  inv_mem' := fun {a} ha z => by
    rw [ha (((a⁻¹ : ℂˣ) : ℂ) * z), Units.mul_inv_cancel_left]

lemma exists_auto [IsZLattice ℝ Λ] (σ : Aut₀ Λ) :
    ∃ a : mults Λ, ∀ z, σ.1 (proj Λ z) = proj Λ ((a : ℂˣ) * z) := by
  obtain ⟨σ, hσ, h0⟩ := σ
  obtain ⟨a, b, hl, h⟩ := linear hσ
  obtain ⟨ha, hs⟩ := iso_scaled ⟨hσ, σ.bijective⟩ hl h
  have hb : b ∈ Λ := by
    have := h 0
    rw [h0, proj_eq] at this
    simpa using this
  refine ⟨⟨Units.mk0 a ha, fun z => ⟨hl z, fun hz => ?_⟩⟩, fun z => ?_⟩
  · obtain ⟨l, m, e⟩ := (hs _).mp hz
    exact mul_left_cancel₀ ha e ▸ m
  · rw [show σ (proj Λ z) = _ from h z, proj_add _ hb]; rfl

lemma auto_exists (a : mults Λ) : ∃ σ : Aut₀ Λ, ∀ z, σ.1 (proj Λ z) = proj Λ ((a : ℂˣ) * z) := by
  have ha : ((a : ℂˣ) : ℂ) ≠ 0 := (a : ℂˣ).ne_zero
  obtain ⟨f, hf, h⟩ := affine (Λ := Λ) (Λ' := Λ) (a : ℂˣ) 0 fun l hl => (a.2 l).mp hl
  have hb := bijective ha (fun z => ⟨fun hz => ⟨((a : ℂˣ)⁻¹ : ℂˣ) * z, ?_,
      Units.mul_inv_cancel_left _ _⟩, ?_⟩) h
  · refine ⟨⟨Equiv.ofBijective f hb, hf, ?_⟩, fun z => ?_⟩
    · rw [Equiv.ofBijective_apply, h]; simp
    · simp only [Equiv.ofBijective_apply]; rw [h, add_zero]
  · refine (a.2 _).mpr ?_
    rwa [Units.mul_inv_cancel_left]
  · rintro ⟨l, hl, rfl⟩; exact (a.2 l).mp hl

/-- Multiplications by two numbers that agree on the torus are equal. -/
lemma mult_unique {a c : ℂ} (h : ∀ z, proj Λ (a * z) = proj Λ (c * z)) : a = c := by
  obtain ⟨δ, hδ, g⟩ := gap Λ
  by_contra ne
  have ne : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  let t : ℂ := ((δ / 2 : ℝ) : ℂ) / (c - a)
  have e : c * t - a * t = ((δ / 2 : ℝ) : ℂ) := by rw [← sub_mul]; exact mul_div_cancel₀ _ ne
  have := g _ (proj_eq.mp (h t)) (by
    rw [e, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ)
  rw [e] at this
  exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.mp this)

/-- The automorphisms that fix `[0]` are the multiplications by the numbers `a` with `a Λ = Λ`. -/
def autoEquiv [IsZLattice ℝ Λ] : mults Λ ≃* Aut₀ Λ :=
  MulEquiv.ofBijective (M := mults Λ) (N := Aut₀ Λ) (F := mults Λ →* Aut₀ Λ)
    { toFun := fun a => (auto_exists a).choose
      map_one' := by
        refine Subtype.ext (Equiv.ext fun x => ?_)
        obtain ⟨z, rfl⟩ := proj_surj x
        rw [(auto_exists 1).choose_spec]; simp
      map_mul' := fun a b => by
        refine Subtype.ext (Equiv.ext fun x => ?_)
        obtain ⟨z, rfl⟩ := proj_surj x
        rw [(auto_exists (a * b)).choose_spec]
        refine Eq.trans ?_ (congrArg (auto_exists a).choose.1
          ((auto_exists b).choose_spec z)).symm
        rw [(auto_exists a).choose_spec]
        congr 1; push_cast; ring } (by
    constructor
    · intro a b e
      refine Subtype.ext (Units.ext (mult_unique (Λ := Λ) fun z => ?_))
      rw [← (auto_exists a).choose_spec, ← (auto_exists b).choose_spec]
      exact congrArg (fun σ : Aut₀ Λ => σ.1 (proj Λ z)) e
    · intro σ
      obtain ⟨a, ha⟩ := exists_auto σ
      refine ⟨a, Subtype.ext (Equiv.ext fun x => ?_)⟩
      obtain ⟨z, rfl⟩ := proj_surj x
      rw [ha]; exact (auto_exists a).choose_spec z)

/-- A shortest element of the lattice different from `0`. -/
lemma shortest (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ s ∈ Λ, s ≠ 0 ∧ ∀ l ∈ Λ, ‖l‖ < ‖s‖ → l = 0 := by
  obtain ⟨a, b, hl, hs⟩ := generators Λ
  have a0 : a ≠ 0 := hl.ne_zero 0
  have am : a ∈ Λ := hs ▸ Submodule.subset_span (by simp)
  have fin : (closedBall (0 : ℂ) ‖a‖ ∩ (Λ : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed ⟨‹DiscreteTopology Λ›⟩ isBounded_closedBall
      (inferInstanceAs (IsClosed (Λ.toAddSubgroup : Set ℂ)))
  obtain ⟨s, ⟨⟨sb, sm⟩, s0⟩, mn⟩ := Set.exists_min_image
    ((closedBall (0 : ℂ) ‖a‖ ∩ (Λ : Set ℂ)) \ {0}) (fun z => ‖z‖) (fin.subset sdiff_subset)
    ⟨a, ⟨mem_closedBall_zero_iff.mpr le_rfl, am⟩, a0⟩
  refine ⟨s, sm, s0, fun l hl hlt => ?_⟩
  by_contra l0
  exact absurd hlt (not_lt.mpr (mn l ⟨⟨mem_closedBall_zero_iff.mpr
    (hlt.le.trans (mem_closedBall_zero_iff.mp sb)), hl⟩, l0⟩))

section count
variable [IsZLattice ℝ Λ]

lemma norm_one (a : mults Λ) : ‖((a : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨s, sm, s0, mn⟩ := shortest Λ
  have ns : 0 < ‖s‖ := norm_pos_iff.mpr s0
  have key (a : mults Λ) : 1 ≤ ‖((a : ℂˣ) : ℂ)‖ := by
    by_contra h
    have := mn _ ((a.2 s).mp sm) (by rw [norm_mul]; nlinarith)
    exact mul_ne_zero (a : ℂˣ).ne_zero s0 this
  have h1 := key a
  have h2 := key a⁻¹
  rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  exact le_antisymm ((one_le_inv₀ (by linarith)).mp h2) h1

instance : Finite (mults Λ) := by
  obtain ⟨s, sm, s0, mn⟩ := shortest Λ
  have fin : (closedBall (0 : ℂ) ‖s‖ ∩ (Λ : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed ⟨‹DiscreteTopology Λ›⟩ isBounded_closedBall
      (inferInstanceAs (IsClosed (Λ.toAddSubgroup : Set ℂ)))
  have := fin.to_subtype
  refine Finite.of_injective (β := ↥(closedBall (0 : ℂ) ‖s‖ ∩ (Λ : Set ℂ)))
    (fun a => ⟨(a : ℂˣ) * s, ?_, (a.2 s).mp sm⟩) fun a b e => ?_
  · rw [mem_closedBall_zero_iff, norm_mul, norm_one, one_mul]
  · exact Subtype.ext (Units.ext (mul_right_cancel₀ s0 (congrArg Subtype.val e)))

lemma neg_mem_mults : (-1 : ℂˣ) ∈ mults Λ := fun z => by simp

/-- The group consists of all roots of unity of its order. -/
lemma all_roots {ζ : ℂˣ} (h : ζ ^ Nat.card (mults Λ) = 1) : ζ ∈ mults Λ := by
  have : NeZero (Nat.card (mults Λ)) := ⟨Nat.card_pos.ne'⟩
  have le : mults Λ ≤ rootsOfUnity (Nat.card (mults Λ)) ℂ := fun a ha => by
    rw [mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨a, ha⟩ : mults Λ)))
  have eq := Subgroup.eq_of_le_of_card_ge le (by
    exact card_rootsOfUnity ℂ _)
  rw [eq, mem_rootsOfUnity]; exact h

lemma expo {m : ℕ} (hm : m ≠ 0) :
    (Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / m))) ^ m = 1 := by
  refine Units.ext ?_
  exact (Complex.isPrimitiveRoot_exp m hm).pow_eq_one

/-- The group has `2`, `4` or `6` elements. -/
lemma order : Nat.card (mults Λ) = 2 ∨ Nat.card (mults Λ) = 4 ∨ Nat.card (mults Λ) = 6 := by
  set m := Nat.card (mults Λ) with hm
  have m0 : m ≠ 0 := Nat.card_pos.ne'
  have even : 2 ∣ m := by
    have o : orderOf (⟨-1, neg_mem_mults⟩ : mults Λ) = 2 := by
      refine orderOf_eq_prime (by ext; simp) fun e => ?_
      have := congrArg (fun a : mults Λ => ((a : ℂˣ) : ℂ)) e
      norm_num at this
    exact o ▸ orderOf_dvd_natCard _
  have lt : m < 7 := by
    by_contra h
    have h7 : (7 : ℝ) ≤ m := by exact_mod_cast not_lt.mp h
    obtain ⟨s, sm, s0, mn⟩ := shortest Λ
    have z := all_roots (expo m0)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have zs : (ζ - 1) * s ∈ Λ := by
      rw [sub_mul, one_mul]; exact Λ.sub_mem ((z s).mp sm) sm
    have small : ‖ζ - 1‖ < 1 := by
      have e : ζ = Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ)) := by
        simp only [ζ]; congr 1; push_cast; ring
      rw [e]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_lt ?_
      rw [Real.norm_of_nonneg (by positivity), div_lt_one (by linarith)]
      linarith [Real.pi_lt_d2]
    have := mn _ zs (by rw [norm_mul]; nlinarith [norm_pos_iff.mpr s0])
    have z1 : ζ = 1 := by
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h s0
    exact (Complex.isPrimitiveRoot_exp m m0).ne_one (by omega) z1
  omega

/-- If every number is closer than `1` to `ℤ[a]`, the lattice is `s ℤ[a]` for a shortest `s`. -/
lemma dense {a : ℂˣ} (ha : a ∈ mults Λ)
    (h : ∀ w : ℂ, ∃ m n : ℤ, ‖w - (m + n * (a : ℂ))‖ < 1) :
    ∃ c : ℂ, ∀ z, z ∈ Λ ↔ ∃ m n : ℤ, z = c * (m + n * (a : ℂ)) := by
  obtain ⟨s, sm, s0, mn⟩ := shortest Λ
  have inn (m n : ℤ) : s * (m + n * (a : ℂ)) ∈ Λ := by
    have h1 := Λ.add_mem (Λ.smul_mem m sm) (Λ.smul_mem n ((ha s).mp sm))
    convert h1 using 1
    simp only [zsmul_eq_mul]; ring
  refine ⟨s, fun z => ⟨fun hz => ?_, by rintro ⟨m, n, rfl⟩; exact inn m n⟩⟩
  obtain ⟨m, n, hmn⟩ := h (z / s)
  refine ⟨m, n, ?_⟩
  have e : z - s * (m + n * (a : ℂ)) = (z / s - (m + n * (a : ℂ))) * s := by field_simp
  have := mn _ (Λ.sub_mem hz (inn m n)) (by
    rw [e, norm_mul]; nlinarith [norm_pos_iff.mpr s0])
  exact sub_eq_zero.mp this

/-- Conversely `c ℤ[a]` has the symmetry `a`, if `a` is a root of unity and `a² ∈ ℤ + ℤ a`. -/
lemma symmetric {a : ℂˣ} {c : ℂ} {p q : ℤ} (h2 : (a : ℂ) ^ 2 = p + q * (a : ℂ)) {k : ℕ}
    (hk : a ^ (k + 1) = 1) (h : ∀ z, z ∈ Λ ↔ ∃ m n : ℤ, z = c * (m + n * (a : ℂ))) :
    a ∈ mults Λ := by
  have fwd (z) (hz : z ∈ Λ) : (a : ℂ) * z ∈ Λ := by
    obtain ⟨m, n, rfl⟩ := (h z).mp hz
    exact (h _).mpr ⟨n * p, m + n * q, by push_cast; linear_combination c * n * h2⟩
  have pow (j : ℕ) (z) (hz : z ∈ Λ) : (a : ℂ) ^ j * z ∈ Λ := by
    induction j with
    | zero => simpa using hz
    | succ j ih => rw [pow_succ', mul_assoc]; exact fwd _ ih
  refine fun z => ⟨fwd z, fun hz => ?_⟩
  have := pow k _ hz
  rwa [← mul_assoc, ← pow_succ, ← Units.val_pow_eq_pow_val, hk, Units.val_one, one_mul] at this

lemma order_dvd {a : ℂˣ} (ha : a ∈ mults Λ) {k : ℕ} (hk : IsPrimitiveRoot (a : ℂ) k) :
    k ∣ Nat.card (mults Λ) := by
  have h1 : (⟨a, ha⟩ : mults Λ) ^ Nat.card (mults Λ) = 1 := pow_card_eq_one'
  have h2 : (((⟨a, ha⟩ : mults Λ) ^ Nat.card (mults Λ) : mults Λ) : ℂˣ) = 1 := by rw [h1]; rfl
  refine hk.dvd_of_pow_eq_one _ ?_
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg Units.val h2

/-- The unit `i`. -/
def i₄ : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

lemma order_four : Nat.card (mults Λ) = 4 ↔
    ∃ c : ℂ, ∀ z, z ∈ Λ ↔ ∃ m n : ℤ, z = c * (m + n * Complex.I) := by
  have i4 : i₄ ^ 4 = 1 := Units.ext (by simp [i₄, Complex.I_pow_four])
  constructor
  · intro h
    refine dense (a := i₄) (all_roots (by rw [h, i4])) fun w => ⟨round w.re, round w.im, ?_⟩
    have h1 := abs_le.mp (abs_sub_round w.re)
    have h2 := abs_le.mp (abs_sub_round w.im)
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [i₄, Units.val_mk0, Complex.sub_re, Complex.add_re, Complex.intCast_re,
      Complex.mul_re, Complex.I_re, Complex.intCast_im, Complex.I_im, Complex.sub_im,
      Complex.add_im, Complex.mul_im]
    nlinarith
  · rintro ⟨c, h⟩
    have m := symmetric (Λ := Λ) (a := i₄) (c := c) (p := -1) (q := 0) (k := 3)
      (by simp [i₄]) i4 h
    have pr : IsPrimitiveRoot (i₄ : ℂ) 4 := Complex.isPrimitiveRoot_I
    have := order_dvd m pr
    rcases order (Λ := Λ) with h | h | h <;> rw [h] at this ⊢ <;> revert this <;> decide

/-- The unit `e^{2πi/3}`. -/
def i₃ : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / 3))

lemma order_six : Nat.card (mults Λ) = 6 ↔
    ∃ c : ℂ, ∀ z, z ∈ Λ ↔ ∃ m n : ℤ, z = c * (m + n * Complex.exp (2 * Real.pi * Complex.I / 3)) := by
  have pr : IsPrimitiveRoot (i₃ : ℂ) 3 := by
    have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    rw [Nat.cast_ofNat] at this
    exact this
  have i3 : i₃ ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, pr.pow_eq_one]; rfl)
  have quad : (i₃ : ℂ) ^ 2 = -1 - (i₃ : ℂ) := by
    have h1 : ((i₃ : ℂ) - 1) * ((i₃ : ℂ) ^ 2 + i₃ + 1) = 0 := by
      linear_combination pr.pow_eq_one
    have h2 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (pr.ne_one (by norm_num)))
    linear_combination h2
  constructor
  · intro h
    refine dense (a := i₃) (all_roots (by rw [h, show 6 = 3 * 2 from rfl, pow_mul, i3, one_pow]))
      fun w => ?_
    set r := (i₃ : ℂ).re with hr
    set t := (i₃ : ℂ).im with ht
    have q1 := congrArg Complex.re quad
    have q2 := congrArg Complex.im quad
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, ← hr, ← ht] at q1 q2
    have t0 : t ≠ 0 := by
      intro h0
      rw [h0] at q1; nlinarith [sq_nonneg (r + 1 / 2)]
    have r2 : r = -1 / 2 := by
      have : t * (2 * r + 1) = 0 := by linear_combination q2
      have := (mul_eq_zero.mp this).resolve_left t0
      linarith
    have tt : t * t = 3 / 4 := by rw [r2] at q1; linarith
    let y := w.im / t
    let x := w.re + y / 2
    have hy : w.im = y * t := by simp only [y]; field_simp
    have h1 := abs_le.mp (abs_sub_round x)
    have h2 := abs_le.mp (abs_sub_round y)
    refine ⟨round x, round y, ?_⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_im, Complex.sub_im, Complex.add_im, Complex.mul_im, ← hr, ← ht]
    have hx : w.re = x - y / 2 := by simp only [x]; ring
    rw [hx, hy, r2]
    set u := x - round x
    set v := y - round y
    have e : (x - y / 2 - (round x + (round y * (-1 / 2) - 0 * t))) *
        (x - y / 2 - (round x + (round y * (-1 / 2) - 0 * t))) +
        (y * t - (0 + (round y * t + 0 * (-1 / 2)))) *
        (y * t - (0 + (round y * t + 0 * (-1 / 2)))) = u ^ 2 - u * v + v ^ 2 := by
      simp only [u, v]; linear_combination (y - round y) ^ 2 * tt
    rw [e]
    have a1 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have a2 : v ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg (u + v)]
  · rintro ⟨c, h⟩
    have m := symmetric (Λ := Λ) (a := i₃) (c := c) (p := -1) (q := -1) (k := 2)
      (by rw [quad]; push_cast; ring) i3 h
    have := order_dvd m pr
    rcases order (Λ := Λ) with h | h | h <;> rw [h] at this ⊢ <;> revert this <;> decide

end count

/-- geo.riemann-surfaces.torus.proof. Part (a): the holomorphic maps, their degree and ramification;
part (b): isomorphic tori; part (c): the group of the automorphisms that fix `[0]`. -/
theorem torus :
    (∀ (Λ Λ' : Submodule ℤ ℂ) [DiscreteTopology Λ] [DiscreteTopology Λ'] [IsZLattice ℝ Λ]
        [IsZLattice ℝ Λ'],
      (∀ f : Tor Λ → Tor Λ', Holo f ↔
        ∃ a b : ℂ, (∀ l ∈ Λ, a * l ∈ Λ') ∧ ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) ∧
      (∀ a b : ℂ, (∀ l ∈ Λ, a * l ∈ Λ') →
        ∃! f : Tor Λ → Tor Λ', ∀ z, f (proj Λ z) = proj Λ' (a * z + b)) ∧
      (∀ (f : Tor Λ → Tor Λ') (a b : ℂ), a ≠ 0 → (∀ l ∈ Λ, a * l ∈ Λ') →
        (∀ z, f (proj Λ z) = proj Λ' (a * z + b)) →
          IsDegree f ((scaled a Λ).relIndex Λ'.toAddSubgroup) ∧ ∀ p, ram f p = 1) ∧
      ((∃ f : Tor Λ → Tor Λ', IsIso f) ↔
        ∃ a : ℂ, a ≠ 0 ∧ ∀ z, z ∈ Λ' ↔ ∃ l ∈ Λ, a * l = z)) ∧
    ∀ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      IsCyclic (Aut₀ Λ) ∧
      (Nat.card (Aut₀ Λ) = 2 ∨ Nat.card (Aut₀ Λ) = 4 ∨ Nat.card (Aut₀ Λ) = 6) ∧
      (Nat.card (Aut₀ Λ) = 4 ↔
        ∃ c : ℂ, ∀ z, z ∈ Λ ↔ ∃ m n : ℤ, z = c * (m + n * Complex.I)) ∧
      (Nat.card (Aut₀ Λ) = 6 ↔
        ∃ c : ℂ, ∀ z, z ∈ Λ ↔
          ∃ m n : ℤ, z = c * (m + n * Complex.exp (2 * Real.pi * Complex.I / 3))) := by
  refine ⟨fun Λ Λ' _ _ _ _ => ⟨fun f => ⟨linear, ?_⟩, fun a b hl => ?_, fun f a b ha hl h => ?_,
    isomorphic⟩, fun Λ _ _ => ?_⟩
  · rintro ⟨a, b, hl, h⟩
    obtain ⟨g, hg, h'⟩ := affine a b hl
    exact eq_of_plane (fun z => (h z).trans (h' z).symm) ▸ hg
  · obtain ⟨g, -, h⟩ := affine a b hl
    exact ⟨g, h, fun f hf => eq_of_plane fun z => (hf z).trans (h z).symm⟩
  · obtain ⟨g, hg, h'⟩ := affine a b hl
    have hf : Holo f := eq_of_plane (fun z => (h z).trans (h' z).symm) ▸ hg
    exact ⟨degree_index hf ha hl h, unramified hf ha h⟩
  · rw [← Nat.card_congr (autoEquiv (Λ := Λ)).toEquiv]
    have cyc : IsCyclic (mults Λ) := inferInstance
    exact ⟨isCyclic_of_surjective (autoEquiv (Λ := Λ)) (autoEquiv (Λ := Λ)).surjective,
      order, order_four, order_six⟩

end Arche.Lessons.RiemannSurfaces.Torus
