import Arche.Lessons.GeoRiemannRoch.Mero

/-! The spaces `L(D)` and `I(D)` of `geo.riemann-roch.divisor`, multiplication by a function or a
form, and the conditions on finitely many coefficients. -/

open Set Topology Filter Complex Metric Module Laplacian
open scoped ContDiff Manifold Real
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Spaces
open Shared Lift Laurent PrincipalParts Residues Mero Arche.Lessons.GeoRiemannRoch.Finite Poles

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The functions (`k = 0`) or forms (`k = 1`) with `(s) ≥ -D`, and `0`. -/
def B (k : ℤ) (D : X →₀ ℤ) : Submodule ℂ (Chart X → ℂ → ℂ) where
  carrier := {s | s ∈ Mer X k ∧ ∀ x, ((-D x : ℤ) : WithTop ℤ) ≤ ord s x}
  zero_mem' := ⟨zero_mem _, fun x => by
    have : ord (0 : Chart X → ℂ → ℂ) x = ⊤ := meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)
    rw [this]; exact le_top⟩
  add_mem' := fun {s t} ⟨hs, s1⟩ ⟨ht, t1⟩ => ⟨add_mem hs ht, fun x => (le_min (s1 x) (t1 x)).trans
    (meromorphicOrderAt_add (hs.1.1 _ _ (pt_mem x)) (ht.1.1 _ _ (pt_mem x)))⟩
  smul_mem' := fun c s ⟨hs, s1⟩ => ⟨Submodule.smul_mem _ c hs, fun x => by
    have c0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ => c) (pt x) :=
      analyticAt_const.meromorphicOrderAt_nonneg
    have : ord (c • s) x = _ :=
      meromorphicOrderAt_mul (MeromorphicAt.const c (pt x)) (hs.1.1 _ _ (pt_mem x))
    rw [this]; exact (s1 x).trans (le_add_of_nonneg_left c0)⟩

/-- `L(D)` -/
abbrev L (D : X →₀ ℤ) := B 0 D
/-- `I(D)` -/
abbrev I' (D : X →₀ ℤ) := B 1 (-D)

variable [IsManifold 𝓘(ℂ) 1 X] {k j : ℤ} {s t : Chart X → ℂ → ℂ}

/-- `I(0) = Ω(X)`. -/
lemma omega_eq : B 1 (0 : X →₀ ℤ) = Ω X := by
  ext s
  constructor
  · rintro ⟨hs, o⟩
    have o' : ∀ x, 0 ≤ ord s x := fun x => by simpa using o x
    refine ⟨fun e z hz => (mer_an hs hz (o' _)).differentiableAt.differentiableWithinAt,
      fun e e' z hz => ?_, hs.2.2⟩
    have a1 := (mer_an hs (mem_ov.1 hz).1 (o' _)).continuousAt
    have a2 := mer_an hs (mem_ov.1 (tr_maps hz)).1 (o' _)
    have a3 : ContinuousAt (fun w => deriv (tr e e') w * s e' (tr e e' w)) z :=
      (tr_analytic e e' z hz).deriv.continuousAt.mul
        (a2.continuousAt.comp (f := tr e e') (tr_deriv hz).continuousAt)
    exact ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE a1 a3).1
      (by simpa using hs.1.2 e e' z hz)).eq_of_nhds
  · rintro ⟨h1, h2, h3⟩
    have a : ∀ e : Chart X, ∀ z ∈ e.1.target, AnalyticAt ℂ (s e) z := fun e z hz =>
      ((h1 e).analyticOnNhd e.1.open_target) z hz
    refine ⟨⟨⟨fun e z hz => (a e z hz).meromorphicAt, fun e e' z hz => ?_⟩, fun e z hz =>
      (cf_an (a e z hz) (by rfl)).symm, h3⟩, fun x => ?_⟩
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [(ov_open e e').mem_nhds hz] with w hw
      simpa using h2 e e' w hw
    · have : 0 ≤ ord s x := (a _ _ (pt_mem x)).meromorphicOrderAt_nonneg
      simpa using this

/-- A function on the surface that is meromorphic at each point. -/
lemma raw_fun {f : X → ℂ} (h : ∀ x : X, MeromorphicAt (f ∘ (ph x).1.symm) (pt x)) :
    Raw 0 fun (e : Chart X) z => f (e.1.symm z) := by
  constructor
  · intro e z hz
    have hz' := ph_ov hz
    have := (h (e.1.symm z)).comp_analyticAt (g := tr e (ph (e.1.symm z))) (tr_analytic _ _ z hz')
    refine this.congr (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
    filter_upwards [(ov_open _ _).mem_nhds hz'] with w hw
    simp only [Function.comp]; rw [tr_symm hw]
  · intro e e' z hz
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(ov_open _ _).mem_nhds hz] with w hw
    rw [tr_symm hw]; simp

/-- The constant function `1`. -/
def one : Chart X → ℂ → ℂ := nf fun _ _ => 1

lemma one_raw : Raw 0 fun (_ : Chart X) (_ : ℂ) => (1:ℂ) :=
  raw_fun (f := fun _ => 1) fun _ => MeromorphicAt.const _ _

lemma one_near {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) : one e =ᶠ[𝓝[≠] z] fun _ => 1 :=
  nf_near one_raw hz

lemma one_mem : (one : Chart X → ℂ → ℂ) ∈ Mer X 0 := nf_mem one_raw

lemma one_ord (x : X) : ord one x = 0 := by
  rw [ord, meromorphicOrderAt_congr (one_near (pt_mem x)), (analyticAt_const).meromorphicOrderAt_eq,
    analyticAt_const.analyticOrderAt_eq_zero.2 one_ne_zero]; rfl

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

lemma one_ne : (one : Chart X → ℂ → ℂ) ≠ 0 := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h1 := one_ord x
  rw [h, show ord (0 : Chart X → ℂ → ℂ) x = ⊤ from
    meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)] at h1
  exact absurd h1 (by simp)

/-- `L(0) = ℂ`: holomorphic functions are constant. -/
lemma const_eq : B 0 (0 : X →₀ ℤ) = Submodule.span ℂ {one} := by
  refine le_antisymm ?_ ?_
  · rintro s ⟨hs, o⟩
    have a : ∀ e : Chart X, ∀ z ∈ e.1.target, AnalyticAt ℂ (s e) z := fun e z hz =>
      mer_an hs hz (by simpa using o (e.1.symm z))
    let f : X → ℂ := fun x => s (ph x) (pt x)
    have ef : ∀ e : Chart X, ∀ z ∈ e.1.target, f (e.1.symm z) = s e z := fun e z hz => by
      have h := ph_ov hz
      have a1 := (a e z hz).continuousAt
      have a2 := (a _ _ (pt_mem (e.1.symm z))).continuousAt
      have a3 : ContinuousAt (fun w => s (ph (e.1.symm z)) (tr e (ph (e.1.symm z)) w)) z :=
        ContinuousAt.comp (f := tr e (ph (e.1.symm z))) a2 (tr_deriv h).continuousAt
      exact ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE a1 a3).1
        (by simpa using hs.1.2 e _ z h)).eq_of_nhds.symm
    have near : ∀ e : Chart X, ∀ z ∈ e.1.target, f ∘ e.1.symm =ᶠ[𝓝 z] s e := fun e z hz => by
      filter_upwards [e.1.open_target.mem_nhds hz] with w hw using ef e w hw
    have sf : Smooth f := fun e z hz => (((a e z hz).contDiffAt (n := ∞)).restrict_scalars ℝ
      |>.congr_of_eventuallyEq (near e z hz)).contDiffWithinAt
    obtain ⟨c⟩ := exists_cutoff X
    let ρ : Form2 X ℂ := ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ _ _ => by simp⟩
    obtain ⟨b, hb⟩ := (Poisson.poisson c ρ).2 f (fun _ => 0) sf (fun _ => contDiffOn_const)
      (fun e z hz => by
        rw [(Dbar.laplace_at (sf.at e hz)).1]
        have : Potential.dbar (f ∘ e.1.symm) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [e.1.open_target.mem_nhds hz] with w hw
          rw [Forms.dbar_eq (near e w hw)]
          have := (a e w hw).differentiableAt
          exact (Forms.holo_iff (this.restrictScalars ℝ)).1 this
        rw [Forms.dz_eq this]; simp [Potential.dz, ρ])
      fun e z hz => by
        have : (fun _ : X => (0:ℂ)) ∘ e.1.symm = fun _ => 0 := rfl
        rw [this]; simp [ρ]
    refine Submodule.mem_span_singleton.2 ⟨b, ext_near (Submodule.smul_mem _ b one_mem) hs fun x => ?_⟩
    filter_upwards [one_near (pt_mem x), target_near (pt_mem x)] with z h1 h2
    rw [← ef (ph x) z h2, hb]; simp [h1]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨one_mem, fun x => by rw [one_ord]; simp⟩

lemma const_rank : finrank ℂ (B 0 (0 : X →₀ ℤ)) = 1 := by
  rw [const_eq]; exact finrank_span_singleton one_ne

/-! ### Multiplication -/

lemma dv_prod (hs : s ∈ Mer X j) (ht : t ∈ Mer X k) (h : s ≠ 0) (h' : t ≠ 0) :
    prod s t ≠ 0 ∧ dv (prod s t) = dv s + dv t := by
  have o := ord_prod hs ht
  have ne : prod s t ≠ 0 := by
    intro h0
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have h1 := o x
    rw [h0, show ord (0 : Chart X → ℂ → ℂ) x = ⊤ from
      meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl), dv_spec hs h, dv_spec ht h'] at h1
    norm_cast at h1
  refine ⟨ne, Finsupp.ext fun x => ?_⟩
  have h1 := o x
  rw [dv_spec (prod_mem hs ht) ne, dv_spec hs h, dv_spec ht h'] at h1
  rw [_root_.add_apply]; exact_mod_cast h1

lemma dv_inv (hs : s ∈ Mer X k) (h : s ≠ 0) : inv s ≠ 0 ∧ dv (inv s) = -dv s := by
  have o := ord_inv hs
  have ne : inv s ≠ 0 := by
    intro h0
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have h1 := o x
    rw [h0, show ord (0 : Chart X → ℂ → ℂ) x = ⊤ from
      meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl), dv_spec hs h] at h1
    exact absurd h1.symm (WithTop.coe_ne_top)
  refine ⟨ne, Finsupp.ext fun x => ?_⟩
  have h1 := o x
  rw [dv_spec (inv_mem hs) ne, dv_spec hs h] at h1
  rw [_root_.neg_apply]; exact_mod_cast h1

lemma nonzero (hs : s ∈ Mer X k) (h : s ≠ 0) (x : X) : ∀ᶠ z in 𝓝[≠] (pt x), s (ph x) z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hs.1.1 _ _ (pt_mem x))).1 (ne_top hs h x)

lemma prod_add {h : Chart X → ℂ → ℂ} (hh : h ∈ Mer X j) (hs : s ∈ Mer X k) (ht : t ∈ Mer X k) :
    prod h (s + t) = prod h s + prod h t := by
  refine ext_near (Mero.prod_mem hh (add_mem hs ht))
    (add_mem (Mero.prod_mem hh hs) (Mero.prod_mem hh ht)) fun x => ?_
  filter_upwards [prod_near hh (add_mem hs ht) (pt_mem x), prod_near hh hs (pt_mem x),
    prod_near hh ht (pt_mem x)] with z h1 h2 h3
  rw [h1, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]

lemma prod_smul {h : Chart X → ℂ → ℂ} (hh : h ∈ Mer X j) (hs : s ∈ Mer X k) (c : ℂ) :
    prod h (c • s) = c • prod h s := by
  refine ext_near (Mero.prod_mem hh (Submodule.smul_mem _ c hs))
    (Submodule.smul_mem _ c (Mero.prod_mem hh hs)) fun x => ?_
  filter_upwards [prod_near hh (Submodule.smul_mem _ c hs) (pt_mem x), prod_near hh hs (pt_mem x)]
    with z h1 h2
  rw [h1, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]
  ring

lemma prod_inv {h : Chart X → ℂ → ℂ} (hh : h ∈ Mer X j) (h0 : h ≠ 0) (hs : s ∈ Mer X (j + k)) :
    prod (inv h) s ∈ Mer X k ∧ prod h (prod (inv h) s) = s := by
  have m : prod (inv h) s ∈ Mer X k := by
    have := Mero.prod_mem (inv_mem hh) hs
    rwa [neg_add_cancel_left] at this
  refine ⟨m, ext_near (Mero.prod_mem hh m) hs fun x => ?_⟩
  filter_upwards [prod_near hh m (pt_mem x), prod_near (inv_mem hh) hs (pt_mem x),
    inv_near hh (pt_mem x), nonzero hh h0 x] with z h1 h2 h3 h4
  rw [h1, h2, h3, mul_inv_cancel_left₀ h4]

lemma prod_inj {h : Chart X → ℂ → ℂ} (hh : h ∈ Mer X j) (h0 : h ≠ 0) (hs : s ∈ Mer X k)
    (ht : t ∈ Mer X k) (e : prod h s = prod h t) : s = t := by
  refine ext_near hs ht fun x => ?_
  filter_upwards [prod_near hh hs (pt_mem x), prod_near hh ht (pt_mem x), nonzero hh h0 x]
    with z h1 h2 h3
  rw [e, h2] at h1
  exact (mul_left_cancel₀ h3 h1).symm

/-- Multiplication by `h ≠ 0`, from the space of `D` to that of `D - (h)`. -/
def mulMap {h : Chart X → ℂ → ℂ} (hh : h ∈ Mer X j) (h0 : h ≠ 0) (k : ℤ) (D : X →₀ ℤ) :
    B k D →ₗ[ℂ] B (j + k) (D - dv h) where
  toFun s := ⟨prod h s.1, Mero.prod_mem hh s.2.1, fun x => by
    rw [ord_prod hh s.2.1, dv_spec hh h0]
    have := s.2.2 x
    cases o : ord s.1 x with
    | top => simp
    | coe m => rw [o] at this; norm_cast at this ⊢; simp; omega⟩
  map_add' s t := Subtype.ext (prod_add hh s.2.1 t.2.1)
  map_smul' c s := Subtype.ext (prod_smul hh s.2.1 c)

/-- It is one to one and onto. -/
def shift {h : Chart X → ℂ → ℂ} (hh : h ∈ Mer X j) (h0 : h ≠ 0) (k : ℤ) (D : X →₀ ℤ) :
    B k D ≃ₗ[ℂ] B (j + k) (D - dv h) :=
  LinearEquiv.ofBijective (mulMap hh h0 k D) ⟨fun s t e =>
    Subtype.ext (prod_inj hh h0 s.2.1 t.2.1 (congrArg Subtype.val e)), fun u => by
    obtain ⟨m, e⟩ := prod_inv hh h0 u.2.1
    refine ⟨⟨prod (inv h) u.1, m, fun x => ?_⟩, Subtype.ext e⟩
    rw [ord_prod (inv_mem hh) u.2.1, ord_inv hh, dv_spec hh h0]
    have := u.2.2 x
    cases o : ord u.1 x with
    | top => simp
    | coe m => rw [o] at this; norm_cast at this ⊢; simp at this; omega⟩

/-! ### Conditions on coefficients -/

/-- Coefficients with the exponents `ex x i` at finitely many points. -/
def coef (k : ℤ) (D : X →₀ ℤ) {T : Finset X} {n : T → ℕ} (ex : ∀ x : T, Fin (n x) → ℤ) :
    B k D →ₗ[ℂ] ((Σ x : T, Fin (n x)) → ℂ) where
  toFun s i := cf (s.1 (ph i.1.1)) (pt i.1.1) (ex i.1 i.2)
  map_add' s t := by
    ext i
    have := cf_lin (s.2.1.1.1 _ _ (pt_mem i.1.1)) (t.2.1.1.1 _ _ (pt_mem i.1.1)) 1 1 (ex i.1 i.2)
    simp only [one_mul] at this; exact this
  map_smul' c s := by
    ext i
    have := cf_lin (s.2.1.1.1 _ _ (pt_mem i.1.1)) (s.2.1.1.1 _ _ (pt_mem i.1.1)) c 0 (ex i.1 i.2)
    simp only [zero_mul, add_zero] at this; exact this

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
lemma deg_card {D : X →₀ ℤ} (h : 0 ≤ D) :
    (Fintype.card (Σ x : D.support, Fin (D x).toNat) : ℤ) = deg D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort D.support fun x => (D x).toNat, deg, Finsupp.sum]
  push_cast
  exact Finset.sum_congr rfl fun x _ => Int.toNat_of_nonneg (h x)

lemma fin_ker {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (f : V →ₗ[ℂ] W) (h : FiniteDimensional ℂ (LinearMap.ker f)) :
    FiniteDimensional ℂ V := by
  have : FiniteDimensional ℂ (V ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

/-- The space of `A - C` consists of the elements of the space of `A` that satisfy `deg C` linear
conditions. -/
lemma conditions (k : ℤ) (A : X →₀ ℤ) {C : X →₀ ℤ} (hC : 0 ≤ C) (fin : FiniteDimensional ℂ (B k A)) :
    FiniteDimensional ℂ (B k (A - C)) ∧
      (finrank ℂ (B k A) : ℤ) ≤ finrank ℂ (B k (A - C)) + deg C := by
  let f := coef k A (T := C.support) (n := fun x => (C x).toNat) fun x i => -A x + (i.1 : ℤ)
  have K : (LinearMap.ker f).map (B k A).subtype = B k (A - C) := by
    ext s
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.2.1, fun x => ?_⟩
      by_cases hx : x ∈ C.support
      · have := climb (s.2.1.1.1 _ _ (pt_mem x)) (s.2.2 x) (C x).toNat fun i hi =>
          congrFun hs ⟨⟨x, hx⟩, ⟨i, hi⟩⟩
        rw [Int.toNat_of_nonneg (hC x)] at this
        rw [_root_.sub_apply, neg_sub, sub_eq_neg_add]; exact this
      · rw [_root_.sub_apply, Finsupp.notMem_support_iff.1 hx, sub_zero]; exact s.2.2 x
    · rintro ⟨hs, o⟩
      have o' : ∀ x, ((-A x : ℤ) : WithTop ℤ) ≤ ord s x := fun x =>
        le_trans (WithTop.coe_le_coe.2 (by have := hC x; simp at this ⊢; omega)) (o x)
      refine ⟨⟨s, hs, o'⟩, ?_, rfl⟩
      ext ⟨x, i⟩
      have h1 : ((i.1 : ℕ) : ℤ) < C x := by
        have := i.2; have := Int.toNat_of_nonneg (hC x); omega
      exact cf_lt (hs.1.1 _ _ (pt_mem _)) (by simp; omega) (o x)
  have e := Submodule.finrank_map_subtype_eq (B k A) (LinearMap.ker f)
  rw [K] at e
  have r := LinearMap.finrank_range_add_finrank_ker f
  have r' := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_fintype_fun_eq_card] at r'
  have := deg_card hC
  refine ⟨?_, by omega⟩
  rw [← K]; infer_instance

end Arche.Lessons.GeoRiemannRoch.Spaces
