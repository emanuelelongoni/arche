import Arche.Lessons.GeoRiemannRoch.Effective

/-! Step 2 of `geo.riemann-roch.theorem.proof`: the divisor of a function has the degree `0`, and
the divisor of a form has the degree `2g - 2`. -/

open Set Topology Filter Complex Metric Module
open scoped Manifold Real
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Canonical
open Shared Lift Laurent PrincipalParts Residues Mero Arche.Lessons.GeoRiemannRoch.Finite Poles Spaces
  Effective

/-- The residue of `h'/h` is the order of `h`. -/
lemma res_log {h : ℂ → ℂ} {p : ℂ} {n : ℤ} (m : MeromorphicAt h p) (o : meromorphicOrderAt h p = n) :
    res (fun z => deriv h z * (h z)⁻¹) p = n := by
  obtain ⟨g, hg, e, -, g0⟩ := factor m o.ge
  have g1 : g p ≠ 0 := fun k => by
    have := g0.1 k; rw [o] at this; norm_cast at this; omega
  have q : AnalyticAt ℂ (fun z => deriv g z * (g z)⁻¹) p := hg.deriv.mul (hg.inv g1)
  have E : (fun z => deriv h z * (h z)⁻¹) =ᶠ[𝓝[≠] p]
      fun z => (n:ℂ) * (1 * (z - p)⁻¹) + 1 * (deriv g z * (g z)⁻¹) := by
    filter_upwards [eventually_eventually_nhdsWithin.2 e, self_mem_nhdsWithin,
      (hg.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne g1).filter_mono nhdsWithin_le_nhds] with z h1 h2 h3 h4
    rw [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
    have ne : z - p ≠ 0 := sub_ne_zero.2 h2
    have h1 : h =ᶠ[𝓝 z] fun z => (z - p)^n * g z := h1
    have d1 : HasDerivAt (fun z => (z - p)^n) (n * (z - p)^(n-1) * 1) z :=
      HasDerivAt.comp (h₂ := fun w => w^n) (h := fun z => z - p) z (hasDerivAt_zpow n (z - p) (.inl ne))
        ((hasDerivAt_id z).sub_const p)
    have d := (d1.mul h3.differentiableAt.hasDerivAt).congr_of_eventuallyEq h1
    rw [d.deriv, h1.eq_of_nhds, mul_inv, zpow_sub₀ ne]
    have := zpow_ne_zero n ne
    field_simp
  rw [res_congr E, res_lin (punct_inv p) (punct_an q), res_inv, res_analytic q]; ring
where
  punct_inv (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (fun z => 1 * (z - p)⁻¹) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using (pole_diff hz 1).const_mul 1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {s : Chart X → ℂ → ℂ}

lemma ddx_raw (hs : s ∈ Mer X 0) : Raw 1 fun e => deriv (s e) := by
  refine ⟨fun e z hz => (hs.1.1 e z hz).deriv, fun e e' z hz => ?_⟩
  have t := (tr_punct hz).eventually (mero_diff (hs.1.1 e' _ (mem_ov.1 (tr_maps hz)).1))
  filter_upwards [eventually_eventually_nhdsWithin.2 (hs.1.2 e e' z hz), self_mem_nhdsWithin, t,
    mem_nhdsWithin_of_mem_nhds ((ov_open e e').mem_nhds hz)] with w h1 h2 h3 h4
  rw [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
  have h1 : s e =ᶠ[𝓝 w] s e' ∘ tr e e' := by
    filter_upwards [h1] with y hy; simpa using hy
  rw [h1.deriv_eq, (h3.hasDerivAt.comp w (tr_deriv h4)).deriv, zpow_one, mul_comm]

/-- The form `ds`. -/
def ddx (s : Chart X → ℂ → ℂ) := nf fun e => deriv (s e)

lemma ddx_mem (hs : s ∈ Mer X 0) : ddx s ∈ Mer X 1 := nf_mem (ddx_raw hs)
lemma ddx_near (hs : s ∈ Mer X 0) (x : X) : ddx s (ph x) =ᶠ[𝓝[≠] (pt x)] deriv (s (ph x)) :=
  nf_near (ddx_raw hs) (pt_mem x)

lemma ddx_ord (hs : s ∈ Mer X 0) {x : X} {n : ℤ} (hn : n ≠ 0) (h : ord s x = n) :
    ord (ddx s) x = (n - 1 : ℤ) := by
  rw [ord, meromorphicOrderAt_congr (ddx_near hs x)]
  exact meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn) h

lemma ddx_nonneg (hs : s ∈ Mer X 0) {x : X} (h : 0 ≤ ord s x) : 0 ≤ ord (ddx s) x := by
  have a := mer_an hs (pt_mem x) (by rwa [pt_symm])
  rw [ord, meromorphicOrderAt_congr (ddx_near hs x)]
  exact a.deriv.meromorphicOrderAt_nonneg

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The divisor of a meromorphic function has the degree `0`. -/
theorem deg_principal (hs : s ∈ Mer X 0) (h : s ≠ 0) : deg (dv s) = 0 := by
  have m := Mero.prod_mem (ddx_mem hs) (inv_mem hs)
  have z := res_zero (s := prod (ddx s) (inv s)) (by simpa using m) (S := (dv s).support) fun x hx => by
    have o : ord s x = 0 := by rw [dv_spec hs h, Finsupp.notMem_support_iff.1 hx]; rfl
    rw [ord_prod (ddx_mem hs) (inv_mem hs), ord_inv hs, o, neg_zero, add_zero]
    exact ddx_nonneg hs o.ge
  have e : ∀ x ∈ (dv s).support, res (prod (ddx s) (inv s) (ph x)) (pt x) = (dv s x : ℂ) := fun x _ => by
    rw [← res_log (hs.1.1 _ _ (pt_mem x)) (dv_spec hs h x)]
    refine res_congr ?_
    filter_upwards [prod_near (ddx_mem hs) (inv_mem hs) (pt_mem x), ddx_near hs x,
      inv_near hs (pt_mem x)] with z h1 h2 h3
    rw [h1, h2, h3]
  rw [Finset.sum_congr rfl e] at z
  rw [deg, Finsupp.sum]; exact_mod_cast z

/-- Canonical divisors are equivalent, so they have the same degree. -/
lemma deg_same {ω ω' : Chart X → ℂ → ℂ} (h : ω ∈ Mer X 1) (h' : ω' ∈ Mer X 1) (n : ω ≠ 0)
    (n' : ω' ≠ 0) : deg (dv ω) = deg (dv ω') := by
  obtain ⟨i0, id⟩ := dv_inv h' n'
  obtain ⟨p0, pd⟩ := dv_prod h (inv_mem h') n i0
  have := deg_principal (by simpa using Mero.prod_mem h (inv_mem h')) p0
  rw [pd, id, deg_add, deg_neg] at this; omega

/-- `f ↦ f ω` is an isomorphism from `L(K - D)` to `I(D)`. -/
def canon {ω : Chart X → ℂ → ℂ} (h : ω ∈ Mer X 1) (n : ω ≠ 0) (D : X →₀ ℤ) :
    L (dv ω - D) ≃ₗ[ℂ] I' D :=
  (shift h n 0 (dv ω - D)).trans (LinearEquiv.ofEq _ _ (by
    rw [show dv ω - D - dv ω = -D by abel]; rfl))

lemma ge_two {D : X →₀ ℤ} {x y : X} (ne : x ≠ y) (h : ∀ z, z ≠ x → 0 ≤ D z) : D x + D y ≤ deg D := by
  classical
  have e : deg D = ∑ z ∈ D.support ∪ {x, y}, D z := by
    rw [deg, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_left fun z _ hz => Finsupp.notMem_support_iff.1 hz
  rw [e, ← Finset.sum_pair ne]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun z _ hz => h z ?_
  rintro rfl; simp at hz

lemma ord_zero (x : X) : ord (0 : Chart X → ℂ → ℂ) x = ⊤ :=
  meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)

lemma ne_of_ord {x : X} {n : ℤ} (h : ord s x = n) : s ≠ 0 := by
  rintro rfl; rw [ord_zero] at h; exact absurd h.symm WithTop.coe_ne_top

/-- The function `s - b`. -/
def minus (s : Chart X → ℂ → ℂ) (b : ℂ) : Chart X → ℂ → ℂ := s + (-b) • one

lemma minus_mem (hs : s ∈ Mer X 0) (b : ℂ) : minus s b ∈ Mer X 0 :=
  add_mem hs (Submodule.smul_mem _ _ one_mem)

lemma minus_near (s : Chart X → ℂ → ℂ) (b : ℂ) (x : X) :
    minus s b (ph x) =ᶠ[𝓝[≠] (pt x)] fun z => s (ph x) z + -b := by
  filter_upwards [one_near (pt_mem x)] with z hz
  change s (ph x) z + -b * one (ph x) z = _; rw [hz, mul_one]

/-- The poles of `s - b` are those of `s`. -/
lemma minus_ord (hs : s ∈ Mer X 0) (b : ℂ) (x : X) : (ord s x < 0 → ord (minus s b) x = ord s x) ∧
    (0 ≤ ord s x → 0 ≤ ord (minus s b) x) := by
  have c : AnalyticAt ℂ (fun _ : ℂ => -b) (pt x) := analyticAt_const
  rw [show ord (minus s b) x = _ from meromorphicOrderAt_congr (minus_near s b x)]
  exact ⟨fun h => meromorphicOrderAt_add_eq_left_of_lt c.meromorphicAt
    (lt_of_lt_of_le h c.meromorphicOrderAt_nonneg), fun h =>
    (le_min h c.meromorphicOrderAt_nonneg).trans
      (meromorphicOrderAt_add (hs.1.1 _ _ (pt_mem x)) c.meromorphicAt)⟩

/-- `s - s(y)` has a zero at `y`. -/
lemma minus_zero (hs : s ∈ Mer X 0) {y : X} (h : 0 ≤ ord s y) :
    ((1 : ℤ) : WithTop ℤ) ≤ ord (minus s (s (ph y) (pt y))) y := by
  have ht := minus_mem hs (s (ph y) (pt y))
  have a := mer_an hs (pt_mem y) (by rwa [pt_symm])
  have c0 : cf (minus s (s (ph y) (pt y)) (ph y)) (pt y) 0 = 0 := by
    rw [cf_an (a.add analyticAt_const) (minus_near s _ y)]; simp
  exact (cf_ord (ht.1.1 _ _ (pt_mem y)) ((minus_ord hs _ y).2 h)).1 c0

/-- `d(s - b) = ds`, for the orders. -/
lemma minus_ddx (hs : s ∈ Mer X 0) (b : ℂ) (y : X) : ord (ddx (minus s b)) y = ord (ddx s) y := by
  rw [ord, ord, meromorphicOrderAt_congr (ddx_near (minus_mem hs b) y),
    meromorphicOrderAt_congr (ddx_near hs y)]
  refine meromorphicOrderAt_congr ?_
  filter_upwards [eventually_eventually_nhdsWithin.2 (minus_near s b y), self_mem_nhdsWithin]
    with z h1 h2
  rw [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
  have h1 : minus s b (ph y) =ᶠ[𝓝 z] fun z => s (ph y) z + -b := h1
  rw [h1.deriv_eq, deriv_add_const]

/-- If the only pole of `s` is a simple one, then `ds` has the degree `-2`: the function `s - s(y)`
has only one zero, so `ds` has no zeros. -/
lemma simple_pole (hs : s ∈ Mer X 0) {x : X} (ox : ord s x = (-1 : ℤ))
    (off : ∀ y, y ≠ x → 0 ≤ ord s y) : ddx s ≠ 0 ∧ deg (dv (ddx s)) = -2 := by
  classical
  have o1 : ord (ddx s) x = (-2 : ℤ) := ddx_ord hs (by norm_num) ox
  have d0 := ne_of_ord o1
  have o2 : ∀ y, y ≠ x → ord (ddx s) y = 0 := fun y hy => by
    let t := minus s (s (ph y) (pt y))
    have ht : t ∈ Mer X 0 := minus_mem hs _
    have tx : ord t x = (-1 : ℤ) := ((minus_ord hs _ x).1 (by
      rw [ox]; exact_mod_cast (by norm_num : (-1:ℤ) < 0))).trans ox
    have t0 := ne_of_ord tx
    have tn : ∀ z, z ≠ x → 0 ≤ dv t z := fun z hz => by
      have := (minus_ord hs (s (ph y) (pt y)) z).2 (off z hz)
      change 0 ≤ ord t z at this
      rw [dv_spec ht t0] at this; exact_mod_cast this
    have ty : 1 ≤ dv t y := by
      have := minus_zero hs (off y hy)
      change _ ≤ ord t y at this
      rw [dv_spec ht t0] at this; exact_mod_cast this
    have le := ge_two (Ne.symm hy) tn
    rw [deg_principal ht t0] at le
    have tx' : dv t x = -1 := by rw [dv_spec ht t0] at tx; exact_mod_cast tx
    have ty' : ord t y = (1 : ℤ) := by rw [dv_spec ht t0]; exact_mod_cast (by omega : dv t y = 1)
    rw [← minus_ddx hs (s (ph y) (pt y)) y]
    exact (ddx_ord ht one_ne_zero ty').trans (by norm_num)
  refine ⟨d0, ?_⟩
  have : dv (ddx s) = Finsupp.single x (-2) := by
    ext y
    by_cases hy : y = x
    · rw [hy, Finsupp.single_eq_same]
      rw [dv_spec (ddx_mem hs) d0] at o1; exact_mod_cast o1
    · rw [Finsupp.single_eq_of_ne hy]
      have := o2 y hy
      rw [dv_spec (ddx_mem hs) d0] at this; exact_mod_cast this
  rw [this, deg, Finsupp.sum_single_index rfl]

/-- **Step 2**, the case `g = 0`: a function with a single simple pole. -/
lemma deg_zero (g0 : finrank ℂ (Ω X) = 0) : ∃ ω ∈ Mer X 1, ω ≠ 0 ∧ deg (dv ω) = -2 := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hD : 0 ≤ Finsupp.single x (1:ℤ) := by
    intro y; rw [Finsupp.single_apply]; split_ifs <;> simp
  obtain ⟨fL, eq⟩ := effective hD
  have dD : deg (Finsupp.single x (1:ℤ)) = 1 := by simp [deg]
  have two : 1 < finrank ℂ (L (Finsupp.single x (1:ℤ))) := by omega
  have sub : B 0 (0 : X →₀ ℤ) ≤ L (Finsupp.single x (1:ℤ)) := fun s hs =>
    ⟨hs.1, fun y => le_trans (WithTop.coe_le_coe.2 (by simpa using hD y)) (hs.2 y)⟩
  obtain ⟨s, hs, hn⟩ : ∃ s ∈ L (Finsupp.single x (1:ℤ)), s ∉ B 0 (0 : X →₀ ℤ) := by
    by_contra k
    push Not at k
    have : L (Finsupp.single x (1:ℤ)) = B 0 0 := le_antisymm k sub
    rw [this, const_rank] at two; omega
  have off : ∀ y, y ≠ x → 0 ≤ ord s y := fun y hy => by
    have := hs.2 y; rwa [Finsupp.single_eq_of_ne hy, neg_zero] at this
  have s0 : s ≠ 0 := by rintro rfl; exact hn (zero_mem _)
  have at_x : dv s x = -1 := by
    have h1 := hs.2 x
    rw [dv_spec hs.1 s0, Finsupp.single_eq_same] at h1
    have h1 : -1 ≤ dv s x := by exact_mod_cast h1
    by_contra k
    refine hn ⟨hs.1, fun y => ?_⟩
    by_cases hy : y = x
    · rw [hy, dv_spec hs.1 s0]; exact_mod_cast (by simp; omega)
    · simpa using off y hy
  have ox : ord s x = (-1 : ℤ) := by rw [dv_spec hs.1 s0, at_x]
  exact ⟨ddx s, ddx_mem hs.1, simple_pole hs.1 ox off⟩

/-- **Step 2** of `geo.riemann-roch.theorem.proof`. -/
theorem canonical : (∃ ω ∈ Mer X 1, ω ≠ 0) ∧ ∀ ω ∈ Mer X 1, ω ≠ 0 →
    deg (dv ω) = 2 * finrank ℂ (Ω X) - 2 := by
  have : ∃ ω ∈ Mer X 1, ω ≠ 0 ∧ deg (dv ω) = 2 * (finrank ℂ (Ω X) : ℤ) - 2 := by
    by_cases g0 : finrank ℂ (Ω X) = 0
    · obtain ⟨ω, h, n, d⟩ := deg_zero g0
      exact ⟨ω, h, n, by rw [d, g0]; norm_num⟩
    · have fin := Dbar.finite_dim (X := X)
      obtain ⟨w, w0⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ)).1 (Nat.pos_of_ne_zero g0)
      have wm : w.1 ∈ B 1 (0 : X →₀ ℤ) := by rw [omega_eq]; exact w.2
      have w0' : w.1 ≠ 0 := fun k => w0 (Subtype.ext k)
      have K0 : 0 ≤ dv w.1 := fun x => by
        have := wm.2 x
        rw [dv_spec wm.1 w0'] at this
        simpa using (WithTop.coe_le_coe.1 this)
      refine ⟨w.1, wm.1, w0', ?_⟩
      have e := (effective K0).2
      have l : finrank ℂ (L (dv w.1)) = finrank ℂ (Ω X) := by
        have := (canon wm.1 w0' 0).finrank_eq
        rw [sub_zero] at this
        rw [this, I', neg_zero, omega_eq]
      have i : finrank ℂ (I' (dv w.1)) = 1 := by
        rw [← (canon wm.1 w0' (dv w.1)).finrank_eq, sub_self]; exact const_rank
      rw [l, i] at e; push_cast at e; omega
  obtain ⟨ω, h, n, d⟩ := this
  exact ⟨⟨ω, h, n⟩, fun ω' h' n' => by rw [deg_same h' h n' n, d]⟩

end Arche.Lessons.GeoRiemannRoch.Canonical
