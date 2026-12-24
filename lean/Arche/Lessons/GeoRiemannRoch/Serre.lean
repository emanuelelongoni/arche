import Arche.Lessons.GeoRiemannRoch.Pairing

/-! `geo.riemann-roch.serre.proof`: the duality of Serre. The pairing and Steps 1 and 2
are in the file `Pairing.lean`. -/

open Set Topology Filter Complex Metric Module
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Serre
open Shared Lift Laurent PrincipalParts Residues Mero Arche.Lessons.GeoRiemannRoch.Finite Poles Spaces
  Effective Canonical RiemannRoch Pairing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]

/-- Inclusion of a space of forms in all forms. -/
def inc (D : X →₀ ℤ) : I' D →ₗ[ℂ] Mer X 1 := Submodule.inclusion fun _ h => h.1
/-- Inclusion of the holomorphic forms. -/
def incΩ : Ω X →ₗ[ℂ] Mer X 1 := Submodule.inclusion fun w h => by
  rw [← omega_eq] at h; exact h.1

/-- The families in `R(D)`, as a part of `R`. -/
abbrev RF (D : X →₀ ℤ) : Submodule ℂ (Fam X) := (RD D).comap (Fam X).subtype

/-- The map `λ : R → Ω(X)*`. -/
def lam : Fam X →ₗ[ℂ] Dual ℂ (Ω X) := (LinearMap.lcomp ℂ ℂ incΩ).comp pair

lemma lam_apply (r : Fam X) (w : Ω X) : lam r w = pair r (incΩ w) := rfl

/-- The kernel of `λ` is `R(0) + M`, by the theorem on principal parts. -/
lemma ker_lam {r : Fam X} (h : lam r = 0) : r.1 ∈ RD 0 ⊔ MM X := by
  let S := r.2.2.toFinset
  obtain ⟨s, hs, reg, off⟩ := exists_mer (S := S) (b := r.1) (fun x _ => r.2.1 x) fun w => by
    have := LinearMap.congr_fun h w
    rw [lam_apply, pair_apply, LinearMap.zero_apply] at this
    rw [← this]
    refine (finsum_eq_sum_of_support_subset _ fun x hx => ?_).symm
    by_contra k
    have k : 0 ≤ meromorphicOrderAt (r.1 x) (pt x) := by simpa [S] using k
    exact hx (term_zero (r.2.1 x) (Ω_an w x).meromorphicAt
      (add_nonneg k (Ω_an w x).meromorphicOrderAt_nonneg))
  have mF : r.1 - rest s ∈ Fam X := sub_mem r.2 (rest_mem hs)
  have e : r.1 = (r.1 - rest s) + rest s := by abel
  rw [e]
  refine Submodule.add_mem_sup ⟨mF, fun x => ?_⟩ ⟨s, hs, rfl⟩
  have : 0 ≤ meromorphicOrderAt ((r.1 - rest s) x) (pt x) := by
    rw [(mF.1 x).meromorphicOrderAt_nonneg_iff]
    by_cases hx : x ∈ S
    · obtain ⟨g, hg, e⟩ := reg x hx
      refine ⟨fun z => -g z, hg.neg, ?_⟩
      filter_upwards [e] with z hz
      rw [← hz]; change r.1 x z - s (ph x) z = _; ring
    · have k : 0 ≤ meromorphicOrderAt (r.1 x) (pt x) := by simpa [S] using hx
      obtain ⟨g, hg, e⟩ := ((r.2.1 x).meromorphicOrderAt_nonneg_iff).1 k
      obtain ⟨g', hg', e'⟩ := ((hs.1.1 _ _ (pt_mem x)).meromorphicOrderAt_nonneg_iff).1 (off x hx)
      refine ⟨fun z => g z - g' z, hg.sub hg', ?_⟩
      filter_upwards [e, e'] with z h1 h2
      rw [← h1, ← h2]; rfl
  simpa using this

lemma RD_mono {D E : X →₀ ℤ} (h : D ≤ E) : RD D ≤ RD E := fun _ hr =>
  ⟨hr.1, fun x => le_trans (WithTop.coe_le_coe.2 (neg_le_neg (h x))) (hr.2 x)⟩

lemma I_mono {D E : X →₀ ℤ} (h : D ≤ E) : I' E ≤ I' D := fun _ hw =>
  ⟨hw.1, fun x => le_trans (WithTop.coe_le_coe.2 (by
    rw [_root_.neg_apply, _root_.neg_apply, neg_neg, neg_neg]; exact h x)) (hw.2 x)⟩

/-- **Step 3**. -/
lemma step_three {A : X →₀ ℤ} (hA : 0 ≤ A) (r : Fam X)
    (h : ∀ w : Mer X 1, w.1 ∈ I' A → pair r w = 0) : r.1 ∈ RD A ⊔ MM X := by
  have fin := Dbar.finite_dim (X := X)
  let U := (RF A).map lam
  have fU : FiniteDimensional ℂ U := FiniteDimensional.finiteDimensional_submodule U
  have mem : lam r ∈ U := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U), Submodule.mem_dualAnnihilator]
    intro w hw
    refine h (incΩ w) (step_two (incΩ w) fun t ht => ?_)
    exact (Submodule.mem_dualCoannihilator _).1 hw _ ⟨t, ht, rfl⟩
  obtain ⟨t, ht, e⟩ := mem
  have k := ker_lam (r := r - t) (by rw [map_sub, e, sub_self])
  have : r.1 = (r - t).1 + t.1 := by
    change r.1 = (r.1 - t.1) + t.1; abel
  rw [this]
  exact add_mem (sup_le_sup_right (RD_mono hA) _ k) (Submodule.mem_sup_left ht)

/-- The coefficients of a family in `R(A)` with the exponents `-A(x), …, -D(x) - 1`, where
`C = A - D`. They describe `R(A)/R(D)`. -/
def coR (A C : X →₀ ℤ) : RF A →ₗ[ℂ] PP C where
  toFun r i := cf (r.1.1 i.1.1) (pt i.1.1) (-A i.1.1 + (i.2.1 : ℤ))
  map_add' r t := by
    ext i
    have := cf_lin (r.1.2.1 i.1.1) (t.1.2.1 i.1.1) 1 1 (-A i.1.1 + (i.2.1 : ℤ))
    simp only [one_mul] at this; exact this
  map_smul' c r := by
    ext i
    have := cf_lin (r.1.2.1 i.1.1) (r.1.2.1 i.1.1) c 0 (-A i.1.1 + (i.2.1 : ℤ))
    simp only [zero_mul, add_zero] at this; exact this

lemma ker_coR {A C : X →₀ ℤ} (hC : 0 ≤ C) (r : RF A) : coR A C r = 0 ↔ r.1.1 ∈ RD (A - C) := by
  constructor
  · intro h
    refine ⟨r.1.2, fun x => ?_⟩
    rw [_root_.sub_apply]
    by_cases hx : x ∈ C.support
    · have := climb (r.1.2.1 x) (r.2.2 x) (C x).toNat fun i hi => congrFun h ⟨⟨x, hx⟩, ⟨i, hi⟩⟩
      rw [Int.toNat_of_nonneg (hC x)] at this
      rw [neg_sub, sub_eq_neg_add]; exact this
    · rw [Finsupp.notMem_support_iff.1 hx, sub_zero]; exact r.2.2 x
  · intro h
    ext ⟨x, i⟩
    have h1 : ((i.1 : ℕ) : ℤ) < C x := by
      have := i.2; have := Int.toNat_of_nonneg (hC x); omega
    refine cf_lt (r.1.2.1 x.1) ?_ (h.2 x.1)
    change -A x.1 + (i.1 : ℤ) < _
    rw [_root_.sub_apply]; omega

lemma sur_coR (A C : X →₀ ℤ) : Function.Surjective (coR A C) := by
  classical
  intro c
  -- the family with the given coefficients
  let b : X → ℂ → ℂ := fun x => if h : x ∈ C.support then
    fun z => ∑ i : Fin (C x).toNat, c ⟨⟨x, h⟩, i⟩ * (z - pt x)^(-A x + (i.1 : ℤ)) else 0
  have hb : ∀ x (h : x ∈ C.support), b x = fun z => ∑ i : Fin (C x).toNat,
    c ⟨⟨x, h⟩, i⟩ * (z - pt x)^(-A x + (i.1 : ℤ)) := fun x h => dite_eq_left h
  have hb' : ∀ x ∉ C.support, b x = 0 := fun x h => dite_eq_right h
  have mb : ∀ x, MeromorphicAt (b x) (pt x) := fun x => by
    by_cases h : x ∈ C.support
    · rw [hb x h]
      exact MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ _).mul (pow_mero _ _)
    · rw [hb' x h]; exact MeromorphicAt.const 0 _
  have top : ∀ x ∉ C.support, meromorphicOrderAt (b x) (pt x) = ⊤ := fun x h => by
    rw [hb' x h]; exact meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)
  have ob : ∀ x, ((-A x : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (b x) (pt x) := fun x => by
    by_cases h : x ∈ C.support
    · have ag : AnalyticAt ℂ (fun z => ∑ i : Fin (C x).toNat, c ⟨⟨x, h⟩, i⟩ * (z - pt x)^i.1) (pt x) :=
        Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
      have e : b x =ᶠ[𝓝[≠] (pt x)] (fun z => (z - pt x)^(-A x)) * fun z =>
          ∑ i : Fin (C x).toNat, c ⟨⟨x, h⟩, i⟩ * (z - pt x)^i.1 := by
        filter_upwards [self_mem_nhdsWithin] with z ne
        have ne : z - pt x ≠ 0 := sub_ne_zero.2 ne
        rw [hb x h, Pi.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_add₀ ne, zpow_natCast]; ring
      rw [meromorphicOrderAt_congr e, meromorphicOrderAt_mul (pow_mero _ _) ag.meromorphicAt, pow_order]
      exact le_add_of_nonneg_right ag.meromorphicOrderAt_nonneg
    · rw [top x h]; exact le_top
  have mF : b ∈ Fam X := ⟨mb, C.support.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (by rw [top x h]; exact le_top)⟩
  refine ⟨⟨⟨b, mF⟩, mF, ob⟩, ?_⟩
  ext ⟨x, i⟩
  change cf (b x.1) (pt x.1) (-A x.1 + (i.1 : ℤ)) = _
  rw [hb x.1 x.2, cf_sum _ _ fun k _ => pow_mero _ _]
  simp only [cf_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have : ¬ (-A x.1 + (k.1 : ℤ) = -A x.1 + (i.1 : ℤ)) := fun h => hk (Fin.ext (by omega))
    rw [ite_eq_right this, mul_zero]
  · simp

/-- **Step 4**. -/
lemma step_four {D : X →₀ ℤ} (r : Fam X) (h : ∀ w : Mer X 1, w.1 ∈ I' D → pair r w = 0) :
    r.1 ∈ RD D ⊔ MM X := by
  obtain ⟨rr, -, -⟩ := riemann_roch X
  obtain ⟨A, hA, hC⟩ := above D
  have hAD : D ≤ A := sub_nonneg.1 hC
  have dC : deg (A - D) = deg A - deg D := deg_sub A D
  have AC : A - (A - D) = D := sub_sub_cancel A D
  generalize A - D = C at hC dC AC
  have fA := (rr A).1
  have fD := (rr D).2.1
  -- the pairing of `V = R(A)/R(D)` with `I(D)`
  obtain ⟨σ, hσ⟩ := (coR A C).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (sur_coR A C))
  have hσ : ∀ c, coR A C (σ c) = c := fun c => LinearMap.congr_fun hσ c
  let P : RF A →ₗ[ℂ] Dual ℂ (I' D) := (LinearMap.lcomp ℂ ℂ (inc D)).comp (pair.comp (RF A).subtype)
  have hP : ∀ r w, P r w = pair r.1 (inc D w) := fun _ _ => rfl
  let Φ := P.comp σ
  have fac : ∀ r : RF A, Φ (coR A C r) = P r := fun r => by
    have k : (r - σ (coR A C r)).1.1 ∈ RD (A - C) := (ker_coR hC _).1 
      ((LinearMap.map_sub (coR A C) r (σ (coR A C r))).trans (by rw [hσ, sub_self]))
    rw [AC] at k
    have : P (r - σ (coR A C r)) = 0 := LinearMap.ext fun w => pair_RD _ k _ w.2
    exact (sub_eq_zero.1 ((LinearMap.map_sub P r (σ (coR A C r))).symm.trans this)).symm
  -- the elements of `I(D)` that pair to zero with `V`
  have ann : (LinearMap.range Φ).dualCoannihilator.map (I' D).subtype = I' A := by
    ext w
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine step_two (inc D w) fun t ht => ?_
      have := (Submodule.mem_dualCoannihilator _).1 hw _ ⟨coR A C ⟨t, ht⟩, rfl⟩
      rw [fac] at this; exact this
    · intro hw
      refine ⟨⟨w, I_mono hAD hw⟩, (Submodule.mem_dualCoannihilator _).2 ?_, rfl⟩
      rintro _ ⟨c, rfl⟩
      exact pair_RD (σ c).1 (σ c).2 (inc D ⟨w, I_mono hAD hw⟩) hw
  have d1 := Submodule.finrank_map_subtype_eq (I' D) (LinearMap.range Φ).dualCoannihilator
  rw [ann] at d1
  have d2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range Φ)
  have d3 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [finrank_fintype_fun_eq_card] at d3
  have d4 := deg_card hC
  -- the image of `L(A)` in `V`
  let j : L A →ₗ[ℂ] RF A :=
    { toFun := fun s => ⟨⟨rest s.1, rest_mem s.2.1⟩, rest_mem s.2.1, s.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let τ : L A →ₗ[ℂ] PP C := (coR A C).comp j
  have kτ : (LinearMap.ker τ).map (L A).subtype = L D := by
    ext s
    constructor
    · rintro ⟨s, hs, rfl⟩
      have := (ker_coR hC _).1 hs
      rw [AC] at this
      exact ⟨s.2.1, this.2⟩
    · intro hs
      refine ⟨⟨s, hs.1, fun x => le_trans (WithTop.coe_le_coe.2 (neg_le_neg (hAD x))) (hs.2 x)⟩, ?_, rfl⟩
      refine (ker_coR hC _).2 ?_
      rw [AC]; exact ⟨rest_mem hs.1, hs.2⟩
  have e1 := Submodule.finrank_map_subtype_eq (L A) (LinearMap.ker τ)
  rw [kτ] at e1
  have e2 := LinearMap.finrank_range_add_finrank_ker τ
  have sub : LinearMap.range τ ≤ LinearMap.ker Φ := by
    rintro _ ⟨s, rfl⟩
    rw [LinearMap.mem_ker]
    change Φ (coR A C _) = 0
    rw [fac]
    exact LinearMap.ext fun w => pair_M s.2.1 _
  have r1 := (rr A).2.2
  have r2 := (rr D).2.2
  have same : LinearMap.range τ = LinearMap.ker Φ := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  -- the end
  obtain ⟨t, ht, m, hm, e⟩ := Submodule.mem_sup.1 (step_three hA r fun w hw => h w (I_mono hAD hw))
  obtain ⟨s, hs, rfl⟩ := hm
  let t' : RF A := ⟨⟨t, ht.1⟩, ht⟩
  have tr : r = t'.1 + ⟨rest s, rest_mem hs⟩ := Subtype.ext e.symm
  have t0 : coR A C t' ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker, fac]
    refine LinearMap.ext fun w => ?_
    have h1 := h (inc D w) w.2
    rw [tr, map_add, LinearMap.add_apply, pair_M hs, add_zero] at h1
    exact h1
  rw [← same] at t0
  obtain ⟨u, hu⟩ := t0
  let u' : RF A := ⟨⟨rest u.1, rest_mem u.2.1⟩, rest_mem u.2.1, u.2.2⟩
  have hu : coR A C u' = coR A C t' := hu
  have k := (ker_coR hC (t' - u')).1 
    ((LinearMap.map_sub (coR A C) t' u').trans (by rw [hu, sub_self]))
  rw [AC] at k
  have k : t - rest u.1 ∈ RD D := k
  rw [← e, show t + rest s = (t - rest u.1) + (rest u.1 + rest s) by abel]
  exact Submodule.add_mem_sup k (add_mem ⟨u.1, u.2.1, rfl⟩ ⟨s, hs, rfl⟩)

/-- `geo.riemann-roch.serre.proof`. The pairing `⟨r, ω⟩ = ∑ Res_x (r_x ω)` is well defined on
`H¹(D) × I(D)`, where `H¹(D) = R/(R(D) + M)`, and it is a perfect pairing of spaces of finite
dimension: each linear function on one of the spaces is given by exactly one element of the other.
So `dim H¹(D) = i(D)` and `ℓ(D) - dim H¹(D) = deg D + 1 - g`. -/
theorem serre {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (D : X →₀ ℤ) :
    ∃ P : H1 D →ₗ[ℂ] I' D →ₗ[ℂ] ℂ,
      (∀ (r : Fam X) (w : I' D), P (Submodule.Quotient.mk r) w =
        ∑ᶠ x, res (fun z => r.1 x z * w.1 (ph x) z) (pt x)) ∧
      FiniteDimensional ℂ (H1 D) ∧ FiniteDimensional ℂ (I' D) ∧
      Function.Bijective P ∧ Function.Bijective P.flip ∧
      finrank ℂ (H1 D) = finrank ℂ (I' D) ∧
      (finrank ℂ (L D) : ℤ) - finrank ℂ (H1 D) = deg D + 1 - finrank ℂ (Ω X) := by
  obtain ⟨-, fI, rr⟩ := (riemann_roch X).1 D
  let P : H1 D →ₗ[ℂ] I' D →ₗ[ℂ] ℂ := Submodule.liftQ _ ((LinearMap.lcomp ℂ ℂ (inc D)).comp pair) (by
    intro r hr
    obtain ⟨t, ht, m, ⟨s, hs, rfl⟩, e⟩ := Submodule.mem_sup.1 hr
    have tr : r = ⟨t, ht.1⟩ + ⟨rest s, rest_mem hs⟩ := Subtype.ext e.symm
    refine LinearMap.ext fun w => ?_
    change pair r (inc D w) = 0
    rw [tr, map_add, LinearMap.add_apply, pair_M hs, add_zero]
    exact pair_RD ⟨t, ht.1⟩ ht _ w.2)
  have hP : ∀ (r : Fam X) (w : I' D), P (Submodule.Quotient.mk r) w = pair r (inc D w) := fun _ _ => rfl
  have i1 : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2 (step_four r fun w hw => LinearMap.congr_fun hq ⟨w.1, hw⟩)
  have fH : FiniteDimensional ℂ (H1 D) := FiniteDimensional.of_injective P i1
  have i2 : Function.Injective P.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra w0
    have w0 : w.1 ≠ 0 := fun k => w0 (Subtype.ext k)
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have := (step_two (E := Finsupp.single x (dv w.1 x + 1)) (inc D w) fun r _ =>
      LinearMap.congr_fun hw (Submodule.Quotient.mk r)).2 x
    rw [_root_.neg_apply, neg_neg, Finsupp.single_eq_same] at this
    change _ ≤ ord w.1 x at this
    rw [dv_spec w.2.1 w0] at this
    have : dv w.1 x + 1 ≤ dv w.1 x := by exact_mod_cast this
    omega
  have l1 := LinearMap.finrank_le_finrank_of_injective i1
  have l2 := LinearMap.finrank_le_finrank_of_injective i2
  have d1 : finrank ℂ (I' D →ₗ[ℂ] ℂ) = finrank ℂ (I' D) := Subspace.dual_finrank_eq
  have d2 : finrank ℂ (H1 D →ₗ[ℂ] ℂ) = finrank ℂ (H1 D) := Subspace.dual_finrank_eq
  have eq : finrank ℂ (H1 D) = finrank ℂ (I' D) := by omega
  exact ⟨P, fun r w => hP r w, fH, fI,
    ⟨i1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 i1⟩,
    ⟨i2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 i2⟩, eq, by omega⟩

end Arche.Lessons.GeoRiemannRoch.Serre
