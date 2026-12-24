import Arche.Lessons.GeoRiemannRoch.Spaces

/-! Step 1 of `geo.riemann-roch.theorem.proof`: the theorem of Riemann and Roch for `D ≥ 0`. -/

open Set Topology Filter Complex Metric Module
open scoped ContDiff Manifold Real
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Effective
open Shared Lift Laurent PrincipalParts Residues Mero Arche.Lessons.GeoRiemannRoch.Finite Poles Spaces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The exponents `-1, …, -D(x)`. -/
def ex (D : X →₀ ℤ) (x : D.support) (i : Fin (D x).toNat) : ℤ := -(i.1 + 1 : ℤ)

/-- The coefficients of the principal parts. -/
abbrev PP (D : X →₀ ℤ) := (Σ x : D.support, Fin (D x).toNat) → ℂ

/-- A function is sent to its principal parts. -/
def parts (D : X →₀ ℤ) : L D →ₗ[ℂ] PP D := coef 0 D (ex D)

/-- `(r_x) ↦ (ω ↦ ∑ Res_x (r_x ω))` -/
def cond (D : X →₀ ℤ) : PP D →ₗ[ℂ] Dual ℂ (Ω X) :=
  Fintype.linearCombination ℂ fun i : (Σ x : D.support, Fin (D x).toNat) =>
    resL (fun z => ((z - pt i.1.1)^(i.2.1 + 1))⁻¹) i.1.1 (by
      filter_upwards [self_mem_nhdsWithin] with z hz using pole_diff hz _)

/-- The principal part at `x`. -/
def part {D : X →₀ ℤ} (c : PP D) (x : D.support) : Fin (D x).toNat → ℂ := fun i => c ⟨x, i⟩

lemma cond_apply {D : X →₀ ℤ} (c : PP D) (w : Ω X) :
    cond D c w = ∑ x : D.support, res (fun z => polar (part c x) (pt x.1) z * w.1 (ph x.1) z) (pt x.1) := by
  rw [cond, Fintype.linearCombination_apply, LinearMap.sum_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := LinearMap.congr_fun (resL_polar (part c x) x.1) w
  refine Eq.trans ?_ this.symm
  rw [LinearMap.sum_apply]; rfl

/-- `geo.riemann-roch.principal-parts` (a), with the values of `Mer 0`. -/
lemma exists_mer {S : Finset X} {b : X → ℂ → ℂ} (hb : ∀ x ∈ S, MeromorphicAt (b x) (pt x))
    (orth : ∀ w : Ω X, ∑ x ∈ S, res (fun z => b x z * w.1 (ph x) z) (pt x) = 0) :
    ∃ s ∈ Mer X 0, (∀ x ∈ S, Reg (fun z => s (ph x) z - b x z) (pt x)) ∧ ∀ x ∉ S, 0 ≤ ord s x := by
  obtain ⟨f, hf, reg⟩ := parts_suff (fun x hx => mero_diff (hb x hx)) orth
  have an : ∀ x ∉ S, AnalyticAt ℂ (f ∘ (ph x).1.symm) (pt x) := fun x hx => by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [off_near (pt_mem x) (by rwa [pt_symm]),
      (ph x).1.open_target.mem_nhds (pt_mem x)] with z h1 h2 using hf (ph x) z h2 h1
  have raw := raw_fun (f := f) fun x => by
    by_cases h : x ∈ S
    · exact (reg_order (hb x h) (reg x h)).1
    · exact (an x h).meromorphicAt
  have near : ∀ x, nf (fun (e : Chart X) z => f (e.1.symm z)) (ph x) =ᶠ[𝓝[≠] (pt x)]
      f ∘ (ph x).1.symm := fun x => nf_near raw (pt_mem x)
  refine ⟨_, nf_mem raw, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨g, hg, e⟩ := reg x hx
    refine ⟨g, hg, ?_⟩
    filter_upwards [e, near x] with z h1 h2; rw [h2, ← h1]; rfl
  · rw [ord, meromorphicOrderAt_congr (near x)]; exact (an x hx).meromorphicOrderAt_nonneg

variable {D : X →₀ ℤ} (hD : 0 ≤ D)
include hD

lemma order_nat (s : L D) (x : X) : ((-((D x).toNat : ℤ) : ℤ) : WithTop ℤ) ≤ ord s.1 x := by
  rw [Int.toNat_of_nonneg (hD x)]; exact s.2.2 x

lemma order_off {s : Chart X → ℂ → ℂ} (hs : s ∈ L D) {x : X} (hx : x ∉ D.support) : 0 ≤ ord s x := by
  have := hs.2 x
  rwa [Finsupp.notMem_support_iff.1 hx, neg_zero] at this

lemma part_reg (s : L D) (x : D.support) :
    Reg (fun z => s.1 (ph x.1) z - polar (part (parts D s) x) (pt x.1) z) (pt x.1) := by
  have e : part (parts D s) x =
      fun k : Fin (D x).toNat => cf (s.1 (ph x.1)) (pt x.1) (-(k.1 + 1 : ℤ)) := funext fun k => rfl
  rw [e]
  exact sub_polar (s.2.1.1.1 _ _ (pt_mem x.1)) (order_nat hD s x.1)

/-- The kernel consists of the constants. -/
lemma ker_parts : finrank ℂ (LinearMap.ker (parts D)) = 1 ∧
    FiniteDimensional ℂ (LinearMap.ker (parts D)) := by
  have K : (LinearMap.ker (parts D)).map (L D).subtype = B 0 0 := by
    ext s
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.2.1, fun x => ?_⟩
      by_cases hx : x ∈ D.support
      · have r := part_reg hD s ⟨x, hx⟩
        have hs : parts D s = 0 := hs
        have z : polar (part (parts D s) ⟨x, hx⟩) (pt x) = fun _ => 0 := by
          ext z; simp [polar, part, hs]
        simp only [z, sub_zero] at r
        have r' : 0 ≤ ord s.1 x := (reg_iff (s.2.1.1.1 _ _ (pt_mem x))).1 r
        simpa using r'
      · simpa using order_off hD s.2 hx
    · rintro ⟨hs, o⟩
      refine ⟨⟨s, hs, fun x => le_trans (WithTop.coe_le_coe.2 ?_) (o x)⟩, ?_, rfl⟩
      · have := hD x; simp at this ⊢; exact this
      · ext ⟨x, i⟩
        exact cf_lt (hs.1.1 _ _ (pt_mem _)) (by simp [ex]; omega) (o x)
  have e := Submodule.finrank_map_subtype_eq (L D) (LinearMap.ker (parts D))
  rw [K, const_rank] at e
  exact ⟨e.symm, FiniteDimensional.of_finrank_pos (by omega)⟩

/-- The image consists of the principal parts that satisfy all conditions. -/
lemma range_parts : LinearMap.range (parts D) = LinearMap.ker (cond D) := by
  classical
  ext c
  constructor
  · rintro ⟨s, rfl⟩
    refine LinearMap.ext fun w => ?_
    have wm : w.1 ∈ B 1 (0 : X →₀ ℤ) := by rw [omega_eq]; exact w.2
    have wo : ∀ x, 0 ≤ ord w.1 x := fun x => by simpa using wm.2 x
    have m := Mero.prod_mem s.2.1 wm.1
    have z := res_zero (s := prod s.1 w.1) (by simpa using m) (S := D.support) fun x hx => by
      rw [ord_prod s.2.1 wm.1]; exact add_nonneg (order_off hD s.2 hx) (wo x)
    rw [cond_apply, LinearMap.zero_apply, ← z, ← Finset.sum_coe_sort D.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    have an := Ω_an w x.1
    rw [res_congr (prod_near s.2.1 wm.1 (pt_mem x.1))]
    refine (res_reg (mero_diff ((polar_mero _ _).mul an.meromorphicAt)) ?_).symm
    obtain ⟨g, hg, e⟩ := part_reg hD s x
    refine ⟨fun z => g z * w.1 (ph x.1) z, hg.mul an, ?_⟩
    filter_upwards [e] with z hz; rw [← hz, Pi.mul_apply]; ring
  · intro hc
    let b : X → ℂ → ℂ := fun x => if h : x ∈ D.support then polar (part c ⟨x, h⟩) (pt x) else 0
    have hb : ∀ x (h : x ∈ D.support), b x = polar (part c ⟨x, h⟩) (pt x) := fun x h => dite_eq_left h
    obtain ⟨s, hs, reg, off⟩ := exists_mer (S := D.support) (b := b)
      (fun x hx => by rw [hb x hx]; exact polar_mero _ _) fun w => by
        have := LinearMap.congr_fun hc w
        rw [cond_apply, LinearMap.zero_apply] at this
        rw [← this, ← Finset.sum_coe_sort D.support]
        exact Finset.sum_congr rfl fun x _ => by rw [hb x.1 x.2]
    refine ⟨⟨s, hs, fun x => ?_⟩, ?_⟩
    · by_cases h : x ∈ D.support
      · obtain ⟨g, hg, e⟩ := reg x h
        have e : s (ph x) =ᶠ[𝓝[≠] (pt x)] polar (part c ⟨x, h⟩) (pt x) + g := by
          filter_upwards [e] with z hz
          rw [Pi.add_apply, ← hz, hb x h]; ring
        rw [ord, meromorphicOrderAt_congr e]
        refine le_trans (le_min ?_ ?_) (meromorphicOrderAt_add (polar_mero _ _) hg.meromorphicAt)
        · have := polar_ge (part c ⟨x, h⟩) (pt x)
          rwa [Int.toNat_of_nonneg (hD x)] at this
        · exact le_trans (WithTop.coe_le_coe.2 (by have := hD x; simp at this ⊢; exact this))
            hg.meromorphicOrderAt_nonneg
      · rw [Finsupp.notMem_support_iff.1 h]; exact off x h
    ext ⟨x, i⟩
    obtain ⟨g, hg, e⟩ := reg x.1 x.2
    have e : s (ph x.1) =ᶠ[𝓝[≠] (pt x.1)] fun z => polar (part c x) (pt x.1) z + g z := by
      filter_upwards [e] with z hz
      rw [← hz, hb x.1 x.2]; ring
    change cf (s (ph x.1)) (pt x.1) (-(i.1 + 1 : ℤ)) = _
    rw [cf_congr e]
    have l := cf_lin (polar_mero (part c x) (pt x.1)) hg.meromorphicAt 1 1 (-(i.1 + 1 : ℤ))
    simp only [one_mul] at l
    refine l.trans ?_
    rw [cf_polar, cf_lt (n := 0) hg.meromorphicAt (by omega) hg.meromorphicOrderAt_nonneg, add_zero]
    rfl

/-- The forms that give the zero condition are those of `I(D)`. -/
lemma rank_cond : finrank ℂ (LinearMap.range (cond D)) + finrank ℂ (I' D) = finrank ℂ (Ω X) := by
  classical
  have fin := Dbar.finite_dim (X := X)
  have K : (LinearMap.range (cond D)).dualCoannihilator.map (Ω X).subtype = I' D := by
    ext w
    constructor
    · rintro ⟨w, hw, rfl⟩
      have wm : w.1 ∈ B 1 (0 : X →₀ ℤ) := by rw [omega_eq]; exact w.2
      refine ⟨wm.1, fun x => ?_⟩
      have o0 : ((0:ℤ) : WithTop ℤ) ≤ ord w.1 x := by simpa using wm.2 x
      rw [_root_.neg_apply, neg_neg]
      by_cases hx : x ∈ D.support
      · have := climb (m := 0) (wm.1.1.1 _ _ (pt_mem x)) o0 (D x).toNat
          fun i hi => by
            have h := (Submodule.mem_dualCoannihilator _).1 hw _
              ⟨Pi.single (⟨⟨x, hx⟩, ⟨i, hi⟩⟩ : Σ x : D.support, Fin (D x).toNat) 1, rfl⟩
            rw [cond, Fintype.linearCombination_apply_single, one_smul] at h
            rw [← h, cf]
            change _ = res _ _
            congr 1; ext z
            rw [show (-(0 + (i:ℤ)) - 1 : ℤ) = -((i + 1 : ℕ) : ℤ) by omega, zpow_neg,
              zpow_natCast, mul_comm]
        rw [Int.toNat_of_nonneg (hD x), zero_add] at this; exact this
      · rw [Finsupp.notMem_support_iff.1 hx]; simpa using wm.2 x
    · intro hw
      have w0 : w ∈ Ω X := by
        rw [← omega_eq]
        refine ⟨hw.1, fun x => le_trans (WithTop.coe_le_coe.2 ?_) (hw.2 x)⟩
        have := hD x; simp at this ⊢; exact this
      refine ⟨⟨w, w0⟩, (Submodule.mem_dualCoannihilator _).2 ?_, rfl⟩
      rintro _ ⟨c, rfl⟩
      rw [cond_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have := res_sum Finset.univ (p := pt x.1) (part c x)
        (a := fun (k : Fin (D x).toNat) z => ((z - pt x.1)^(k.1 + 1))⁻¹ * w (ph x.1) z) fun k _ => by
          filter_upwards [self_mem_nhdsWithin, mero_diff (hw.1.1.1 _ _ (pt_mem x.1))] with z h1 h2
            using (pole_diff h1 _).mul h2
      refine Eq.trans (congrArg (res · (pt x.1)) ?_) (this.trans (Finset.sum_eq_zero fun k _ => ?_))
      · ext z; simp only [polar, Finset.sum_mul, mul_assoc]
      · have o := hw.2 x.1
        rw [_root_.neg_apply, neg_neg] at o
        have h1 : ((k.1 : ℕ) : ℤ) < D x := by
          have := k.2; have := Int.toNat_of_nonneg (hD x); omega
        have c0 := cf_lt (hw.1.1.1 _ _ (pt_mem x.1)) h1 o
        rw [← mul_zero (part c x k), ← c0, cf]
        congr 2; ext z
        rw [show (-(k.1:ℤ) - 1 : ℤ) = -((k.1 + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
          zpow_natCast, mul_comm]
  have e := Submodule.finrank_map_subtype_eq (Ω X) (LinearMap.range (cond D)).dualCoannihilator
  rw [K] at e
  rw [e]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range (cond D))

/-- **Step 1** of `geo.riemann-roch.theorem.proof`. -/
theorem effective : FiniteDimensional ℂ (L D) ∧
    (finrank ℂ (L D) : ℤ) - finrank ℂ (I' D) = deg D + 1 - finrank ℂ (Ω X) := by
  obtain ⟨k1, kf⟩ := ker_parts hD
  have fL : FiniteDimensional ℂ (L D) := fin_ker (parts D) kf
  refine ⟨fL, ?_⟩
  have a := LinearMap.finrank_range_add_finrank_ker (parts D)
  have b := LinearMap.finrank_range_add_finrank_ker (cond D)
  have c := rank_cond hD
  rw [range_parts hD] at a
  rw [finrank_fintype_fun_eq_card] at b
  have d := deg_card hD
  omega

end Arche.Lessons.GeoRiemannRoch.Effective
