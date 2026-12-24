import Arche.Lessons.GeoRiemannRoch.Lift

/-! `geo.riemann-roch.principal-parts.proof`: meromorphic functions and forms with given principal
parts. -/

open MeasureTheory Set Topology Filter Complex Metric Laplacian
open scoped ContDiff Manifold Real ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.PrincipalParts
open Shared Integral Energy Potential Forms Arche.Lessons.GeoRiemannRoch.Finite Dbar Residues Lift

/-- `a` is holomorphic at `p` after a change of the value at `p`. -/
def Reg (a : ℂ → ℂ) (p : ℂ) : Prop := ∃ g, AnalyticAt ℂ g p ∧ a =ᶠ[𝓝[≠] p] g

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The function `f` is holomorphic outside `S`. -/
def HoloOff (S : Finset X) (f : X → ℂ) : Prop := ∀ e : Chart X, ∀ z ∈ e.1.target, e.1.symm z ∉ S →
  DifferentiableAt ℂ (f ∘ e.1.symm) z

/-- A form `a dz` that is holomorphic outside `S`, given by its coefficient in each chart. -/
structure FormOff (S : Finset X) (s : Chart X → ℂ → ℂ) : Prop where
  change : ∀ e e', ∀ z ∈ ov e e', e.1.symm z ∉ S → s e z = deriv (tr e e') z * s e' (tr e e' z)
  holo : ∀ e : Chart X, ∀ z ∈ e.1.target, e.1.symm z ∉ S → DifferentiableAt ℂ (s e) z

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {S : Finset X}

lemma off_near {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) (h : e.1.symm z ∉ S) :
    ∀ᶠ y in 𝓝 z, e.1.symm y ∉ S :=
  (e.1.continuousAt_symm hz).eventually (S.finite_toSet.isClosed.isOpen_compl.mem_nhds h)

/-- Near a point of `S` there is no other point of `S`. -/
lemma punct (x : X) : ∀ᶠ z in 𝓝[≠] (pt x), z ∈ (ph x).1.target ∧ (ph x).1.symm z ∉ S := by
  classical
  have cl : IsClosed ((S.erase x : Finset X) : Set X) := (Finset.finite_toSet _).isClosed
  have n2 := ((ph x).1.continuousAt_symm (pt_mem x)).eventually (cl.isOpen_compl.mem_nhds (by simp))
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [n2, (ph x).1.open_target.mem_nhds (pt_mem x)] with z h1 h2 h3
  refine ⟨h2, fun h => h1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun k => h3 ?_, h⟩))⟩
  exact (ph x).1.symm.injOn h2 (pt_mem x) (k.trans (pt_symm x).symm)

variable [CompactSpace X]

/-- The sum of the residues of a form that is holomorphic outside `S` is `0`
(`geo.riemann-surfaces.residues`): `(1 - ∑ χ_x) s` is a smooth form, and `∫ d((1 - ∑ χ_x) s) = 0`. -/
theorem residue_sum {s : Chart X → ℂ → ℂ} (hs : FormOff S s) :
    ∑ x ∈ S, res (s (ph x)) (pt x) = 0 := by
  classical
  borelize X
  obtain ⟨c⟩ := exists_cutoff X
  obtain ⟨D⟩ := exists_discs S (a := fun x => s (ph x)) fun x _ => by
    filter_upwards [punct x] with z hz using hs.holo _ z hz.1 hz.2
  let K : Chart X → ℂ → ℂ := fun e z => 1 - ∑ x ∈ S, lift (ph x) (D.χ x) e z
  have L : ∀ x ∈ S, Lives (ph x) (D.χ x) := fun x hx => D.lives hx fun w => D.χ_out hx
  have sK : ∀ e : Chart X, ContDiffOn ℝ ∞ (K e) e.1.target := fun e => by
    refine contDiffOn_const.sub (ContDiffOn.sum fun x hx => ?_)
    simpa using lift_smooth (L x hx) cutC_smooth e (k := fun _ => 1) contDiffOn_const
  have K0 : ∀ e : Chart X, ∀ z ∈ e.1.target, e.1.symm z ∈ S → K e =ᶠ[𝓝 z] fun _ => 0 := by
    intro e z hz hy
    have h1 : ∀ x ∈ S.erase (e.1.symm z), lift (ph x) (D.χ x) e =ᶠ[𝓝 z] fun _ => 0 := fun x hx =>
      have hx := Finset.mem_erase.1 hx
      D.other hx.2 hy hx.1.symm (fun w => D.χ_out hx.2) hz rfl
    have hz' : z ∈ ov e (ph (e.1.symm z)) := mem_ov.2 ⟨hz, mem_chart_source ℂ _⟩
    have n := (tr_deriv hz').continuousAt.eventually (near_one (p := pt (e.1.symm z)) (D.pos _ hy))
    filter_upwards [(Filter.eventually_all_finset _).2 h1, lift_near (u := D.χ (e.1.symm z)) hz', n]
      with w h2 h3 h4
    simp only [K]
    rw [← Finset.add_sum_erase _ _ hy, Finset.sum_eq_zero fun x hx => h2 x hx, h3]
    simp only [Function.comp, Discs.χ, h4]; simp
  let σ : Form1 X :=
    { a := fun e z => K e z * s e z
      b := fun _ _ => 0
      sa := fun e z hz => by
        refine ContDiffAt.contDiffWithinAt ?_
        by_cases h : e.1.symm z ∈ S
        · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [K0 e z hz h] with y hy; rw [hy, zero_mul]
        · have o : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (s e) y := by
            filter_upwards [off_near hz h, e.1.open_target.mem_nhds hz] with y h1 h2
            exact hs.holo e y h2 h1
          exact ((sK e).contDiffAt (e.1.open_target.mem_nhds hz)).mul
            (((analyticAt_iff_eventually_differentiableAt.2 o).contDiffAt (n := ∞)).restrict_scalars ℝ)
      sb := fun _ => contDiffOn_const
      ca := fun e e' z hz => by
        have k : K e' (tr e e' z) = K e z := by simp only [K, lift_change hz]
        rw [k]
        by_cases h : e.1.symm z ∈ S
        · rw [(K0 e z (mem_ov.1 hz).1 h).eq_of_nhds]; ring
        · rw [hs.change e e' z hz h]; ring
      cb := fun _ _ _ _ => by simp }
  have hb := D.holo
  have val := int_pieces c (D.pieces hb) (ρ := σ.d) (-2 * I) fun e z hz => by
    have d0 : dz (fun _ => (0:ℂ)) z = 0 := by simp [dz]
    simp only [Form1.d, σ, d0, zero_sub, mul_neg]
    by_cases h : e.1.symm z ∈ S
    · have n : (fun z => K e z * s e z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [K0 e z hz h] with y hy; rw [hy, zero_mul]
      have t : ∀ x ∈ S, ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) *
          lift (ph x) ((D.pieces hb).q x) e z = 0 := fun x hx => by
        rw [show lift (ph x) ((D.pieces hb).q x) e z = 0 from (D.flat hx h hz rfl).eq_of_nhds,
          mul_zero]
      rw [dbar_eq n, Finset.sum_eq_zero t]; simp [dbar]
    · have hol := hs.holo e z hz h
      have hr := hol.restrictScalars ℝ
      have dl := fun x (hx : x ∈ S) => lift_dbar (L x hx) hz fun _ =>
        (cutC_smooth (p := pt x) (R := D.R x)).differentiable (by simp) (tr e (ph x) z)
      have dK := (HasFDerivAt.fun_sum fun x hx => (dl x hx).1.hasFDerivAt).const_sub (1:ℂ)
      have dK' : dbar (K e) z = -∑ x ∈ S, dbar (lift (ph x) (D.χ x) e) z := by
        have : fderiv ℝ (K e) z = _ := dK.fderiv
        rw [dbar, this]
        simp only [dbar, _root_.neg_apply, _root_.sum_apply, Finset.mul_sum, mul_neg, ← neg_add,
          ← Finset.sum_add_distrib, Finset.sum_div, neg_div]
      rw [dbar_mul (((sK e).contDiffAt (e.1.open_target.mem_nhds hz)).differentiableAt (by simp)) hr,
        (holo_iff hr).1 hol, mul_zero, add_zero, dK']
      simp only [neg_mul, neg_neg, mul_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(dl x hx).2]
      by_cases k : e.1.symm z ∈ (ph x).1.source
      · rw [lift_in k, lift_in k, hs.change e (ph x) z (mem_ov.2 ⟨hz, k⟩) h, sq_conj]
        simp only [Discs.pieces, Discs.χ]; ring
      · rw [lift_out k, lift_out k]; simp
  rw [stokes, Finset.sum_congr rfl fun x hx => D.int_piece hb hx, ← Finset.mul_sum] at val
  simpa [Real.pi_ne_zero] using val.symm

/-- The product of a function and a holomorphic form. -/
lemma mul_form {f : X → ℂ} (hf : HoloOff S f) (w : Ω X) :
    FormOff S fun e z => f (e.1.symm z) * w.1 e z where
  change e e' z hz _ := by rw [w.2.2.1 e e' z hz, tr_symm hz]; ring
  holo e z hz h := (hf e z hz h).mul (((w.2.1 e) z hz).differentiableAt (e.1.open_target.mem_nhds hz))

lemma Ω_an (w : Ω X) (x : X) : AnalyticAt ℂ (w.1 (ph x)) (pt x) :=
  ((w.2.1 (ph x)).analyticOnNhd (ph x).1.open_target) _ (pt_mem x)

lemma punct_an {a : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ a p) :
    ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ a z :=
  (h.eventually_analyticAt.mono fun _ h => h.differentiableAt).filter_mono nhdsWithin_le_nhds

/-- A regular difference does not change the residue. -/
lemma res_reg {a b : ℂ → ℂ} {p : ℂ} (hb : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ b z)
    (h : Reg (fun z => a z - b z) p) : res a p = res b p := by
  obtain ⟨g, hg, e⟩ := h
  rw [res_congr (b := fun z => 1 * b z + 1 * g z) (by
    filter_upwards [e] with z hz; rw [← hz]; ring), res_lin hb (punct_an hg), res_analytic hg]
  ring

/-- **Step 2**, the condition is necessary. -/
theorem parts_nec {b : X → ℂ → ℂ} (hb : ∀ x ∈ S, ∀ᶠ z in 𝓝[≠] (pt x), DifferentiableAt ℂ (b x) z)
    {f : X → ℂ} (hf : HoloOff S f) (reg : ∀ x ∈ S, Reg (fun z => f ((ph x).1.symm z) - b x z) (pt x))
    (w : Ω X) : ∑ x ∈ S, res (fun z => b x z * w.1 (ph x) z) (pt x) = 0 := by
  rw [← residue_sum (mul_form hf w)]
  refine Finset.sum_congr rfl fun x hx => (res_reg ?_ ?_).symm
  · filter_upwards [hb x hx, punct_an (Ω_an w x)] with z h1 h2 using h1.mul h2
  · obtain ⟨g, hg, e⟩ := reg x hx
    refine ⟨fun z => g z * w.1 (ph x) z, hg.mul (Ω_an w x), ?_⟩
    filter_upwards [e] with z hz; rw [← hz]; ring

/-- **Step 2**, the condition is sufficient. -/
theorem parts_suff [ConnectedSpace X] {b : X → ℂ → ℂ}
    (hb : ∀ x ∈ S, ∀ᶠ z in 𝓝[≠] (pt x), DifferentiableAt ℂ (b x) z)
    (orth : ∀ w : Ω X, ∑ x ∈ S, res (fun z => b x z * w.1 (ph x) z) (pt x) = 0) :
    ∃ f : X → ℂ, HoloOff S f ∧ ∀ x ∈ S, Reg (fun z => f ((ph x).1.symm z) - b x z) (pt x) := by
  classical
  borelize X
  obtain ⟨c⟩ := exists_cutoff X
  obtain ⟨D⟩ := exists_discs S hb
  let P := D.pieces D.holo
  obtain ⟨h, hh, eh⟩ := sufficient c P.one fun w => by
    have hw : ∀ x ∈ S, ∀ z ∈ ball (pt x) (2 * D.R x), z ≠ pt x →
        DifferentiableAt ℂ (fun z => b x z * w.1 (ph x) z) z := fun x hx z hz ne =>
      (D.holo x hx z hz ne).mul (((w.2.1 (ph x)) z (D.sub x hx hz)).differentiableAt
        ((ph x).1.open_target.mem_nhds (D.sub x hx hz)))
    rw [int_pieces c (D.pieces hw) (2 * I) fun e z hz => ?_,
      Finset.sum_congr rfl fun x hx => D.int_piece hw hx, ← Finset.mul_sum, orth]
    · ring
    · simp only [Form1.wedge, Pieces.one, form, mul_zero, zero_sub, Finset.sum_mul, Finset.mul_sum,
        mul_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases k : e.1.symm z ∈ (ph x).1.source
      · rw [lift_in k, lift_in k, w.2.2.1 e (ph x) z (mem_ov.2 ⟨hz, k⟩), sq_conj]
        simp only [P, Discs.pieces]; ring
      · rw [lift_out k, lift_out k]; ring
  -- `f₀ = ∑ χ_x r_x` in the charts
  let F : Chart X → ℂ → ℂ := fun e z =>
    ∑ x ∈ S, 1 * lift (ph x) (fun w => D.χ x w * b x w) e z
  let f : X → ℂ := fun y => F (ph y) (pt y) - h y
  have ef : ∀ e : Chart X, ∀ z ∈ e.1.target, f (e.1.symm z) = F e z - h (e.1.symm z) := by
    intro e z hz
    have hz' : z ∈ ov e (ph (e.1.symm z)) := mem_ov.2 ⟨hz, mem_chart_source ℂ _⟩
    simp only [f, F]; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [← lift_change hz']; rfl
  refine ⟨f, fun e z hz hS => ?_, fun x hx => ?_⟩
  · have l := fun x (hx : x ∈ S) => D.lift_prod D.holo hx hz hS
    have dF : HasFDerivAt (F e) (∑ x ∈ S, fderiv ℝ (lift (ph x) (fun w => D.χ x w * b x w) e) z) z := by
      simp only [F, one_mul]
      exact HasFDerivAt.fun_sum fun x hx => (l x hx).1.hasFDerivAt
    have dh := ((hh.at e hz).differentiableAt (by simp)).hasFDerivAt
    have n : f ∘ e.1.symm =ᶠ[𝓝 z] fun y => F e y - (h ∘ e.1.symm) y := by
      filter_upwards [e.1.open_target.mem_nhds hz] with y hy using ef e y hy
    have dd := (dF.sub dh).congr_of_eventuallyEq n
    refine (holo_iff dd.differentiableAt).2 ?_
    have k := eh e z hz
    simp only [Pieces.one] at k
    have k2 : dbar (F e) z = ∑ x ∈ S, dbar (lift (ph x) (fun w => D.χ x w * b x w) e) z := by
      rw [dbar, dF.fderiv]
      simp only [dbar, _root_.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [dbar, dd.fderiv]
    have k3 : dbar (F e) z = dbar (h ∘ e.1.symm) z := by
      rw [k, k2]; exact Finset.sum_congr rfl fun x hx => (l x hx).2
    rw [dbar, dbar, dF.fderiv] at k3
    simp only [_root_.sub_apply]
    linear_combination k3
  · refine ⟨fun z => -h ((ph x).1.symm z), AnalyticAt.neg ?_, ?_⟩
    · refine analyticAt_iff_eventually_differentiableAt.2 ?_
      have fl := (Filter.eventually_all_finset S).2 fun y hy =>
        (D.flat (u := b y) hy hx (pt_mem x) (pt_symm x)).eventually_nhds
      filter_upwards [fl, (ph x).1.open_target.mem_nhds (pt_mem x)] with z hz ht
      refine (holo_iff ((hh.at (ph x) ht).differentiableAt (by simp))).2 ?_
      rw [eh _ z ht]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [show lift (ph y) (P.q y) (ph x) z = 0 from (hz y hy).self_of_nhds, mul_zero]
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [D.sum_near (b := b) hx (k := fun _ _ => 1) fun _ _ => rfl,
        (ph x).1.open_target.mem_nhds (pt_mem x)] with z h1 hz
      rw [show f ((chartAt ℂ x).symm z) = _ from ef (ph x) z hz, ← h1]; simp only [F]; ring

/-- **Step 3**, the condition is sufficient. -/
theorem forms_suff [ConnectedSpace X] {a : X → ℂ → ℂ}
    (ha : ∀ x ∈ S, ∀ᶠ z in 𝓝[≠] (pt x), DifferentiableAt ℂ (a x) z)
    (sum0 : ∑ x ∈ S, res (a x) (pt x) = 0) :
    ∃ s, FormOff S s ∧ ∀ x ∈ S, Reg (fun z => s (ph x) z - a x z) (pt x) := by
  classical
  obtain ⟨c⟩ := exists_cutoff X
  obtain ⟨D⟩ := exists_discs S ha
  let P := D.pieces D.holo
  -- the form `4 ∑ (χ_x)_z̄ a_x dx ∧ dy`
  let ρ : Form2 X ℂ :=
    { den := fun e z => 4 * ∑ x ∈ S, ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) * lift (ph x) (P.q x) e z
      smooth := fun e => contDiffOn_const.mul (ContDiffOn.sum fun x hx => (P.two x hx).smooth e)
      change := fun e e' z hz => by
        rw [real_smul, mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← real_smul (x := ‖deriv (tr e e') z‖^2)]; exact (P.two x hx).change e e' z hz }
  have i0 : c.integral ρ = 0 := by
    rw [int_pieces c P 4 fun e z _ => rfl, Finset.sum_congr rfl fun x hx => D.int_piece D.holo hx,
      ← Finset.mul_sum, sum0]; ring
  obtain ⟨u, hu, eu⟩ := (Poisson.poisson c ρ).1.2 i0
  have du : ∀ e : Chart X, ∀ z ∈ e.1.target, dbar (dz (u ∘ e.1.symm)) z =
      ∑ x ∈ S, ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) * lift (ph x) (P.q x) e z := fun e z hz => by
    have := eu e z hz
    rw [(laplace_at (hu.at e hz)).2] at this
    exact mul_left_cancel₀ (by norm_num) this
  let U := fun x w => D.χ x w * a x w
  let F : Chart X → ℂ → ℂ := fun e z => ∑ x ∈ S, deriv (tr e (ph x)) z * lift (ph x) (U x) e z
  refine ⟨fun e z => F e z - dz (u ∘ e.1.symm) z, ⟨fun e e' z hz _ => ?_, fun e z hz hS => ?_⟩,
    fun x hx => ?_⟩
  · have h1 : dz (u ∘ e.1.symm) z = _ := (Form1.diff u hu).ca e e' z hz
    rw [h1, mul_sub]; congr 1
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lift_change hz]
    by_cases h : e.1.symm z ∈ (ph x).1.source
    · rw [tr_comp hz (mem_ov.2 ⟨(mem_ov.1 hz).1, h⟩)]; ring
    · rw [lift_out h]; simp
  · have l : ∀ x ∈ S, DifferentiableAt ℝ (fun z => deriv (tr e (ph x)) z * lift (ph x) (U x) e z) z ∧
        dbar (fun z => deriv (tr e (ph x)) z * lift (ph x) (U x) e z) z =
          ((‖deriv (tr e (ph x)) z‖^2 : ℝ) : ℂ) * lift (ph x) (P.q x) e z := fun x hx => by
      obtain ⟨l1, l2⟩ := D.lift_prod D.holo hx hz hS
      by_cases h : e.1.symm z ∈ (ph x).1.source
      · have dd : DifferentiableAt ℂ (deriv (tr e (ph x))) z :=
          (tr_analytic e (ph x) z (mem_ov.2 ⟨hz, h⟩)).deriv.differentiableAt
        have dr := dd.restrictScalars ℝ
        refine ⟨dr.mul l1, ?_⟩
        rw [dbar_mul dr l1, (holo_iff dr).1 dd, l2, sq_conj]
        simp only [P, Discs.pieces]; ring
      · have n : (fun z => deriv (tr e (ph x)) z * lift (ph x) (U x) e z) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [lift_away (u := U x) (D.lives hx fun w hw => by
            simp only [U, D.χ_out hx hw, zero_mul]) hz h] with y hy
          rw [hy, mul_zero]
        refine ⟨(differentiableAt_const (0:ℂ)).congr_of_eventuallyEq n, ?_⟩
        rw [dbar_eq n, lift_out h]; simp [dbar]
    have dF := HasFDerivAt.fun_sum fun x hx => (l x hx).1.hasFDerivAt
    have dh := ((smooth_dz (hu.at e hz)).differentiableAt (by simp)).hasFDerivAt
    have dd := dF.sub dh
    refine (holo_iff dd.differentiableAt).2 ?_
    have k3 : dbar (F e) z = dbar (dz (u ∘ e.1.symm)) z := by
      have e1 : fderiv ℝ (F e) z = _ := dF.fderiv
      rw [du e z hz, dbar, e1, ← Finset.sum_congr rfl fun x hx => (l x hx).2]
      simp only [dbar, _root_.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    have e2 : fderiv ℝ (fun z => F e z - dz (u ∘ e.1.symm) z) z =
        fderiv ℝ (F e) z - fderiv ℝ (dz (u ∘ e.1.symm)) z := by
      have e1 : fderiv ℝ (F e) z = _ := dF.fderiv
      rw [e1]; exact dd.fderiv
    have k4 : dbar (fun z => F e z - dz (u ∘ e.1.symm) z) z = 0 := by
      rw [dbar, dbar] at k3
      rw [dbar, e2]; simp only [_root_.sub_apply]; linear_combination k3
    exact k4
  · refine ⟨fun z => -dz (u ∘ (ph x).1.symm) z, AnalyticAt.neg ?_, ?_⟩
    · refine analyticAt_iff_eventually_differentiableAt.2 ?_
      have fl := (Filter.eventually_all_finset S).2 fun y hy =>
        (D.flat (u := a y) hy hx (pt_mem x) (pt_symm x)).eventually_nhds
      filter_upwards [fl, (ph x).1.open_target.mem_nhds (pt_mem x)] with z hz ht
      refine (holo_iff ((smooth_dz (hu.at (ph x) ht)).differentiableAt (by simp))).2 ?_
      rw [du _ z ht]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [show lift (ph y) (P.q y) (ph x) z = 0 from (hz y hy).self_of_nhds, mul_zero]
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [D.sum_near (b := a) hx (k := fun y => deriv (tr (ph x) (ph y)))
        fun z hz => tr_self hz] with z h1
      rw [← h1]; simp only [F, U]; ring

end Arche.Lessons.GeoRiemannRoch.PrincipalParts
