import Arche.Lessons.Astra.AnaEndsTwoEnds3.Green
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisTest

/-! # The hanging chain, eigenvectors and the null space -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Modes

open Set Filter Topology MeasureTheory Shared Kernel Green

open Arche.Lessons.HilbertSpaces.KernelOperator
open Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisTest
open scoped ComplexConjugate InnerProductSpace ContDiff

theorem inverse_left {f u v : Fn} (a : ℂ) (cf : ContinuousOn f K) (cu : ContinuousOn u K)
    (du : ∀ x ∈ J, HasDerivWithinAt u (v x / (x : ℂ)) J x)
    (dv : ∀ x ∈ J, HasDerivWithinAt v (-a * f x) J x)
    (top : u 1 = 0) : EqOn u (a • U f) J := by
  let d := u - a • U f
  let b := v - a • W f
  have cd : ContinuousOn d K := cu.sub (continuousOn_const.mul (contU (mem cf)))
  have s : Sol 0 d b := by
    intro x hx
    obtain ⟨p,q⟩ := inverse (mem cf) (cf.mono Ioc_subset_Icc_self) x hx
    constructor
    · convert (du x hx).sub (p.const_mul a) using 1
      simp only [b, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    convert (dv x hx).sub (q.const_mul a) using 1
    ring
  obtain ⟨c,hc⟩ := (classify s).1.mp (bounded cd)
  have hc0 := hc (show (1:ℝ) ∈ J from ⟨one_pos,le_rfl⟩)
  simp [d,top] at hc0
  intro x hx
  exact sub_eq_zero.mp (show d x = 0 by simpa [← hc0] using hc hx)

def mode (l : ℂ) : H := (mem (contY l).continuousOn).toLp (Y l)

lemma coeMode (l : ℂ) : mode l =ᵐ[μ] Y l := MemLp.coeFn_toLp _

lemma nzMode (l : ℂ) : mode l ≠ 0 := by
  intro h
  have e := (coeMode l).symm.trans ((Lp.ext_iff.mp h).trans (Lp.coeFn_zero ℂ 2 μ))
  have C := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one e
    (contY l).continuousOn continuousOn_const (show (0:ℝ) ∈ K from ⟨le_rfl, zero_le_one⟩)
  simp at C

lemma T_ae (g : H) : T g =ᵐ[μ] U g := op_apply sq_G.1 _

theorem mode_eig {l : ℂ} (h : B l = 0) : T (mode l) = l⁻¹ • mode l := by
  have nz : l ≠ 0 := fun e ↦ by simp [e] at h
  have eq := inverse_left (v := V l) l (contY l).continuousOn (contY l).continuousOn
    (fun x hx ↦ (solY l x hx).1) (fun x hx ↦ (solY l x hx).2) (by rwa [Y1])
  apply Lp.ext
  filter_upwards [T_ae (mode l), Lp.coeFn_smul l⁻¹ (mode l), coeMode l,aeJ] with x a b c hx
  rw [a,b,Pi.smul_apply,c, U_congr (coeMode l),eq hx,Pi.smul_apply,inv_smul_smul₀ nz]

theorem eigen {z : ℂ} {g : H} (nz : z ≠ 0) (ng : g ≠ 0) (eig : T g = z • g) :
    B z⁻¹ = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ g = c • mode z⁻¹ := by
  let u := z⁻¹ • U g
  let v := z⁻¹ • W u
  have cu : ContinuousOn u K := continuousOn_const.mul (contU (Lp.memLp g))
  have e : u =ᵐ[μ] g := by
    filter_upwards [T_ae g, Lp.ext_iff.mp eig,Lp.coeFn_smul z g] with x a b c
    simp only [u,Pi.smul_apply,← a,b,c,inv_smul_smul₀ nz]
  have s : Sol z⁻¹ u v := by
    intro x hx
    obtain ⟨p,q⟩ := inverse (mem cu) (cu.mono Ioc_subset_Icc_self) x hx
    rw [U_congr e] at p
    constructor
    · convert p.const_mul z⁻¹ using 1
      simp [v, mul_div_assoc]
    convert q.const_mul z⁻¹ using 1
    ring
  obtain ⟨c,hc⟩ := (classify s).1.mp (bounded cu)
  have E : g = c • mode z⁻¹ := by
    apply Lp.ext
    filter_upwards [e,aeJ,Lp.coeFn_smul c (mode z⁻¹),coeMode z⁻¹] with x a hx b d
    rw [← a,hc hx, b,Pi.smul_apply,Pi.smul_apply,d]
  have n : c ≠ 0 := fun h ↦ ng (by simpa [h] using E)
  refine ⟨?_, c,n,E⟩
  have top := hc (show (1:ℝ) ∈ J from ⟨one_pos,le_rfl⟩)
  simpa [u,n] using top.symm

theorem eigen_iff {z : ℂ} (nz : z ≠ 0) (g : H) :
    (g ≠ 0 ∧ T g = z • g) ↔
    B z⁻¹ = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ g = c • mode z⁻¹ := by
  refine ⟨fun h ↦ eigen nz h.1 h.2,?_⟩
  rintro ⟨b,c,hc,rfl⟩
  refine ⟨smul_ne_zero hc (nzMode _),?_⟩
  rw [map_smul,mode_eig b,inv_inv,smul_comm]


lemma test {φ : ℝ → ℝ} (h : ContDiff ℝ 2 φ) (hb : φ 1 = 0) :
    ∃ f : H, T f =ᵐ[μ] fun x ↦ (φ x : ℂ) := by
  let v (x : ℝ) := x * deriv φ x
  let f (x : ℝ) : ℂ := ↑(-(deriv φ x + x * deriv (deriv φ) x))
  have h' : ContDiff ℝ 1 (deriv φ) := h.deriv'
  have cf : Continuous f := Complex.continuous_ofReal.comp
    (h'.continuous.add (continuous_id'.mul (h'.continuous_deriv le_rfl))).neg
  have d := h.differentiable (by norm_num)
  have d' := h'.differentiable (by norm_num)
  have e : EqOn (fun x ↦ (φ x : ℂ)) ((1:ℂ) • U f) J := by
    refine inverse_left (v := fun x ↦ (v x : ℂ)) 1 cf.continuousOn
      (Complex.continuous_ofReal.comp h.continuous).continuousOn ?_ ?_ (by simp [hb])
    · intro x hx
      simp only [v,Complex.ofReal_mul,mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.mpr hx.1.ne')]
      exact (d x).hasDerivAt.ofReal_comp.hasDerivWithinAt
    intro x _
    convert ((hasDerivAt_id' x).mul (d' x).hasDerivAt).ofReal_comp.hasDerivWithinAt using 1
    simp [f]
  rw [one_smul] at e
  have m := mem cf.continuousOn
  refine ⟨m.toLp f,(T_ae _).trans ?_⟩
  rw [U_congr m.coeFn_toLp]
  exact aeJ.mono fun _ hx ↦ (e hx).symm

theorem no_kernel (g : H) (h : T g = 0) : g = 0 := by
  have i : IntegrableOn g K := (Lp.memLp g).integrable (by norm_num)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  refine differentiate zero_lt_one i fun c d ac cd db ↦ intervals i ac cd db fun n ↦ ?_
  have hb : cutoff c d n 1 = 0 := outside _ _ _ _ (fun hx ↦ db.not_ge hx.2.le)
  obtain ⟨f,ef⟩ := test (smooth c d n) hb
  have a : ⟪T f,g⟫_ℂ = 0 := by rw [← symmT,h,inner_zero_right]
  rw [L2.inner_def] at a
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans (integral_congr_ae ?_) a
  filter_upwards [ef] with t et
  simp [RCLike.inner_apply,et]

theorem infinite_H : ¬FiniteDimensional ℂ H := by
  intro finite
  have inj : Function.Injective T.toLinearMap :=
    (injective_iff_map_eq_zero _).mpr no_kernel
  have onto := LinearMap.injective_iff_surjective.mp inj
  have m : MemLp (fun _ ↦ (1:ℂ)) 2 μ := memLp_const _
  obtain ⟨g,eg⟩ := onto (m.toLp _)
  have e := (T_ae g).symm.trans ((Lp.ext_iff.mp eg).trans m.coeFn_toLp)
  have b := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one e
    (contU (Lp.memLp g)) continuousOn_const (show (1:ℝ) ∈ K from ⟨zero_le_one,le_rfl⟩)
  simp at b

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Modes
