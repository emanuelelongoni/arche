import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisShift
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisKernel
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisTest
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisOp
open Set MeasureTheory Shared OneEnd Sturm BasisData
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}
open BasisShift BasisKernel
variable {G : ℝ → ℝ → ℝ}
def k (G : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  root w x.1 * (G x.1 x.2 : ℂ) * root w x.2

lemma ck (cw : ContinuousOn w P.I) (a : Inverse P q l r G) :
    ContinuousOn (k G w) (P.I ×ˢ P.I) :=
  (((cr cw).comp continuous_fst.continuousOn (fun _ (hx : _ ∈ P.I ×ˢ P.I) => hx.1)).mul
    (Complex.continuous_ofReal.comp_continuousOn a.cont)).mul
    ((cr cw).comp continuous_snd.continuousOn (fun _ (hx : _ ∈ P.I ×ˢ P.I) => hx.2))

lemma sym (cw : ContinuousOn w P.I) (a : Inverse P q l r G) :
    (T (ck cw a)).toLinearMap.IsSymmetric := by
  apply symmetric
  intro x hx s hs
  simp only [k,root,map_mul,Complex.conj_ofReal,a.sym s x]
  ring

lemma member {f : F} (cf : ContinuousOn f P.I) : MemLp f 2 (μ P.a P.b) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  refine MemLp.of_bound (C := M) (cf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hM x hx

def cls {f : F} (cf : ContinuousOn f P.I) : H P.a P.b := (member cf).toLp f

lemma repr {f : F} (cf : ContinuousOn f P.I) :
    cls cf =ᵐ[μ P.a P.b] f := (member cf).coeFn_toLp

lemma solve (cw : ContinuousOn w P.I) (a : Inverse P q l r G)
    (g : H P.a P.b) {f : F} (cf : ContinuousOn f P.I) (ef : g =ᵐ[μ P.a P.b] f) :
    ∃ u v, Adm P (cx q) l r (root w * f) u v ∧
      T (ck cw a) g =ᵐ[μ P.a P.b] (root w * u) := by
  obtain ⟨v,h⟩ := a.solve _ ((cr cw).mul cf)
  refine ⟨_,v,h,((smoothing (ck cw a) P.lt g).2.trans ?_)⟩
  apply Eventually.of_forall
  intro x
  simp only [Pi.mul_apply,← integral_const_mul,
    intervalIntegral.integral_of_le P.lt.le,← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ef] with s hs
  simp only [k,hs,mul_assoc]

def wave (d : Data P q w l r Λ U V) (n : ℕ) : H P.a P.b :=
  cls ((cr d.cw).mul (cc (d.cu n)))

lemma wave_ae (d : Data P q w l r Λ U V) (n : ℕ) :
    wave d n =ᵐ[μ P.a P.b] (root w * cx (U n)) := repr _

lemma orth (d : Data P q w l r Λ U V) : Orthonormal ℂ (wave d) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def,← Complex.ofReal_one,← Complex.ofReal_zero,← apply_ite Complex.ofReal,
    ← d.orth,intervalIntegral.integral_of_le P.lt.le,← integral_Icc_eq_integral_Ioc,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [wave_ae d i,wave_ae d j,ae_restrict_mem measurableSet_Icc] with t hi hj ht
  simp only [hi,hj,Pi.mul_apply, RCLike.inner_apply,cx,root,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul]
  have sq := rsq d.pw ht
  unfold root cx at sq
  linear_combination (U i t : ℂ) * U j t * sq

lemma force {f g u v : F} (h : Adm P (cx q) l r f u v) (e : EqOn f g P.I) :
    Adm P (cx q) l r g u v := by
  refine ⟨?_,h.2⟩
  intro x hx
  rw [← e hx]
  exact h.1 x hx

lemma inject (d : Data P q w l r Λ U V) (a : Inverse P q l r G)
    (g : H P.a P.b) (e : T (ck d.cw a) g = 0) : g = 0 := by
  apply BasisTest.total d.cq d.cw d.pw l r
  intro f u v cf h
  have cn : ContinuousOn (f / root w) P.I :=
    cf.div (cr d.cw) (fun x hx => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (d.pw x hx)).ne')
  obtain ⟨y,z,adm,eq⟩ := solve d.cw a (cls cn) cn (repr cn)
  have same : EqOn y u P.I := by
    refine Green.unique a.reg (h := z) ?_ h
    apply force adm
    intro x hx
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (d.pw x hx)).ne')
  have H0 := sym d.cw a (cls cn) g
  change ⟪T (ck d.cw a) (cls cn),g⟫_ℂ = ⟪cls cn,T (ck d.cw a) g⟫_ℂ at H0
  rw [e,inner_zero_right,L2.inner_def] at H0
  rw [intervalIntegral.integral_of_le P.lt.le,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans (integral_congr_ae ?_) H0
  filter_upwards [eq,ae_restrict_mem measurableSet_Icc] with x ex hx
  simp only [RCLike.inner_apply,ex,Pi.mul_apply,same hx,root,map_mul,Complex.conj_ofReal,mul_assoc]

lemma eigen (d : Data P q w l r Λ U V) (a : Inverse P q l r G)
    (g : H P.a P.b) (ng : g ≠ 0) (L : ℂ) (ne : L ≠ 0)
    (e : T (ck d.cw a) g = L • g) : ∃ n, ∃ c : ℂ, g = c • wave d n := by
  let Fg := fun x => ∫ s in P.a..P.b, k G w (x,s)*g s
  obtain ⟨ct,et⟩ := smoothing (ck d.cw a) P.lt g
  let f : F := L⁻¹ • Fg
  have cf : ContinuousOn f P.I := continuousOn_const.smul ct
  have ef : g =ᵐ[μ P.a P.b] f := by
    rw [e] at et
    filter_upwards [et,Lp.coeFn_smul L g] with x ex ex'
    change _ = L⁻¹ * Fg x
    change _ = Fg x at ex
    rw [← ex,ex',Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ ne]
  obtain ⟨u,v,h,eq⟩ := solve d.cw a g cf ef
  have rel : EqOn f (L⁻¹ • (root w * u)) P.I := by
    apply Measure.eqOn_Icc_of_ae_eq volume P.lt.ne _
      cf (continuousOn_const.smul ((cr d.cw).mul h.1.cu))
    filter_upwards [et,eq] with x hx hx' using congrArg (L⁻¹ * ·) (hx.symm.trans hx')
  have E : Eigen P q w l r L⁻¹ u v := by
    constructor
    · apply force h
      intro x hx
      simp only [Pi.mul_apply,rel hx,Pi.smul_apply,smul_eq_mul,← rsq d.pw hx]
      ring
    · intro hu
      apply ng
      apply Lp.ext
      filter_upwards [ef,Lp.coeFn_zero ℂ 2 (μ P.a P.b),ae_restrict_mem measurableSet_Icc] with x hx hz hi
      exact (show g x = (0 : F) x by simp [hx,rel hi,hu hi]).trans hz.symm
  obtain ⟨n,c,hc⟩ := simple d E
  refine ⟨n,L⁻¹*c,Lp.ext ?_⟩
  filter_upwards [ef,Lp.coeFn_smul (L⁻¹*c) (wave d n),wave_ae d n,ae_restrict_mem measurableSet_Icc]
    with x hx hz hw hi
  simp only [hx,hz,rel hi,Pi.smul_apply,smul_eq_mul,hw,Pi.mul_apply,hc hi]
  ring

theorem basis (d : Data P q w l r Λ U V) (a : Inverse P q l r G) :
    ∃ B : HilbertBasis ℕ ℂ (H P.a P.b),
      ∀ n, B n =ᵐ[μ P.a P.b] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ) := by
  let S := Submodule.span ℂ (range (wave d))
  have total : Sᗮ = ⊥ := by
    apply le_bot_iff.mp
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (compact (ck d.cw a)) (sym d.cw a)]
    apply Submodule.orthogonal_le
    apply iSup_le
    intro L g hg
    have h : T (ck d.cw a) g = L • g := Module.End.mem_eigenspace_iff.mp hg
    by_cases ng : g = 0
    · rw [ng]; exact S.zero_mem
    by_cases ne : L = 0
    · rw [ne,zero_smul] at h
      exact (ng (inject d a g h)).elim
    obtain ⟨n,c,rfl⟩ := eigen d a g ng L ne h
    exact S.smul_mem c (Submodule.subset_span (mem_range_self n))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (orth d) total,fun n => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  filter_upwards [wave_ae d n] with x hx
  simp [hx,root,cx]
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisOp
