import Arche.Lessons.Astra.AnaEndsTwoEnds3.Kernel

/-! # The hanging chain, factorization of the Green operator -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Factor

open Set Filter Topology MeasureTheory Shared Kernel

open Arche.Lessons.HilbertSpaces.KernelOperator Arche.Lessons.FredholmOperators.HilbertSchmidt
open scoped ComplexConjugate InnerProductSpace Real

local postfix:max "⋆" => ContinuousLinearMap.adjoint

lemma tailInt {x : ℝ} (hx : x ∈ J) (f : Fn) :
    (∫ t, (Ioi x).indicator f t ∂μ) = ∫ t in x..1, f t := by
  have e : Ioi x ∩ K = Ioc x 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, K, mem_Icc, mem_Ioc]
    exact ⟨fun a ↦ ⟨a.1,a.2.2⟩,fun a ↦ ⟨a.1,(hx.1.trans a.1).le,a.2⟩⟩
  rw [MeasureTheory.integral_indicator measurableSet_Ioi, μ, Measure.restrict_restrict
    measurableSet_Ioi, e, intervalIntegral.integral_of_le hx.2]

lemma rawA {x : ℝ} (hx : x ∈ J) (f : Fn) :
    value μ k f x = ∫ t in x..1, f t / (√t : ℂ) := by
  rw [← tailInt hx]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    by_cases h : x < t <;> simp [indicator, k, h, div_eq_mul_inv, mul_comm])

lemma kernel_identity {x s : ℝ} (hx : x ∈ J) (hs : s ∈ J) :
    (∫ t, k (x,t) * k (s,t) ∂μ) = G (x,s) := by
  have h : max x s ∈ J := ⟨hx.1.trans_le (le_max_left _ _), max_le hx.2 hs.2⟩
  have h0 : (0:ℝ) ∉ uIcc (max x s) 1 := by
    rw [uIcc_of_le h.2]
    exact fun a ↦ h.1.not_ge a.1
  have eq (t : ℝ) : k (x,t) * k (s,t) =
      (Ioi (max x s)).indicator (fun z : ℝ ↦ (↑(z⁻¹) : ℂ)) t := by
    by_cases hx' : x < t
    · by_cases hs' : s < t
      · simp only [k, hx', hs', ite_true, indicator_of_mem
          (show t ∈ Ioi (max x s) from max_lt hx' hs'), ← Complex.ofReal_pow,
          ← sq, inv_pow, Real.sq_sqrt (hx.1.trans hx').le]
      simp [k,indicator,max_lt_iff,hx',hs']
    simp [k,indicator,max_lt_iff,hx']
  simp_rw [eq]
  rw [tailInt h, intervalIntegral.integral_ofReal, integral_inv h0]
  simp [G,Real.log_inv]


lemma real_k (p : ℝ × ℝ) : conj (k p) = k p := by
  by_cases h : p.1 < p.2 <;> simp [k,h]

lemma mt : MemLp (k ∘ Prod.swap) 2 (μ.prod μ) :=
  sq_k.1.comp_measurePreserving Measure.measurePreserving_swap

lemma adj : A⋆ = op (k ∘ Prod.swap) mt := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, A, double sq_k.1, double mt,
    integral_integral_swap (f := fun s t ↦ k (s,t) * (conj (f s) * g t))
      (integrableSquare sq_k.1 (Lp.memLp g) (Lp.memLp f)), ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp [map_mul, real_k, mul_comm]

lemma fubini {f : Fn} (hf : MemLp f 2 μ) {x : ℝ} (hx : x ∈ J)
    (r : MemLp (fun t ↦ k (x,t)) 2 μ) :
    value μ k (value μ (k ∘ Prod.swap) f) x = value μ G f x := by
  let b := fun t s ↦ k (s,t) * (k (x,t) * f s)
  have i : Integrable (Function.uncurry b) (μ.prod μ) := by
    refine (integrableSquare mt hf r).congr (ae_of_all _ fun p ↦ ?_)
    simp [b,Function.uncurry,real_k,Prod.swap]
  calc
    _ = ∫ t, ∫ s, b t s ∂μ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [value]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [b,mul_left_comm])
    _ = ∫ s, ∫ t, b t s ∂μ ∂μ := integral_integral_swap i
    _ = _ := by
      refine integral_congr_ae (aeJ.mono fun s hs ↦ ?_)
      dsimp only
      rw [← kernel_identity hx hs, ← MeasureTheory.integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by unfold b; ring)

theorem factor : T = A.comp A⋆ := by
  rw [adj]
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  change T f =ᵐ[μ] A (op _ mt f)
  refine (op_apply sq_G.1 f).trans (EventuallyEq.trans ?_ (op_apply sq_k.1 _).symm)
  filter_upwards [aeJ, sections sq_k.1] with x hx r
  refine (fubini (Lp.memLp f) hx r).symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [op_apply mt f] with s h
  rw [h]

theorem trace {ι : Type*} (e : HilbertBasis ι ℂ H) (r : ι → ℝ)
    (eig : ∀ i, T (e i) = (r i : ℂ) • e i) :
    HasSum r 1 ∧ HasSum (fun i ↦ r i ^ 2) (1/2) := by
  have ha := (hs sq_k.1).1.adjoint.hasSum e
  have ht := (hs sq_G.1).1.hasSum e
  change HasSum (fun i ↦ ‖A⋆ (e i)‖^2) (hsNorm A⋆ ^ 2) at ha
  change HasSum (fun i ↦ ‖T (e i)‖^2) (hsNorm T ^ 2) at ht
  rw [hsNorm_adjoint, show hsNorm A ^ 2 = 1 from (hs sq_k.1).2.trans sq_k.2] at ha
  rw [show hsNorm T ^ 2 = 1/2 from (hs sq_G.1).2.trans sq_G.2] at ht
  constructor
  · refine ha.congr_fun fun i ↦ ?_
    have h : ⟪A⋆ (e i), A⋆ (e i)⟫_ℂ = ⟪e i,T (e i)⟫_ℂ := by
      rw [factor,ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [eig, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one] at h
    simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using h.symm
  refine ht.congr_fun fun i ↦ ?_
  simp only [eig, norm_smul,e.orthonormal.norm_eq_one, Complex.norm_real,Real.norm_eq_abs,
    mul_one,sq_abs]

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Factor
