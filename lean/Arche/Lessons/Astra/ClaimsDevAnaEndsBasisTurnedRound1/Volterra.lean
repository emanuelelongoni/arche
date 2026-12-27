import Arche.Lessons.HilbertSpaces.Volterra
import Arche.Lessons.FredholmOperators.HilbertSchmidt
open Set Filter Topology MeasureTheory
open Arche.Lessons.HilbertSpaces.Volterra
open Arche.Lessons.FredholmOperators.HilbertSchmidt

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Volterra

abbrev I := Icc (0:ℝ) 1
def prim (f : ℝ → ℂ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
def ans (f : ℝ → ℂ) (x : ℝ) := -(∫ t in Icc 0 x, ((x-t:ℝ):ℂ) * f t)

lemma twice (f : ℝ → ℂ) (hi : IntegrableOn f I) {x : ℝ} (hx : x ∈ I) :
    ans f x = -prim (prim f) x := by
  have e := recurrence 0 hx (hi.mono_set (Icc_subset_Icc_right hx.2))
  simp [K] at e
  unfold ans prim
  rw [intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc]
  congr 1
  push_cast
  rw [← e]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp only
  rw [intervalIntegral.integral_of_le hy.1,integral_Icc_eq_integral_Ioc]

def Sol (f u v : ℝ → ℂ) := u 0 = 0 ∧ v 0 = 0 ∧
  ∀ x ∈ I, HasDerivWithinAt u (v x) I x ∧ HasDerivWithinAt v (-f x) I x

lemma unique (z : ℂ) (f u v w r : ℝ → ℂ)
    (hu : Sol (fun x => z*u x + f x) u v) (hw : Sol (fun x => z*w x + f x) w r) :
    EqOn u w I := by
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-z) • ContinuousLinearMap.fst ℂ ℂ ℂ)
  let field := fun (t : ℝ) (p : ℂ × ℂ) => (p.2,-(z*p.1 + f t))
  have lip (t : ℝ) : LipschitzOnWith ‖L‖₊ (field t) univ := by
    have eq : field t = fun p => L p + (0,-f t) := by
      funext p; ext1 <;> simp [field,L]; ring
    rw [eq]
    intro x _ y _; simp only [edist_add_right]; exact L.lipschitzWith x y
  have pair (u v : ℝ → ℂ) (s : Sol (fun x => z*u x + f x) u v) (t) (ht : t ∈ I) :
      HasDerivWithinAt (fun t => (u t,v t)) (field t (u t,v t)) I t :=
    (s.2.2 t ht).1.prodMk (s.2.2 t ht).2
  have e := ODE_solution_unique_of_mem_Icc_right (v := field) (s := fun _ => univ)
    (f := fun t => (u t,v t)) (g := fun t => (w t,r t))
    (fun t _ => lip t) (fun t ht => (pair _ _ hu t ht).continuousWithinAt)
    (fun t ht => (pair _ _ hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
    (fun t ht => (pair _ _ hw t ht).continuousWithinAt)
    (fun t ht => (pair _ _ hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
    (by simp [hu.1,hu.2.1,hw.1,hw.2.1])
  exact fun x hx => congrArg Prod.fst (e hx)

lemma dprim {f : ℝ → ℂ} (c : ContinuousOn f I) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (prim f) (f x) I x := by
  have : Fact (x ∈ Icc (0:ℝ) 1) := ⟨hx⟩
  have i : IntervalIntegrable f volume 0 x :=
    (c.mono (show uIcc 0 x ⊆ I by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right i
    (c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (c x hx)

lemma solves {f : ℝ → ℂ} (c : ContinuousOn f I) : Sol f (ans f) (-prim f) := by
  have cp : ContinuousOn (prim f) I := fun t ht => (dprim c t ht).continuousWithinAt
  have eq {x : ℝ} (hx : x ∈ I) := twice f c.integrableOn_Icc hx
  refine ⟨by rw [eq (left_mem_Icc.mpr zero_le_one)]; simp [prim],by simp [prim],fun x hx => ?_⟩
  exact ⟨(dprim cp x hx).neg.congr (fun _ hy => eq hy) (eq hx), (dprim c x hx).neg⟩

lemma existsJ : ∃ J : E →L[ℂ] E, IsCompactOperator J ∧ ∀ f : E, ∀ᵐ x ∂m, J f x = ∫ t in Icc 0 x, f t := by
  let k := fun p : ℝ × ℝ => if p.2 ≤ p.1 then (1:ℂ) else 0
  have hk : MemLp k 2 (m.prod m) := by
    apply MemLp.of_bound ((measurable_const.ite (measurableSet_le measurable_snd measurable_fst) measurable_const).aestronglyMeasurable) 1
    exact ae_of_all _ fun z => by split <;> simp
  obtain ⟨J,⟨app,hs,_⟩,_⟩ := partC (hk.toLp k)
  refine ⟨J,hs.isCompact,fun f => ?_⟩
  filter_upwards [app f, Measure.ae_ae_of_ae_prod hk.coeFn_toLp, ae_restrict_mem (μ := volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x ax eq hx
  rw [ax]
  calc
    _ = ∫ t in Icc (0:ℝ) 1, (Iic x).indicator (fun t => f t) t := by
      apply integral_congr_ae
      filter_upwards [eq] with t et
      by_cases h : t ≤ x <;> simp [et,k,h,Set.indicator]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic, show Icc (0:ℝ) 1 ∩ Iic x = Icc 0 x by ext t; simp; grind]

theorem certificate :
    (∀ (z : ℂ) (u v : ℝ → ℂ), Sol (fun x => z*u x) u v → EqOn u 0 I) ∧
    (∀ f : ℝ → ℂ, ContinuousOn f I → Sol f (ans f) (-prim f) ∧
      ∀ u v, Sol f u v → EqOn u (ans f) I) ∧
    (∃ T : E →L[ℂ] E, (∀ f : E, T f =ᵐ[m] ans f) ∧ IsCompactOperator T ∧
      ∀ z : ℂ, ∀ f : E, T f = z • f → f = 0) := by
  refine ⟨fun z u v s => ?_,fun f c => ⟨solves c, fun u v h => ?_⟩,?_⟩
  · apply unique z 0 u v 0 0 (by simpa using s)
    simp [Sol]
    exact fun x _ _ => hasDerivWithinAt_const x I (0:ℂ)
  · exact unique 0 f u v (ans f) (-prim f) (by simpa using h) (by simpa using solves c)
  obtain ⟨J,hs,hv⟩ := existsJ
  have hp (f : E) : J f =ᵐ[m] prim f := by
    filter_upwards [hv f, ae_restrict_mem (μ := volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x eq hx
    rw [eq,prim, intervalIntegral.integral_of_le hx.1,integral_Icc_eq_integral_Ioc]
  have int (f:E) : IntegrableOn (fun t => f t) I := (Lp.memLp f).integrable (by norm_num)
  have inj (f:E) (z : J f = 0) : f = 0 := by
    have i : IntervalIntegrable (fun t => f t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (int f)
    have cp : ContinuousOn (prim f) I := by
      unfold prim
      simpa only [I,uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
    have zh : prim f =ᵐ[m] fun _ => 0 := by
      have eq := hp f
      rw [z] at eq
      exact eq.symm.trans (Lp.coeFn_zero ℂ 2 m)
    have eq := Measure.eqOn_of_ae_eq (μ := volume) (s:=I) zh cp continuousOn_const (by simp [I,closure_Ioo])
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 m).symm
    change (fun t => f t) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun _ => 0
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae i.ae_hasDerivAt_integral] with x hx hd
    have d : HasDerivAt (prim f) (f x) x := hd (by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self hx) 0 left_mem_uIcc
    have d0 : HasDerivAt (fun _ : ℝ => (0:ℂ)) (f x) x := by
      apply d.congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht using (eq ht).symm
    exact d0.unique (hasDerivAt_const x (0:ℂ))
  refine ⟨-(J.comp J),fun f => ?_,?_,fun z f he => ?_⟩
  · filter_upwards [Lp.coeFn_neg (J (J f)), hp (J f), ae_restrict_mem (μ := volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hn eq hx
    change (-(J (J f))) x = _
    rw [hn, Pi.neg_apply,eq,twice f (int f) hx]
    congr 1
    unfold prim
    rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)) (hp f))
  · exact (hs.clm_comp J).neg
  · have no (w : ℂ) (g : E) (e : J g = w • g) : g = 0 := by
      by_contra ne
      have ev : Module.End.HasEigenvalue (J : Module.End ℂ E) w :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr e, ne⟩
      have ez := ev.mem_spectrum
      rw [← ContinuousLinearMap.spectrum_eq, Arche.Lessons.HilbertSpaces.Volterra.singleton J hv, Set.mem_singleton_iff] at ez
      subst w
      exact ne (inj g (by simpa using e))
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (show 0<(2:ℕ) by decide)
    have eq : J (J f) = r • r • f := by
      rw [← mul_smul,← sq,hr,neg_smul]
      exact neg_eq_iff_eq_neg.mp he
    have v : J f + r • f = 0 := no r _ (by rw [map_add,map_smul,eq,smul_add,add_comm])
    exact no (-r) f (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left v)

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Volterra
