import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.TestSpace

/-! Step 5. The Dirichlet estimate and completion in the Hessian norm. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Approximation

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared TestSpace
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane}

lemma square_norm {A : L U} {a : Scalar} (h : A =ᵐ[volume.restrict U] a) :
    (∫ x in U, a x ^ 2) = ‖A‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq A, inner_ae h h, sq]

lemma int_sq {a : Scalar} (ha : MemLp a 2 (volume.restrict U)) :
    Integrable (fun x => a x ^ 2) (volume.restrict U) := by
  simpa only [sq] using integrable_prod ha ha

lemma energy_iff {a b c f : Scalar} {A B C F : L U}
    (ha : A =ᵐ[volume.restrict U] a) (hb : B =ᵐ[volume.restrict U] b)
    (hc : C =ᵐ[volume.restrict U] c) (hf : F =ᵐ[volume.restrict U] f) :
    ((∫ x in U, a x ^ 2 + 2 * b x ^ 2 + c x ^ 2) = ∫ x in U, f x ^ 2) ↔
    ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 + ‖C‖ ^ 2 = ‖F‖ ^ 2 := by
  have i := int_sq ((Lp.memLp A).ae_eq ha)
  have j := (int_sq ((Lp.memLp B).ae_eq hb)).const_mul (2 : ℝ)
  have ij : Integrable (fun x => a x ^ 2 + 2 * b x ^ 2) (volume.restrict U) := i.add j
  rw [integral_add ij (int_sq ((Lp.memLp C).ae_eq hc)), integral_add i j,
    integral_const_mul, square_norm ha, square_norm hb, square_norm hc, square_norm hf]

structure Result (F : L U) (v : G U) (a b c : L U) : Prop where
  xx : Entry v 0 0 a
  xy : Entry v 0 1 b
  yx : Entry v 1 0 b
  yy : Entry v 1 1 c
  energy : ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2 = ‖F‖ ^ 2

lemma regular_iff {f : Scalar} {g : Vector} {F : L U} {v : G U}
    (hf : F =ᵐ[volume.restrict U] f) (hg : v =ᵐ[volume.restrict U] g) :
    Regular U f g ↔ ∃ a b c, Result F v a b c := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,e,f',i,j,k⟩
    exact ⟨ha.toLp _, hb.toLp _, hc.toLp _, (entry_iff hg ha.coeFn_toLp).mpr e,
      (entry_iff hg hb.coeFn_toLp).mpr f', (entry_iff hg hb.coeFn_toLp).mpr i,
      (entry_iff hg hc.coeFn_toLp).mpr j,
      (energy_iff ha.coeFn_toLp hb.coeFn_toLp hc.coeFn_toLp hf).mp k⟩
  · rintro ⟨a,b,c,r⟩
    exact ⟨a,b,c,Lp.memLp a,Lp.memLp b,Lp.memLp c,
      (entry_iff hg .rfl).mp r.xx, (entry_iff hg .rfl).mp r.xy,
      (entry_iff hg .rfl).mp r.yx, (entry_iff hg .rfl).mp r.yy,
      (energy_iff .rfl .rfl .rfl hf).mpr r.energy⟩

variable (bU : Bornology.IsBounded U)

def gradSol (F : L U) : G U := (sol bU F).1.snd

lemma grad_sub (F H : L U) : gradSol bU F - gradSol bU H = gradSol bU (F - H) := by
  have this : sol bU F - sol bU H = sol bU (F - H) := sol_unique bU fun v => by
    rw [map_sub, LinearMap.sub_apply, sol_spec, sol_spec, inner_sub_left]
  exact congrArg (fun z : H0 U => z.1.snd) this

lemma grad_solution {f u : Scalar} {g : Vector} {F : L U}
    (a : F =ᵐ[volume.restrict U] f) (h : HasGrad0 U 2 u g) (e : WeakEq U f g) :
    gradSol bU F =ᵐ[volume.restrict U] g := by
  have eq : cls h = sol bU F := by
    apply sol_unique
    intro v
    exact (inner_ae' h.grad_mem.coeFn_toLp .rfl).trans
      ((e _ _ (mem_H0.mp v.2)).trans (inner_ae a .rfl).symm)
  unfold gradSol
  rw [← eq]
  exact h.grad_mem.coeFn_toLp

lemma grad_limit {f : ℕ → L U} {F : L U} (h : Tendsto f atTop (𝓝 F)) :
    Tendsto (fun n => gradSol bU (f n)) atTop (𝓝 (gradSol bU F)) := by
  obtain ⟨_, d, d0, hs⟩ := exists_strip bU
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun n => d * ‖f n - F‖) atTop (𝓝 0) := by
    simpa using ((h.sub_const F).norm.const_mul d)
  apply squeeze_zero (fun _ => norm_nonneg _) _ lim
  intro n
  rw [grad_sub]
  exact (sol_bound bU d0 hs (f n - F)).1

lemma test_result (hs : SmoothCase U) {F : L U} (m : F ∈ smoothLoads U) :
    ∃ a b c, Result F (gradSol bU F) a b c := by
  obtain ⟨f, hf, a⟩ := m
  have h := mem_H0.mp (sol bU F).2
  apply (regular_iff a (EventuallyEq.refl _ (gradSol bU F))).mp
  apply hs _ _ _ hf h
  intro v k hv
  exact (inner_ae' .rfl hv.grad_mem.coeFn_toLp).symm.trans
    ((sol_spec bU F (cls hv)).trans (inner_ae a hv.fun_mem.coeFn_toLp))


/-- Apply the smooth identity to the *difference* of two loads, identifying
the three output entries by distributional uniqueness. -/
lemma diff_norm (o : IsOpen U) (hs : SmoothCase U) {F H a b c a' b' c' : L U}
    (m : F ∈ smoothLoads U) (m' : H ∈ smoothLoads U)
    (r : Result F (gradSol bU F) a b c) (r' : Result H (gradSol bU H) a' b' c') :
    ‖a - a'‖ ^ 2 + 2 * ‖b - b'‖ ^ 2 + ‖c - c'‖ ^ 2 = ‖F - H‖ ^ 2 := by
  obtain ⟨A,B,C,s⟩ := test_result bU hs ((smoothLoads U).sub_mem m m')
  rw [← grad_sub] at s
  rw [Entry.unique o (r.xx.sub r'.xx) s.xx, Entry.unique o (r.xy.sub r'.xy) s.xy,
    Entry.unique o (r.yy.sub r'.yy) s.yy]
  exact s.energy

lemma entry_limit {f a : ℕ → L U} (hf : CauchySeq f)
    (h : ∀ i j, ‖a i - a j‖ ^ 2 ≤ ‖f i - f j‖ ^ 2) :
    ∃ A, Tendsto a atTop (𝓝 A) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε e => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε e
  refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ (hN i hi j hj)⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact le_of_sq_le_sq (h i j) (norm_nonneg _)

include bU in
/-- Step 5, with no regularity assumption on the new load. -/
theorem all_loads (o : IsOpen U) (hs : SmoothCase U)
    {F u : Scalar} {g : Vector} (hF : MemLp F 2 (volume.restrict U))
    (hu : HasGrad0 U 2 u g) (e : WeakEq U F g) : Regular U F g := by
  obtain ⟨f, m, l⟩ := loads o (hF.toLp _)
  have lg := grad_limit bU l
  choose a b c r using fun i => test_result bU hs (m i)
  have eq (i j) := diff_norm bU o hs (m i) (m j) (r i) (r j)
  obtain ⟨A, ha⟩ := entry_limit (a := a) l.cauchySeq fun i j => by
    nlinarith [eq i j, sq_nonneg ‖b i - b j‖, sq_nonneg ‖c i - c j‖]
  obtain ⟨B, hb⟩ := entry_limit (a := b) l.cauchySeq fun i j => by
    nlinarith [eq i j, sq_nonneg ‖a i - a j‖, sq_nonneg ‖b i - b j‖, sq_nonneg ‖c i - c j‖]
  obtain ⟨C, hc⟩ := entry_limit (a := c) l.cauchySeq fun i j => by
    nlinarith [eq i j, sq_nonneg ‖a i - a j‖, sq_nonneg ‖b i - b j‖]
  apply (regular_iff hF.coeFn_toLp (grad_solution bU hF.coeFn_toLp hu e)).mpr
  exact ⟨A,B,C,Entry.limit (fun i => (r i).xx) lg ha, Entry.limit (fun i => (r i).xy) lg hb,
    Entry.limit (fun i => (r i).yx) lg hb, Entry.limit (fun i => (r i).yy) lg hc,
    tendsto_nhds_unique_of_eventuallyEq
      (((ha.norm.pow 2).add ((hb.norm.pow 2).const_mul 2)).add (hc.norm.pow 2))
      (l.norm.pow 2) (.of_forall fun i => (r i).energy)⟩

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Approximation
