import Mathlib
import Arche.Lessons.Conformal.Hurwitz

open Set Metric Topology Filter Function
namespace Arche.Lessons.Conformal.Injective
open Arche.Lessons.Conformal.Hurwitz Hurwitz.Argument

variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}

lemma varying (o : IsOpen U) (inj : InjOn f U) (ha : a ∈ U) :
    ¬ ∀ᶠ z in 𝓝 a, f z = f a := by
  intro h
  obtain ⟨z,ne,hz,e⟩ := (show ∀ᶠ z in 𝓝[≠] a, z ≠ a ∧ z ∈ U ∧ f z = f a from
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (inter_mem (o.mem_nhds ha) h))).exists
  exact ne (inj hz ha e)

lemma nonzero (o : IsOpen U) (d : DifferentiableOn ℂ f U) (inj : InjOn f U)
    (ha : a ∈ U) : deriv f a ≠ 0 := by
  intro zero
  let g := fun z => f z - f a
  have dg : AnalyticOnNhd ℂ g U := fun z hz => (d.analyticOnNhd o z hz).sub analyticAt_const
  have nt : analyticOrderAt g a ≠ ⊤ := by
    intro ht
    exact varying o inj ha ((analyticOrderAt_eq_top.mp ht).mono fun _ h => sub_eq_zero.mp h)
  have ord : analyticOrderAt (deriv f) a + 1 = analyticOrderAt g a :=
    (d.analyticOnNhd o a ha).analyticOrderAt_deriv_add_one
  have dt : analyticOrderAt (deriv f) a ≠ ⊤ := by
    intro e
    exact nt (by rw [← ord,e,top_add])
  have multi : 1 < analyticOrderNatAt g a := by
    have pos : 0 < analyticOrderAt (deriv f) a := by
      apply pos_of_ne_zero
      intro e
      exact (analyticOrderAt_eq_zero.mp e).elim (fun h => h ((d.deriv o).analyticOnNhd o a ha)) (fun h => h zero)
    rw [← Nat.cast_lt (α := ℕ∞), Nat.cast_analyticOrderNatAt nt, ← ord, Nat.cast_one]
    lift analyticOrderAt (deriv f) a to ℕ using dt with m
    exact_mod_cast (show 1 < m + 1 from Nat.succ_lt_succ (by exact_mod_cast pos))
  obtain ⟨s,hs,_,_,isol,_,_,_⟩ := smallCircle o ha ((d.deriv o).analyticOnNhd o) dt zero_lt_one
  obtain ⟨r,hr,hrs,sub,nz,μ,hμ,b⟩ := smallCircle o ha dg nt hs
  let w : ℂ := ↑(μ/2)
  have hw : ‖w‖ = μ/2 := by simp [w,abs_of_pos hμ]
  let k := fun z => g z - w
  have dk : AnalyticOnNhd ℂ k U := fun z hz => (dg z hz).sub analyticAt_const
  have eq := compare hr (dg.mono sub) (dk.mono sub) (by
    intro z hz
    simp only [k,sub_right_comm (g z) w (g z),sub_self,zero_sub,norm_neg,hw]
    exact (half_lt_self hμ).trans_le (b z hz))
  rw [single hr (show g a = 0 from sub_self _) nz] at eq
  rw [eq] at multi
  obtain ⟨x,hx,ex⟩ := hasZero (ne_of_gt (lt_trans Nat.zero_lt_one multi))
  have xa : x ≠ a := by
    rintro rfl
    simp [k,g] at ex
    rw [ex,norm_zero] at hw
    linarith
  have simple : analyticOrderAt k x = 1 := by
    apply (dk x (sub hx)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ex
    rw [show deriv k x = deriv f x from
      (((d.differentiableAt (o.mem_nhds (sub hx))).hasDerivAt.sub_const (f a)).sub_const w).deriv]
    exact isol x (closedBall_subset_closedBall hrs.le hx) xa
  have only : zeros k (closedBall a r) = {x} := by
    ext z
    constructor
    · rintro ⟨hz,ez⟩
      exact inj (sub hz) (sub hx) (sub_left_inj.mp (sub_left_inj.mp (ez.trans ex.symm)))
    · intro hz
      rw [show z = x from hz]
      exact ⟨hx,ex⟩
  simp [count,only,analyticOrderNatAt,simple] at multi

lemma opens (o : IsOpen U) (d : DifferentiableOn ℂ f U) (inj : InjOn f U) (ha : a ∈ U) :
    𝓝 (f a) ≤ map f (𝓝 a) :=
  (d.analyticOnNhd o a ha).eventually_constant_or_nhds_le_map_nhds.resolve_left (varying o inj ha)

/-- ana.conformal.injective.proof. Multiple zeros split, and the inverse slopes are reciprocals. -/
theorem injective (o : IsOpen U) (d : DifferentiableOn ℂ f U) (inj : InjOn f U) :
    (∀ a ∈ U, deriv f a ≠ 0) ∧ IsOpen (f '' U) ∧
    DifferentiableOn ℂ (invFunOn f U) (f '' U) := by
  have ne := fun a ha => nonzero o d inj (a := a) ha
  have op : IsOpen (f '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact opens o d inj ha (image_mem_map (o.mem_nhds ha))
  refine ⟨ne,op,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  let g := invFunOn f U
  have ga : g (f a) = a := inj.leftInvOn_invFunOn ha
  have cont : Tendsto g (𝓝 (f a)) (𝓝 a) := by
    apply Tendsto.mono_left _ (opens o d inj ha)
    rw [tendsto_map'_iff]
    exact tendsto_id.congr' ((o.eventually_mem ha).mono fun z hz =>
      (inj.leftInvOn_invFunOn hz).symm)
  have right : ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
    filter_upwards [op.mem_nhds (mem_image_of_mem f ha)] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact congrArg f (inj.leftInvOn_invFunOn hx)
  have punct : Tendsto g (𝓝[≠] (f a)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cont.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds right] with y hy ey
    exact fun e => hy (ey.symm.trans (congrArg f e))
  have der : HasDerivAt g (deriv f a)⁻¹ (f a) := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (((d.differentiableAt (o.mem_nhds ha)).hasDerivAt.tendsto_slope.comp punct).inv₀
      (ne a ha)).congr'
    filter_upwards [nhdsWithin_le_nhds right] with y hy
    simp [slope_def_field,ga,hy]
  exact der.differentiableAt.differentiableWithinAt

end Arche.Lessons.Conformal.Injective
