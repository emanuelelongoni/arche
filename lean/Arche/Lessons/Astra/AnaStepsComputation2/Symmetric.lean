import Mathlib
import Arche.Lessons.Astra.AnaStepsComputation2.Leapfrog

namespace Arche.Lessons.Astra.AnaStepsComputation2.Symmetric

open Set Filter Asymptotics Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local solution map. Only a neighbourhood of each initial condition at
time zero is required, so the vector field need not be complete. -/
def Solves (f : E → E) (φ : ℝ → E → E) : Prop :=
  (∀ x, φ 0 x = x) ∧ ∀ x, ∀ᶠ z : ℝ × E in 𝓝 (0,x),
    HasDerivAt (fun t => φ t z.2) (f (φ z.1 z.2)) z.1

private lemma unique {f : E → E} (hf : ContDiff ℝ 1 f)
    {u v : ℝ → E} {I : Set ℝ} (hi : IsOpen I) (hc : IsPreconnected I)
    (du : ∀ t ∈ I, HasDerivAt u (f (u t)) t)
    (dv : ∀ t ∈ I, HasDerivAt v (f (v t)) t)
    {s : ℝ} (hs : s ∈ I) (he : u s = v s) : EqOn u v I := by
  let A := {t ∈ I | u t = v t}
  let B := {t ∈ I | u t ≠ v t}
  have ha : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,e⟩
    obtain ⟨K,U,hU,hL⟩ := (hf.contDiffAt (x := u t)).exists_lipschitzOnWith
    have hu := (du t ht).continuousAt
    have hv := (dv t ht).continuousAt
    have eq : u =ᶠ[𝓝 t] v := by
      refine ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => U)
        (Eventually.of_forall fun _ => hL) ?_ ?_ e
      · exact ((hi.eventually_mem ht).mono du).and (hu.eventually hU)
      · exact ((hi.eventually_mem ht).mono dv).and (hv.eventually (by rwa [← e]))
    exact (hi.eventually_mem ht).and eq
  have hb : IsOpen B := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,e⟩
    exact (hi.eventually_mem ht).and
      (((du t ht).continuousAt.ne_iff_eventually_ne (dv t ht).continuousAt).mp e)
  have incl : I ⊆ A := hc.subset_left_of_subset_union ha hb
    (disjoint_left.mpr fun _ h k => k.2 h.2)
    (fun t ht => (eq_or_ne (u t) (v t)).imp (fun e => ⟨ht,e⟩) (fun e => ⟨ht,e⟩))
    ⟨s,hs,hs,he⟩
  exact fun _ ht => (incl ht).2

variable {f : E → E} {φ : ℝ → E → E}

private lemma Solves.at_zero (hs : Solves f φ) (x : E) :
    Tendsto (fun h => φ h x) (𝓝 0) (𝓝 x) := by
  have hc : ContinuousAt (fun h => φ h x) 0 := (hs.2 x).self_of_nhds.continuousAt
  simpa only [hs.1] using hc.tendsto

private lemma reverse (hf : ContDiff ℝ 1 f) (hs : Solves f φ) (x : E) :
    ∀ᶠ h : ℝ in 𝓝 0, φ (-h) (φ h x) = x := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (hs.2 x)
  filter_upwards [ball_mem_nhds (0 : ℝ) (half_pos hr),
    (hs.at_zero x) (ball_mem_nhds x hr)] with k hk hx
  have hk' : |k| < r/2 := by simpa [mem_ball,Real.dist_eq] using hk
  let I := Ioo (-(r/2)) (r/2)
  have hi : k ∈ I := abs_lt.mp hk'
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have h₁ (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun t => φ t x) (f (φ t x)) t := by
    apply h (t,x)
    simp only [mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨(abs_lt.mpr ht).trans (by linarith),hr⟩
  have h₂ (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun t => φ (t-k) (φ k x)) (f (φ (t-k) (φ k x))) t := by
    apply HasDerivAt.comp_sub_const (f := fun a => φ a (φ k x)) t k
    apply h (t-k,φ k x)
    simp only [mem_ball,Prod.dist_eq,max_lt_iff]
    rw [Real.dist_eq, sub_zero]
    have ht' : |t| < r/2 := abs_lt.mpr ht
    exact ⟨(abs_sub t k).trans_lt (by linarith),hx⟩
  have e := unique hf isOpen_Ioo isPreconnected_Ioo h₁ h₂ hi (by simp [hs.1]) h0
  simpa [hs.1] using e.symm


/-- To leading order a small perturbation of the state passes unchanged
through the backward step. Strict differentiability controls two moving inputs. -/
private lemma perturb {F : ℝ × E → E} {x : E} (hF : ContDiffAt ℝ 1 F (0,x))
    (h0 : ∀ y, F (0,y) = y) {u v : ℝ → E}
    (hu : Tendsto u (𝓝 0) (𝓝 x)) (hv : Tendsto v (𝓝 0) (𝓝 x))
    {n : ℕ} (h : (fun t => u t - v t) =O[𝓝 (0 : ℝ)] (fun t => t^n)) :
    (fun t => F (-t,u t) - F (-t,v t) - (u t - v t)) =o[𝓝 (0 : ℝ)] (fun t => t^n) := by
  have hd := hF.hasStrictFDerivAt_fderiv one_ne_zero
  have hid : (fderiv ℝ F (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    have hc := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
    have he : F ∘ (fun y : E => ((0 : ℝ),y)) = id := funext h0
    rw [he] at hc
    exact hc.unique (hasFDerivAt_id x)
  have he (y : E) : fderiv ℝ F (0,x) (0,y) = y :=
    DFunLike.congr_fun hid y
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg
  have hp := (hasStrictFDerivAt_iff_isLittleO.mp hd).comp_tendsto
    ((hn.prodMk_nhds hu).prodMk_nhds (hn.prodMk_nhds hv))
  have hb : (fun t : ℝ => (-t,u t) - (-t,v t)) =O[𝓝 0] (fun t => t^n) := by
    apply IsBigO.of_norm_left
    simpa [Prod.norm_def] using h.norm_left
  apply (hp.trans_isBigO hb).congr_left
  intro t
  change F (-t,u t) - F (-t,v t) - fderiv ℝ F (0,x) (-t - -t, u t - v t) = _
  rw [sub_self, he]

/-- Symmetric one-step methods have even order. The big-O on the joint
neighbourhood of (0,x) makes the estimate uniform in the initial point. -/
theorem parity (f : E → E) (hf : ContDiff ℝ 1 f) (φ : ℝ → E → E)
    (hs : Solves f φ) (F : ℝ × E → E) (hF : ∀ x, ContDiffAt ℝ 1 F (0,x))
    (h0 : ∀ x, F (0,x) = x)
    (hsym : ∀ x, ∀ᶠ h : ℝ in 𝓝 0, F (-h,F (h,x)) = x)
    (p : ℕ) (c : E → E) (hc : Continuous c)
    (err : ∀ x : E, (fun z : ℝ × E =>
      φ z.1 z.2 - F z - z.1^(p+1) • c z.2) =O[𝓝 (0,x)] (fun z => z.1^(p+2)))
    (hne : ∃ x, c x ≠ 0) : Even p := by
  obtain ⟨x,hx⟩ := hne
  by_contra hp
  have he := (Nat.not_even_iff_odd.mp hp).add_one
  have small : (fun t : ℝ => t^(p+2)) =o[𝓝 0] (fun t => t^(p+1)) :=
    isLittleO_pow_pow (by omega)
  have tid : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
  have a : Tendsto (fun h : ℝ => (h,x)) (𝓝 0) (𝓝 (0,x)) :=
    tid.prodMk_nhds tendsto_const_nhds
  have hw := hs.at_zero x
  have hv : Tendsto (fun h : ℝ => F (h,x)) (𝓝 0) (𝓝 x) := by
    simpa [h0,Function.comp_def] using (hF x).continuousAt.tendsto.comp a
  have e₁ : (fun h => φ h x - F (h,x) - h^(p+1) • c x) =o[𝓝 (0 : ℝ)]
      (fun h => h^(p+1)) := ((err x).comp_tendsto a).trans_isLittleO small
  have large : (fun h : ℝ => h^(p+1) • c x) =O[𝓝 0] (fun h => h^(p+1)) := by
    apply IsBigO.of_bound ‖c x‖
    exact Eventually.of_forall fun h => by rw [norm_smul, mul_comm]
  have bound : (fun h => φ h x - F (h,x)) =O[𝓝 (0 : ℝ)] (fun h => h^(p+1)) := by
    simpa only [sub_add_cancel] using e₁.isBigO.add large
  have first := (perturb (hF x) h0 hw hv bound).add e₁
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using tid.neg
  have e₂ : (fun h => φ (-h) (φ h x) - F (-h,φ h x) - (-h)^(p+1) • c (φ h x))
      =o[𝓝 (0 : ℝ)] (fun h => h^(p+1)) := by
    have b := (err x).comp_tendsto (hn.prodMk_nhds hw)
    exact b.trans_isLittleO ((small.comp_tendsto hn).congr_right (fun h => he.neg_pow h))
  have cancel : (fun h => h^(p+1) • (c x + c (φ h x))) =o[𝓝 (0 : ℝ)]
      (fun h => h^(p+1)) := by
    refine (first.add e₂).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [reverse hf hs x,hsym x] with h hr hb
    rw [hr,hb,he.neg_pow,smul_add]
    abel
  have lim : Tendsto (fun h => c x + c (φ h x)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine (cancel.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hn'
    exact inv_smul_smul₀ (pow_ne_zero _ hn') _
  have l : Tendsto (fun h => c x + c (φ h x)) (𝓝[≠] (0 : ℝ)) (𝓝 (c x + c x)) :=
    (tendsto_const_nhds.add ((hc.tendsto x).comp hw)).mono_left nhdsWithin_le_nhds
  have h := tendsto_nhds_unique l lim
  rw [← two_smul ℝ, smul_eq_zero] at h
  exact hx (h.resolve_left two_ne_zero)

theorem certificate :
    (∀ (f : E → E), ContDiff ℝ 1 f → ∀ φ : ℝ → E → E, Solves f φ →
      ∀ F : ℝ × E → E, (∀ x, ContDiffAt ℝ 1 F (0,x)) → (∀ x, F (0,x) = x) →
      (∀ x, ∀ᶠ h : ℝ in 𝓝 0, F (-h,F (h,x)) = x) →
      ∀ (p : ℕ) (c : E → E), Continuous c →
      (∀ x : E, (fun z : ℝ × E => φ z.1 z.2 - F z - z.1^(p+1) • c z.2)
        =O[𝓝 (0,x)] (fun z => z.1^(p+2))) → (∃ x, c x ≠ 0) → Even p) ∧
    (∀ a b : E → E, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      (∀ h x, Leapfrog.step a b (-h) (Leapfrog.step a b h x) = x) ∧
      ∀ (T : ℝ) (q p : ℝ → E),
        (∀ t ∈ Icc 0 T, HasDerivAt q (a (p t)) t) →
        (∀ t ∈ Icc 0 T, HasDerivAt p (b (q t)) t) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+h ≤ T →
          ‖(q (t+h), p (t+h)) - Leapfrog.step a b h (q t,p t)‖ ≤ C*h^3) :=
  ⟨parity,fun a b => Leapfrog.certificate a b⟩

end Arche.Lessons.Astra.AnaStepsComputation2.Symmetric
