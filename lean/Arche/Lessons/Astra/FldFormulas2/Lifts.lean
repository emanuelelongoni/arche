import Arche.Lessons.Astra.FldFormulas2.Shared
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Lifting an analytic continuation through a power or an exponential.
The inverse germ is selected by the continuous lift of its value. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Lifts

open Set Metric Filter Topology
open scoped unitInterval
open Shared

variable {a : ℂ} {f g P : Fn} {γ : I → ℂ} {F : I → Fn}

/-- A local inverse is determined by the value at the centre. -/
lemma unique (df : ContinuousAt f a) (dg : ContinuousAt g a)
    (an : AnalyticAt ℂ P (f a)) (nz : deriv P (f a) ≠ 0)
    (v : f a = g a) (e : P ∘ f =ᶠ[𝓝 a] P ∘ g) : f =ᶠ[𝓝 a] g := by
  have inv := an.hasStrictDerivAt.eventually_left_inverse nz
  have t : Tendsto g (𝓝 a) (𝓝 (f a)) := by rw [v]; exact dg
  filter_upwards [df.eventually inv, t.eventually inv, e] with z h1 h2 eq
  change P (f z) = P (g z) at eq
  rw [eq] at h1
  exact h1.symm.trans h2

lemma invert (an : AnalyticAt ℂ P (g a)) (nz : deriv P (g a) ≠ 0)
    (df : AnalyticAt ℂ f a) (e : P (g a) = f a) :
    ∃ h : Fn, AnalyticAt ℂ h a ∧ h a = g a ∧ P ∘ h =ᶠ[𝓝 a] f := by
  let L := HasStrictDerivAt.localInverse _ _ _ an.hasStrictDerivAt nz
  have hy : AnalyticAt ℂ L (f a) := e ▸ an.analyticAt_localInverse nz
  have t : Tendsto f (𝓝 a) (𝓝 (P (g a))) := by rw [e]; exact df.continuousAt
  exact ⟨L ∘ f, hy.comp df, (congrArg L e.symm).trans
    (an.hasStrictDerivAt.eventually_left_inverse nz).self_of_nhds,
    t.eventually (an.hasStrictDerivAt.eventually_right_inverse nz)⟩

lemma lift (u : Track γ F) (c : Continuous γ) (nz : ∀ t, F t (γ t) ≠ 0)
    (cover : IsCoveringMapOn P {0}ᶜ) (an : ∀ x, AnalyticAt ℂ P x)
    (reg : ∀ x, P x ≠ 0 → deriv P x ≠ 0)
    (df : AnalyticAt ℂ f (γ 0)) (e : P ∘ f =ᶠ[𝓝 (γ 0)] F 0) :
    ∃ G, Track γ G ∧ G 0 =ᶠ[𝓝 (γ 0)] f ∧ ∀ t, P ∘ G t =ᶠ[𝓝 (γ t)] F t := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨w, ⟨hw, val⟩, -⟩ := cover.existsUnique_continuousMap_lifts
    (⟨_, u.cont c⟩ : C(I, ℂ)) (a₀ := 0) (e₀ := f (γ 0)) e.self_of_nhds nz
  have eq (t) : P (w t) = F t (γ t) := congrFun val t
  have d (t) := reg (w t) ((eq t).symm ▸ nz t)
  choose G hG hval hcomp using fun t =>
    invert (g := fun _ => w t) (an _) (d t) (u.analytic t) (eq t)
  have dn (t) : deriv P (G t (γ t)) ≠ 0 := by rw [hval]; exact d t
  refine ⟨G, ⟨hG, fun t => ?_⟩, unique (hG 0).continuousAt df.continuousAt (an _) (dn 0)
    ((hval 0).trans hw) ((hcomp 0).trans e.symm), hcomp⟩
  have tend : Tendsto (G t ∘ γ) (𝓝 t) (𝓝 (w t)) := by
    rw [← hval]; exact (hG t).continuousAt.tendsto.comp c.continuousAt
  have inv := (an (w t)).hasStrictDerivAt.eventually_left_inverse (d t)
  filter_upwards [u.same t, c.continuousAt.eventually (hcomp t).eventuallyEq_nhds,
    c.continuousAt.eventually (hG t).eventually_analyticAt,
    w.continuous.continuousAt.eventually inv, tend.eventually inv] with s h1 h2 h3 h4 h5
  apply unique (hG s).continuousAt h3.continuousAt (an _) (dn s) _
    ((hcomp s).trans (h1.trans h2.symm))
  have eq' : P (w s) = P ((G t ∘ γ) s) :=
    ((eq s).trans h1.self_of_nhds).trans h2.self_of_nhds.symm
  rw [hval, ← h4, eq']
  exact h5

variable {α : Path a a}

lemma power_reg {m : ℕ} (hm : m ≠ 0) (z : ℂ) (h : z ^ m ≠ 0) :
    deriv (fun w : ℂ => w ^ m) z ≠ 0 := by
  have ne : z ≠ 0 := fun e => h (by rw [e, zero_pow hm])
  rw [(hasDerivAt_pow m z).deriv]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ ne)

/-- All germs of the same nonvanishing radical differ by a constant multiplier. -/
lemma radical {m : ℕ} (hm : m ≠ 0) (u : Track α F)
    (start : (fun z => f z ^ m) =ᶠ[𝓝 a] F 0) (ret : F 1 =ᶠ[𝓝 a] F 0)
    (df : AnalyticAt ℂ f a) (nz : ∀ t, F t (α t) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Travel α f (fun z => f z * c) := by
  have an (x : ℂ) : AnalyticAt ℂ (fun z : ℂ => z ^ m) x := analyticAt_id.pow m
  obtain ⟨G, t, l, e⟩ := lift (f := f) u α.continuous nz
    (isCoveringMapOn_npow m (Nat.cast_ne_zero.mpr hm)) an (power_reg hm)
    (by rwa [α.source]) (by rw [α.source]; exact start)
  have h := e 1
  rw [α.target] at h
  have p := h.trans (ret.trans start.symm)
  have q : G 1 a ^ m = f a ^ m := p.self_of_nhds
  have hn := nz 0
  rw [α.source, ← start.self_of_nhds] at hn
  have n1 : G 1 a ≠ 0 := fun z => hn (by change f a ^ m = 0; rw [← q, z, zero_pow hm])
  have n2 : f a ≠ 0 := fun z => hn (by change f a ^ m = 0; rw [z, zero_pow hm])
  let c := G 1 a / f a
  have cm : c ^ m = 1 := by unfold c; rw [div_pow, q]; exact div_self hn
  have last := t.analytic 1
  rw [α.target] at last
  refine ⟨c, div_ne_zero n1 n2, G, t, by rwa [α.source] at l,
    unique last.continuousAt (df.continuousAt.mul continuousAt_const) (an _)
      (power_reg hm _ (pow_ne_zero _ n1)) (mul_div_cancel₀ _ n2).symm ?_⟩
  filter_upwards [p] with z hz
  change G 1 z ^ m = (f z * c) ^ m
  rwa [mul_pow, cm, mul_one]

lemma logStep (u : Track α F)
    (start : Complex.exp ∘ f =ᶠ[𝓝 a] F 0) (ret : F 1 =ᶠ[𝓝 a] F 0)
    (df : AnalyticAt ℂ f a) (nz : ∀ t, F t (α t) ≠ 0) :
    ∃ c : ℂ, Travel α f (fun z => f z + c) := by
  have an (x : ℂ) := Complex.differentiable_exp.analyticAt x
  have reg (z : ℂ) (_ : Complex.exp z ≠ 0) : deriv Complex.exp z ≠ 0 := by
    rw [(Complex.hasDerivAt_exp z).deriv]; exact Complex.exp_ne_zero z
  obtain ⟨G, t, l, e⟩ := lift (f := f) u α.continuous nz Complex.isCoveringMapOn_exp an reg
    (by rwa [α.source]) (by rw [α.source]; exact start)
  have h := e 1
  rw [α.target] at h
  have p := h.trans (ret.trans start.symm)
  let c := G 1 a - f a
  have ec : Complex.exp c = 1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp p.self_of_nhds
  have last := t.analytic 1
  rw [α.target] at last
  refine ⟨c, G, t, by rwa [α.source] at l,
    unique last.continuousAt (df.continuousAt.add continuousAt_const) (an _)
      (reg _ (Complex.exp_ne_zero _)) (by dsimp [c]; abel) ?_⟩
  filter_upwards [p] with z hz
  change Complex.exp (G 1 z) = Complex.exp (f z + c)
  rwa [Complex.exp_add, ec, mul_one]

end Arche.Lessons.Astra.FldFormulas2.Lifts
