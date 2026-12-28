import Arche.Lessons.EntirePaths.Monodromy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Homotopy.Lifting

/-! Continuation of actual holomorphic germs along continuous paths. A representative
is allowed to have arbitrary values outside the neighbourhood where it is used. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared

open Set Metric Filter Topology
open scoped unitInterval
open Arche.Lessons.EntirePaths

abbrev Fn := ℂ → ℂ

/-- The two local conditions in an analytic continuation. -/
structure Along (γ : I → ℂ) (F : I → Fn) : Prop where
  hol : ∀ t, AnalyticAt ℂ (F t) (γ t)
  near : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

variable {γ : I → ℂ} {F G : I → Fn} {f g : Fn}

lemma disc {x : ℂ} (h : AnalyticAt ℂ f x) :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ f (ball x r) := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  exact ⟨r, hr, fun _ hy => (sub hy).differentiableAt.differentiableWithinAt⟩

/-- Equivalence with the discs in the library definition of analytic continuation. -/
theorem continuation_iff (c : Continuous γ) :
    (∃ r, Shared.Continuation f γ F r) ↔ Along γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] f := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨⟨fun t => (h.hol t).analyticOnNhd isOpen_ball _ (mem_ball_self (h.pos t)),
      fun t => (h.near t).mono fun _ e => e.2⟩, h.start⟩
  · rintro ⟨h, e⟩
    choose r hr hd using fun t => disc (h.hol t)
    exact ⟨r, hr, hd, e, fun t =>
      (c.continuousAt.eventually (ball_mem_nhds (γ t) (hr t))).and (h.near t)⟩

lemma Along.unique (h : Along γ F) (k : Along γ G) (c : Continuous γ)
    (e : F 0 =ᶠ[𝓝 (γ 0)] G 0) : F 1 =ᶠ[𝓝 (γ 1)] G 1 := by
  obtain ⟨_, a⟩ := (continuation_iff c).2 ⟨h, e⟩
  obtain ⟨_, b⟩ := (continuation_iff c).2 ⟨k, EventuallyEq.refl _ (G 0)⟩
  exact Monodromy.onePath a b

lemma Along.values (h : Along γ F) (c : Continuous γ) :
    Continuous (fun t => F t (γ t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact ((h.hol t).continuousAt.comp c.continuousAt).congr
    ((h.near t).mono fun _ e => e.eq_of_nhds.symm)

lemma Along.fixed (h : ∀ t, AnalyticAt ℂ f (γ t)) : Along γ (fun _ => f) :=
  ⟨h, fun _ => Eventually.of_forall fun _ => EventuallyEq.refl _ _⟩

lemma Along.add (h : Along γ F) (k : Along γ G) :
    Along γ (fun t z => F t z + G t z) :=
  ⟨fun t => (h.hol t).add (k.hol t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.add e.2⟩

lemma Along.sub (h : Along γ F) (k : Along γ G) :
    Along γ (fun t z => F t z - G t z) :=
  ⟨fun t => (h.hol t).sub (k.hol t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.sub e.2⟩

lemma Along.mul (h : Along γ F) (k : Along γ G) :
    Along γ (fun t z => F t z * G t z) :=
  ⟨fun t => (h.hol t).mul (k.hol t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.mul e.2⟩

lemma Along.div (h : Along γ F) (k : Along γ G) (nz : ∀ t, G t (γ t) ≠ 0) :
    Along γ (fun t z => F t z / G t z) :=
  ⟨fun t => (h.hol t).div (k.hol t) (nz t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.div e.2⟩

lemma Along.pow (h : Along γ F) (m : ℕ) :
    Along γ (fun t z => F t z ^ m) :=
  ⟨fun t => (h.hol t).pow m, fun t =>
    (h.near t).mono fun _ e => e.fun_comp (fun z => z ^ m)⟩

lemma Along.comp (h : Along γ F) (a : ∀ t, AnalyticAt ℂ f (F t (γ t))) :
    Along γ (fun t z => f (F t z)) :=
  ⟨fun t => (a t).comp (h.hol t), fun t =>
    (h.near t).mono fun _ e => e.fun_comp f⟩

lemma Along.derivative (h : Along γ F) :
    Along γ (fun t => deriv (F t)) :=
  ⟨fun t => (h.hol t).deriv, fun t =>
    (h.near t).mono fun _ e => e.deriv⟩

variable {a b d : ℂ} {p : Path a b} {q : Path b d}

/-- Starting and ending germs. In particular returning means equality *near*
the base point. A value alone would not determine the returned germ. -/
def Carry (p : Path a b) (f g : Fn) : Prop :=
  ∃ F, Along p F ∧ F 0 =ᶠ[𝓝 a] f ∧ F 1 =ᶠ[𝓝 b] g

lemma Carry.unique (h : Carry p f g) {v : Fn} (k : Carry p f v) : g =ᶠ[𝓝 b] v := by
  obtain ⟨F, hF, f₀, f₁⟩ := h
  obtain ⟨G, hG, g₀, g₁⟩ := k
  have e := hF.unique hG p.continuous (by rw [p.source]; exact f₀.trans g₀.symm)
  rw [p.target] at e
  exact (f₁.symm.trans e).trans g₁

lemma Carry.symm (h : Carry p f g) : Carry p.symm g f := by
  obtain ⟨F, hF, h₀, h₁⟩ := h
  refine ⟨fun t => F (unitInterval.symm t), ⟨fun _ => hF.hol _, fun t =>
    unitInterval.continuous_symm.continuousAt.eventually (hF.near _)⟩, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₀

lemma Carry.trans {v : Fn} (h : Carry p f g) (k : Carry q g v) :
    Carry (p.trans q) f v := by
  obtain ⟨F, hF, f₀, f₁⟩ := h
  obtain ⟨G, hG, g₀, g₁⟩ := k
  let l := fun t : I => projIcc 0 1 zero_le_one (2 * t.1)
  let r := fun t : I => projIcc 0 1 zero_le_one (2 * t.1 - 1)
  have cl : Continuous l := by unfold l; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  let H := fun t : I => if t.1 ≤ 1/2 then F (l t) else G (r t)
  have left {t : I} (ht : t.1 ≤ 1/2) : p.trans q t = p (l t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ite_eq_left ht]; rfl
  have right {t : I} (ht : ¬t.1 ≤ 1/2) : p.trans q t = q (r t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ite_eq_right ht]; rfl
  refine ⟨H, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · by_cases ht : t.1 ≤ 1/2
    · simp only [H, ite_eq_left ht, left ht]; exact hF.hol _
    · simp only [H, ite_eq_right ht, right ht]; exact hG.hol _
  · have L := cl.continuousAt.eventually (hF.near (l t))
    have R := cr.continuousAt.eventually (hG.near (r t))
    rcases lt_trichotomy t.1 (1/2) with ht | ht | ht
    · have lt : ∀ᶠ s : I in 𝓝 t, s.1 < 1/2 :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht
      filter_upwards [lt, L] with s hs e
      simp only [H, ite_eq_left hs.le, ite_eq_left ht.le, left hs.le]; exact e
    · have lt : l t = 1 := by ext; simp [l, ht]
      have rt : r t = 0 := by ext; norm_num [r, ht]
      have join : G (r t) =ᶠ[𝓝 (q (r t))] F (l t) := by
        rw [rt, lt, q.source]; exact g₀.trans f₁.symm
      have J := (q.continuous.comp cr).continuousAt.eventually join.eventuallyEq_nhds
      filter_upwards [L, R, J] with s el er ej
      by_cases hs : s.1 ≤ 1/2
      · simp only [H, ite_eq_left hs, ite_eq_left ht.le, left hs]; exact el
      · simp only [H, ite_eq_right hs, ite_eq_left ht.le, right hs]; exact er.trans ej
    · have gt : ∀ᶠ s : I in 𝓝 t, 1/2 < s.1 :=
        (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds ht
      filter_upwards [gt, R] with s hs e
      simp only [H, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge, right hs.not_ge]; exact e
  · have zl : l 0 = 0 := by ext; simp [l]
    simpa [H, zl] using f₀
  · have orr : r 1 = 1 := by ext; norm_num [r]
    norm_num [H, orr]
    exact g₁

/-- A regular inverse is determined by the value and the germ downstairs. -/
lemma inverse_unique {P : Fn} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (an : AnalyticAt ℂ P (f a)) (reg : deriv P (f a) ≠ 0)
    (e : f a = g a) (h : P ∘ f =ᶠ[𝓝 a] P ∘ g) : f =ᶠ[𝓝 a] g := by
  have inv := an.hasStrictDerivAt.eventually_left_inverse reg
  have tg : Tendsto g (𝓝 a) (𝓝 (f a)) := by rw [e]; exact hg
  filter_upwards [hf.eventually inv, tg.eventually inv, h] with z u v eq
  change P (f z) = P (g z) at eq
  rw [← u, ← v, eq]

/-- At each time, invert the sign locally at the chosen value of its lift.
Continuity of the lift makes the resulting germs agree for nearby times. -/
lemma Along.lift (h : Along γ F) (c : Continuous γ) {P : Fn} {w : I → ℂ}
    (cw : Continuous w) (hw : ∀ t, P (w t) = F t (γ t))
    (an : ∀ t, AnalyticAt ℂ P (w t)) (reg : ∀ t, deriv P (w t) ≠ 0) :
    ∃ G, Along γ G ∧ (∀ t, G t (γ t) = w t) ∧ (∀ t, P ∘ G t =ᶠ[𝓝 (γ t)] F t) := by
  let inv t := HasStrictDerivAt.localInverse P _ _ (an t).hasStrictDerivAt (reg t)
  let G t := inv t ∘ F t
  have val (t) : G t (γ t) = w t := by
    change inv t (F t (γ t)) = _
    rw [← hw t]
    exact ((an t).hasStrictDerivAt.eventually_left_inverse (reg t)).self_of_nhds
  have hol (t) : AnalyticAt ℂ (G t) (γ t) := by
    have H : AnalyticAt ℂ (inv t) (P (w t)) := (an t).analyticAt_localInverse (reg t)
    rw [hw] at H
    exact H.comp (h.hol t)
  have down (t) : P ∘ G t =ᶠ[𝓝 (γ t)] F t := by
    have T : Tendsto (F t) (𝓝 (γ t)) (𝓝 (P (w t))) := by
      rw [hw]; exact (h.hol t).continuousAt
    exact T.eventually ((an t).hasStrictDerivAt.eventually_right_inverse (reg t))
  refine ⟨G, ⟨hol, fun t => ?_⟩, val, down⟩
  have l := cw.continuousAt.eventually ((an t).hasStrictDerivAt.eventually_left_inverse (reg t))
  filter_upwards [h.near t, l, c.continuousAt.eventually (hol t).eventually_analyticAt,
    c.continuousAt.eventually (down t).eventuallyEq_nhds] with s e el hs eq
  apply inverse_unique (P := P) (hol s).continuousAt hs.continuousAt
  · rw [val]; exact an _
  · rw [val]; exact reg _
  · rw [val]
    change w s = inv t (F t (γ s))
    rw [← e.eq_of_nhds, ← hw]
    exact el.symm
  · exact ((down s).trans e).trans eq.symm

lemma power_regular {m : ℕ} (hm : m ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w : ℂ => w ^ m) z ≠ 0 := by
  rw [deriv_pow_field]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hz)

lemma exp_regular (z : ℂ) : deriv Complex.exp z ≠ 0 := by
  rw [(Complex.hasDerivAt_exp z).deriv]
  exact Complex.exp_ne_zero z

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared
