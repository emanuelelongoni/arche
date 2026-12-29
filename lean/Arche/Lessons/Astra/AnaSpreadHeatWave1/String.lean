import Arche.Lessons.Astra.AnaSpreadHeatWave1.Energy
import Arche.Lessons.Astra.AnaSpreadHeatWave1.Reflect
import Arche.Lessons.Astra.AnaSpreadHeatWave1.Fejer
open Filter Topology
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.String
open Set Arche.Lessons.Pde.Wave Energy Reflect
noncomputable section
set_option maxHeartbeats 600000
variable {L c : ℝ} {F G : ℝ → ℝ}

lemma rev (p : OddPer L F) (x : ℝ) : F (2*L-x) = -F x := by
  rw [sub_eq_neg_add,p.1,p.2]

lemma prim (g : Continuous G) (a : ℝ) (h : ∀ x, G (a-x) = -G x) (x : ℝ) :
    primitive G (a-x) = primitive G x := by
  let D := fun y => primitive G (a-y) - primitive G y
  have d (y) : HasDerivAt D 0 y := by
    simpa [Function.comp_def,h,D,Pi.sub_def] using!
      (((dp g (a-y)).comp y ((hasDerivAt_id' y).const_sub a)).sub (dp g y))
  have e := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) x (a/2)
  unfold D at e
  rw [show a-a/2=a/2 by ring,sub_self] at e
  exact sub_eq_zero.mp e

def Mirrors (L c : ℝ) (u : Fn) :=
  (∀ t, u 0 t = 0 ∧ u L t = 0) ∧
  (∀ x t, u x (t+L/c) = -u (L-x) t) ∧ ∀ x t, u x (t+2*L/c) = u x t

lemma flip (hc : 0 < c) (p : OddPer L F) (q : OddPer L G) (g : Continuous G) :
    Mirrors L c (formula c F G) := by
  have m (x) : primitive G (-x) = primitive G x := by
    simpa using prim g 0 (by simpa using q.2) x
  have n := prim g (2*L) (rev q)
  have half (x t : ℝ) : formula c F G x (t+L/c) = -formula c F G (L-x) t := by
    rw [split g,split g,show x+c*(t+L/c) = 2*L-(L-x+ -c*t) by field_simp; ring,
      show x+ -c*(t+L/c) = -(L-x+c*t) by field_simp; ring]
    unfold profile
    rw [rev p,n,p.2,m]
    ring
  refine ⟨?_,half,?_⟩
  · intro t
    constructor
    · rw [split g,zero_add,zero_add,neg_mul]
      unfold profile
      rw [p.2,m]
      ring
    · rw [split g,show L+ -c*t = 2*L-(L+c*t) by ring]
      unfold profile
      rw [rev p,n]
      ring
  · intro x t
    rw [show t+2*L/c=t+L/c+L/c by ring,half,half,sub_sub_cancel,neg_neg]

lemma continuousFormula (c : ℝ) (f : Continuous F) (g : Continuous G) :
    Continuous (formula c F G).uncurry := by
  have h : Continuous (primitive G) := continuous_iff_continuousAt.mpr fun y => (dp g y).continuousAt
  change Continuous (fun z : ℝ × ℝ => formula c F G z.1 z.2)
  simp only [split g,profile]
  fun_prop

lemma part {u X T : Fn} (r : Reg L u) (j : Jet u X T) : Part L u X T := by
  refine ⟨r,fun x _ t ht => (j.dx x t ht).hasDerivWithinAt,?_⟩
  intro x _ t ht
  simpa using j.line (fun _ => x) 0 t ht (hasDerivAt_const _ _)

lemma solve (hc : 0 < c) (p : OddPer L F) (q : OddPer L G) (f : ContDiff ℝ 2 F)
    (g : ContDiff ℝ 1 G) : Classical L c F G (formula c F G) := by
  obtain ⟨X,T,A,B,s⟩ := existsSolution hc f g
  have b := (flip hc p q g.continuous).1
  have sub : strip L ⊆ {z : ℝ × ℝ | 0 ≤ z.2} := fun _ h => h.2
  exact ⟨X,T,A,B,part (continuousFormula c f.continuous g.continuous).continuousOn s.first,
    part (ContinuousOn.mono s.first.cx sub) s.space,part (ContinuousOn.mono s.first.ct sub) s.time,
    ContinuousOn.mono s.space.cx sub,ContinuousOn.mono s.space.ct sub,
    fun t _ => (b t).1,fun t _ => (b t).2,fun x _ => s.initial x,fun x _ => s.velocity x⟩
theorem certificate (hl : 0 < L) (hc : 0 < c) (p : OddPer L F) :
    (∀ G d d₂ e : ℝ → ℝ, OddPer L G →
      ContinuousOn d₂ (Icc 0 L) → ContinuousOn e (Icc 0 L) →
      (∀ x ∈ Icc 0 L, HasDerivWithinAt F (d x) (Icc 0 L) x) →
      (∀ x ∈ Icc 0 L, HasDerivWithinAt d (d₂ x) (Icc 0 L) x) →
      (∀ x ∈ Icc 0 L, HasDerivWithinAt G (e x) (Icc 0 L) x) →
      d₂ 0 = 0 → d₂ L = 0 →
      Classical L c F G (formula c F G) ∧ Mirrors L c (formula c F G) ∧
      ∀ u, Classical L c F G u → ∀ x ∈ Icc 0 L, ∀ t ≥ 0, u x t = formula c F G x t) ∧
    (ContinuousOn F (Icc 0 L) → Continuous (formula c F 0).uncurry ∧
      Mirrors L c (formula c F 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H, OddPer L H ∧ ContDiff ℝ 2 H ∧
        Classical L c H 0 (formula c H 0) ∧ ∀ x t, |formula c H 0 x t - formula c F 0 x t| < ε) := by
  constructor
  · intro G d d₂ e q cd ce a b j l r
    have g := Reflect.one hl q ce j
    have s := solve hc p q (Reflect.two hl p cd a b l r) g
    exact ⟨s,flip hc p q g.continuous,fun _ hu => Energy.unique hl hu s⟩
  · intro h
    have f := Reflect.cont hl p h
    have z : OddPer L 0 := ⟨fun _ => rfl,by simp⟩
    refine ⟨continuousFormula c f continuous_const,flip hc p z continuous_const,?_⟩
    intro ε he
    obtain ⟨H,hp,ho,hd,hb⟩ := Fejer.approx hl p.1 p.2 f ε he
    refine ⟨H,⟨hp,ho⟩,hd,solve hc ⟨hp,ho⟩ z hd contDiff_const,?_⟩
    intro x t
    simp [formula]
    obtain ⟨l,r⟩ := abs_lt.mp (hb (x+c*t))
    obtain ⟨l',r'⟩ := abs_lt.mp (hb (x-c*t))
    apply abs_lt.mpr
    constructor <;> linarith
end
end Arche.Lessons.Astra.AnaSpreadHeatWave1.String
