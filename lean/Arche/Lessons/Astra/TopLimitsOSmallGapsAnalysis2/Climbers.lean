import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Refine
import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Graph
import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Route

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Climbers
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Pairs
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Route Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Graph

/-- Two continuous maps with the domains and codomains of the statement. -/
def Climbs (a b c d : ℝ) (f g : ℝ → ℝ) :=
  ∃ (p : Icc (0:ℝ) 1 → Icc a b) (q : Icc (0:ℝ) 1 → Icc c d),
    Continuous p ∧ Continuous q ∧ (p 0 : ℝ) = a ∧ (q 0 : ℝ) = c ∧
    (p 1 : ℝ) = b ∧ (q 1 : ℝ) = d ∧ ∀ t, f (p t) = g (q t)

/-- Start with arbitrary finite subdivisions. Label each edge by the
two pairs of endpoints of its two pieces, putting the lower height first. -/
theorem climb (lt : m < M) (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d))
    (hf : MapsTo f (Icc a b) (Icc m M)) (hg : MapsTo g (Icc c d) (Icc m M))
    (fa : f a = m) (fb : f b = M) (gc : g c = m) (gd : g d = M)
    (bf : Broken a b f) (bg : Broken c d g) : Climbs a b c d f g := by
  obtain ⟨H,D,E,s,r⟩ := Refine.common cf cg bf bg
  let A : Vertex D E f g := ⟨(⟨a,s.mesh.lo⟩,⟨c,r.mesh.lo⟩), fa.trans gc.symm⟩
  let B : Vertex D E f g := ⟨(⟨b,s.mesh.hi⟩,⟨d,r.mesh.hi⟩), fb.trans gd.symm⟩
  let R : Vertex D E f g → Vertex D E f g → Prop := edge
  have ne (e : Label R) : tail R e ≠ head R e := by
    intro he
    have le : f (fst (tail R e)) < f (fst (head R e)) := e.property.2.2
    exact le.ne (congrArg (fun v => f (fst v)) he)
  have parity (v : Vertex D E f g) :
      Odd (num (fun w => R v w) + num (fun w => R w v)) ↔ v = A ∨ v = B := by
    unfold R
    rw [counts s r v, ends (x := fst v) (y := snd v) s r lt hf hg fa fb gc gd v.val.1.2 v.val.2.2 (agree v)]
    constructor
    · rintro (⟨h,k⟩|⟨h,k⟩)
      · exact .inl (Pairs.ext h k)
      · exact .inr (Pairs.ext h k)
    · rintro (rfl|rfl)
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  obtain ⟨path⟩ := reach R ne A B parity
  let n := path.length
  let w := path.getVert
  have steps (i : ℕ) (hi : i < n) := orientation R ne (path.adj_getVert_succ hi)
  have scale (t : Icc (0:ℝ) 1) : (n:ℝ)*t ∈ Icc (0:ℝ) n :=
    ⟨mul_nonneg n.cast_nonneg t.2.1, mul_le_of_le_one_right n.cast_nonneg t.2.2⟩
  have ok (t : Icc (0:ℝ) 1) := move s r w n steps (scale t)
  let p : Icc (0:ℝ) 1 → Icc a b := fun t => ⟨_,(ok t).1⟩
  let q : Icc (0:ℝ) 1 → Icc c d := fun t => ⟨_,(ok t).2.1⟩
  have ct : Continuous (fun t : Icc (0:ℝ) 1 => (n:ℝ)*t) := by fun_prop
  refine ⟨p,q,Continuous.subtype_mk ((continuous_route _ n).comp ct) _,
    Continuous.subtype_mk ((continuous_route _ n).comp ct) _,?_,?_,?_,?_,fun t => (ok t).2.2⟩
  · change route (fst ∘ w) n ((n:ℝ)*(0: Icc (0:ℝ) 1)) = a
    rw [Icc.coe_zero,mul_zero,start,Function.comp_apply,show w 0 = A from path.getVert_zero]
    rfl
  · change route (snd ∘ w) n ((n:ℝ)*(0: Icc (0:ℝ) 1)) = c
    rw [Icc.coe_zero,mul_zero,start,Function.comp_apply,show w 0 = A from path.getVert_zero]
    rfl
  · change route (fst ∘ w) n ((n:ℝ)*(1: Icc (0:ℝ) 1)) = b
    rw [Icc.coe_one,mul_one,finish,Function.comp_apply,show w n = B from path.getVert_length]
    rfl
  · change route (snd ∘ w) n ((n:ℝ)*(1: Icc (0:ℝ) 1)) = d
    rw [Icc.coe_one,mul_one,finish,Function.comp_apply,show w n = B from path.getVert_length]
    rfl

/-- top.limits.climbers.proof. Broken means affine of nonzero slope on
each consecutive pair of an arbitrary finite subdivision. The functions
are only examined on the indicated closed intervals. -/
theorem certificate (_ab : a < b) (_cd : c < d) (lt : m < M)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d))
    (hf : MapsTo f (Icc a b) (Icc m M)) (hg : MapsTo g (Icc c d) (Icc m M))
    (fa : f a = m) (gc : g c = m) (fb : f b = M) (gd : g d = M)
    (bf : Broken a b f) (bg : Broken c d g) :
    (∃ (p : Icc (0:ℝ) 1 → Icc a b) (q : Icc (0:ℝ) 1 → Icc c d),
      Continuous p ∧ Continuous q ∧ (p 0 : ℝ) = a ∧ (q 0 : ℝ) = c ∧
      (p 1 : ℝ) = b ∧ (q 1 : ℝ) = d ∧ ∀ t, f (p t) = g (q t)) ∧
    JoinedIn {v : ℝ × ℝ | v.1 ∈ Icc a b ∧ v.2 ∈ Icc c d ∧ f v.1 = g v.2} (a,c) (b,d) := by
  have C := climb lt cf cg hf hg fa fb gc gd bf bg
  refine ⟨C,?_⟩
  obtain ⟨p,q,hp,hq,h₀,k₀,h₁,k₁,eq⟩ := C
  let γ : Path (a,c) (b,d) := {
    toFun := fun t => (p t, q t)
    continuous_toFun := (continuous_subtypeVal.comp hp).prodMk (continuous_subtypeVal.comp hq)
    source' := Prod.ext h₀ k₀
    target' := Prod.ext h₁ k₁ }
  exact ⟨γ,fun t => ⟨(p t).2,(q t).2,eq t⟩⟩
end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Climbers
