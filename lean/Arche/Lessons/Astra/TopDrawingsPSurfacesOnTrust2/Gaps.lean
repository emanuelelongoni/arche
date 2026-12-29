import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Projection

/-! Step 4. The graphs have a fixed order between consecutive exceptional coordinates. Each consecutive pair gives a strip and different pairs have disjoint interiors. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Gaps

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts Assembly Windows Projection Shared Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable {G : Sketch M} {D : Round M} {P : Project G D}
variable {w : Window P.X}

lemma order {p q : P.Graph w} {x} (hx : x ∈ Ioo w.a w.b)
    (lt : P.height p x < P.height q x) :
    ∀ y ∈ Ioo w.a w.b, P.height p y < P.height q y := by
  intro y hy
  by_contra! h
  obtain ⟨z,hz,e⟩ := isPreconnected_Ioo.intermediate_value₂ hx hy
    ((P.cont p).mono Ioo_subset_Icc_self) ((P.cont q).mono Ioo_subset_Icc_self) lt.le h
  exact lt.ne (congrArg (fun r => P.height r x) (P.exclusive p q hz e))

def heights (P : Project G D) (w : Window P.X) (x : ℝ) :=
  range (fun g : P.Graph w => P.height g x)

structure Gap (P : Project G D) where
  w : Window P.X
  lo : P.Graph w
  hi : P.Graph w
  gap : ∀ t ∈ Ioo w.a w.b, P.height lo t < P.height hi t
  clear : ∀ t ∈ Ioo w.a w.b, ∀ h ∈ Ioo (P.height lo t) (P.height hi t), h ∉ heights P w t

namespace Gap
variable (s : Gap P)

def code : Σ w : Window P.X, P.Graph w × P.Graph w := ⟨s.w,s.lo,s.hi⟩
lemma inj : Injective (code (P := P)) := by
  rintro ⟨w,l,h,a,b⟩ ⟨u,m,n,c,d⟩ eq
  cases eq
  rfl

instance : Finite (Gap P) := by
  have := Window.finite P.fx
  exact Finite.of_injective _ inj

lemma le (x) (hx : x ∈ Icc s.w.a s.w.b) :
    P.height s.lo x ≤ P.height s.hi x := by
  have e := closure_Ioo s.w.ab.ne
  exact le_on_closure (fun t ht => (s.gap t ht).le)
    (by rw [e]; exact P.cont _) (by rw [e]; exact P.cont _) (e.symm.subset hx)

def band : Band where
  a := s.w.a
  b := s.w.b
  c := -D.r
  d := D.r
  ab := s.w.ab
  cd := neg_lt_self D.pos
  l := P.height s.lo
  u := P.height s.hi
  cl := P.cont _
  cu := P.cont _
  bounds := by
    intro x hx
    have low := (Complex.abs_im_le_norm _).trans (P.bounds s.lo hx)
    have high := (Complex.abs_im_le_norm _).trans (P.bounds s.hi hx)
    exact ⟨(abs_le.mp low).1,s.le x hx,(abs_le.mp high).2⟩
  gap := s.gap
  lower := P.smooth s.lo
  upper := P.smooth s.hi

def pair (x : ℝ) (hx : x ∈ Ioo s.w.a s.w.b) : Window (heights P s.w x) :=
  ⟨_,_,⟨s.lo,rfl⟩,⟨s.hi,rfl⟩,s.gap _ hx,s.clear _ hx⟩

lemma unique {s t : Gap P} {z : ℂ} (h : z ∈ s.band.inside) (k : z ∈ t.band.inside) :
    s = t := by
  have e : s.w = t.w := Window.equal _ _ h.1 (Ioo_subset_Icc_self k.1)
  rcases s with ⟨u,l,r,a,b⟩
  rcases t with ⟨v,m,n,c,d⟩
  change u = v at e
  subst v
  have hx : z.re ∈ Ioo u.a u.b := h.1
  let S : Gap P := ⟨u,l,r,a,b⟩
  let T : Gap P := ⟨u,m,n,c,d⟩
  have q : S.pair z.re hx = T.pair z.re hx :=
    Window.equal _ _ h.2 (Ioo_subset_Icc_self k.2)
  have f : l = m := P.exclusive _ _ hx (congrArg Window.a q)
  have g : r = n := P.exclusive _ _ hx (congrArg Window.b q)
  subst m n
  rfl

lemma of_pair {x} (hx : x ∈ Ioo w.a w.b) (v : Window (heights P w x)) :
    ∃ s : Gap P, ∀ y ∈ Icc v.a v.b, (⟨x,y⟩ : ℂ) ∈ s.band.region := by
  obtain ⟨l,a⟩ := v.left
  obtain ⟨r,b⟩ := v.right
  change P.height l x = v.a at a
  change P.height r x = v.b at b
  have lt : P.height l x < P.height r x := by rw [a,b]; exact v.ab
  have c : ∀ t ∈ Ioo w.a w.b, ∀ u ∈ Ioo (P.height l t) (P.height r t), u ∉ heights P w t := by
    rintro t ht _ ⟨l',r'⟩ ⟨g,rfl⟩
    have e : P.height l x < P.height g x := order ht l' x hx
    have f : P.height g x < P.height r x := order ht r' x hx
    rw [a] at e
    rw [b] at f
    exact v.clear _ ⟨e,f⟩ ⟨g,rfl⟩
  refine ⟨⟨w,l,r,order hx lt,c⟩,fun y hy => ⟨Ioo_subset_Icc_self hx,?_⟩⟩
  change y ∈ Icc (P.height l x) (P.height r x)
  rwa [a,b]
end Gap

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Gaps
