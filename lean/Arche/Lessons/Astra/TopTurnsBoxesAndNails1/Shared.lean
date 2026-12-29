import Mathlib
import Arche.Lessons.SurfaceWords.VanKampen
import Arche.Lessons.Next.N4Turns.CircleIntegers
import Arche.Lessons.Next.N4Turns.FreeHomotopy

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared
noncomputable section

open Set Metric Complex
open scoped unitInterval
open Arche.Lessons.Next.N4Turns.CircleIntegers
open Arche.Lessons.SurfaceWords.VanKampen

/-- All vertical strips, including the plane and one-sided strips. -/
structure Strip (E : Set ℂ) : Prop where
  isOpen : IsOpen E
  convex : Convex ℝ E
  vertical : ∀ z ∈ E, ∀ w : ℂ, w.re = z.re → w ∈ E

def nails (N : Finset ℝ) : Set ℂ := Complex.ofReal '' (N : Set ℝ)
def space (E : Set ℂ) (N : Finset ℝ) := E \ nails N

structure Setup (E : Set ℂ) (N : Finset ℝ) (r : ℝ) extends Strip E where
  pos : 0 < r
  disc : ∀ p ∈ N, closedBall (p:ℂ) r ⊆ E
  gap : ∀ p ∈ N, ∀ q ∈ N, p < q → p+r < q-r

variable {E : Set ℂ} {N : Finset ℝ} {r : ℝ}

lemma mem_space {z : ℂ} : z ∈ space E N ↔ z ∈ E ∧ ∀ p ∈ N, z ≠ (p:ℂ) := by
  simp [space,nails,eq_comm]

lemma below {z : ℂ} (hz : z ∈ E) (neg : z.im < 0) : z ∈ space E N :=
  mem_space.mpr ⟨hz,fun p _ eq => by rw [eq,ofReal_im] at neg; exact lt_irrefl _ neg⟩

lemma apart (D : Setup E N r) (p : N) (q : ℝ) (hq : q ∈ N) (ne : q ≠ p.val) :
    r < dist (q:ℂ) (p.val:ℂ) := by
  rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rcases ne.lt_or_gt with h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    linarith [D.gap q hq p p.property h,D.pos]
  · rw [abs_of_pos (sub_pos.mpr h)]
    linarith [D.gap p p.property q hq h,D.pos]

lemma punctured (D : Setup E N r) (p : N) {z : ℂ}
    (h : z ∈ closedBall (p.val:ℂ) r) (ne : z ≠ (p.val:ℂ)) : z ∈ space E N := by
  refine mem_space.mpr ⟨D.disc _ p.property h,fun q hq eq => ?_⟩
  subst z
  exact (apart D p q hq (fun e => ne (by rw [e]))).not_ge h

def rim (D : Setup E N r) (p : N) : C(Circle,space E N) where
  toFun z := ⟨(p.val:ℂ) - Complex.I * r * (z:ℂ), by
    have d : dist ((p.val:ℂ) - Complex.I * r * (z:ℂ)) (p.val:ℂ) = r := by
      simp [abs_of_pos D.pos]
    exact punctured D p (mem_closedBall.mpr d.le) (dist_pos.mp (d.symm ▸ D.pos))⟩
  continuous_toFun := by fun_prop

lemma bottom (D : Setup E N r) (p : N) : ((rim D p 1).val).im < 0 := by
  change ((p.val:ℂ) - Complex.I * r * ((1:Circle):ℂ)).im < 0
  simp [D.pos]

def lower (E : Set ℂ) := E ∩ {z | z.im < 0}

lemma convex_lower (h : Strip E) : Convex ℝ (lower E) :=
  h.convex.inter (convex_halfSpace_lt Complex.imLm.isLinear _)

def leg (D : Setup E N r) {x y : space E N} (hx : x.val.im < 0) (hy : y.val.im < 0) :
    Path x y where
  toFun t := ⟨Path.segment x.val y.val t, by
    have h := (convex_lower D.toStrip).segment_subset (show x.val ∈ lower E from ⟨x.property.1,hx⟩)
      (show y.val ∈ lower E from ⟨y.property.1,hy⟩)
    rw [← Path.range_segment] at h
    exact below (h ⟨t,rfl⟩).1 (h ⟨t,rfl⟩).2⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Path.segment _ _).source
  target' := Subtype.ext (Path.segment _ _).target

def lap (D : Setup E N r) (p : N) : Path (rim D p 1) (rim D p 1) :=
  (film 1 (-1)).map (rim D p).continuous

def gamma (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) (p : N) : Path b b :=
  let l := leg D hb (bottom D p)
  l.trans ((lap D p).trans l.symm)

def gen (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) (p : N) :=
  cls (gamma D b hb p)


/-- The slit strip. At a nail's abscissa only the lower half remains. -/
def clear (E : Set ℂ) (N : Finset ℝ) : Set (space E N) :=
  {z | ∀ p ∈ N, z.val.re = p → z.val.im < 0}

lemma leg_lower (D : Setup E N r) {x y : space E N} (hx : x.val.im < 0) (hy : y.val.im < 0)
    (t : I) : (leg D hx hy t).val ∈ lower E := by
  have h := (convex_lower D.toStrip).segment_subset (show x.val ∈ lower E from ⟨x.property.1,hx⟩)
    (show y.val ∈ lower E from ⟨y.property.1,hy⟩)
  rw [← Path.range_segment] at h
  exact h ⟨t,rfl⟩

lemma lower_sub (E : Set ℂ) (N : Finset ℝ) : lower E ⊆ space E N :=
  fun _ h => below h.1 h.2


end
end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared
