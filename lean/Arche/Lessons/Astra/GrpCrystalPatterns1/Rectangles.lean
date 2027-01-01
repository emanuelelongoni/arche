import Arche.Lessons.Astra.GrpCrystalPatterns1.Papers

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Rectangles
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Papers Lattices

def width (t : Bool) : ℝ := if t then 1/2 else 1
def flipY (t : Bool) (y : ℝ) : ℝ := if t then -y else y
def block (t : Bool) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ width t ∧ -(1/2) ≤ z.im ∧ z.im ≤ 1/2}

/-- The bottom is glued to the top by translation. The left edge is
glued to the right by translation or by a glide, respectively. -/
def sides {t : Bool} (x y : block t) : Prop :=
  (x.val.re = y.val.re ∧ x.val.im = -(1/2) ∧ y.val.im = 1/2) ∨
  (x.val.re = 0 ∧ y.val.re = width t ∧ y.val.im = flipY t x.val.im)

abbrev glue (t : Bool) := Relation.EqvGen.setoid (sides (t := t))
abbrev Model (t : Bool) := Quotient (glue t)
abbrev Torus := Model false
abbrev KleinBottle := Model true

def point {t : Bool} (x : block t) : Model t := Quotient.mk _ x

variable {t : Bool} {x y : block t}

lemma width_pos (t : Bool) : 0 < width t := by cases t <;> norm_num [width]
lemma width_le (t : Bool) : width t ≤ 1 := by cases t <;> norm_num [width]

lemma compact (t : Bool) : IsCompact (block t) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 2)).subset
    rintro z ⟨l,r,a,b⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have w := abs_le.mpr (And.intro a b)
    have h := r.trans (width_le t)
    have m := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg l] at m
    linarith

lemma same (h : sides x y) : fold (plane t) x.1 = fold (plane t) y.1 := by
  rcases h with ⟨p,q,d⟩|⟨p,q,d⟩
  · have e : y.1 = Complex.I + x.1 := by
      apply Complex.ext
      · simp [p]
      · simp only [Complex.add_im,d,q,Complex.I_im]; norm_num
    rw [e]; exact Papers.shift _ _ sqI
  · cases t
    · have e : y.1 = 1 + x.1 := by
        apply Complex.ext <;> simp [p,q,d,width,flipY]
      rw [e]; exact Papers.shift _ _ sq1
    · have e : y.1 = 1/2 + conj x.1 := by
        apply Complex.ext <;> norm_num [p,q,d,width,flipY]
      rw [e]; exact glide_move _

lemma identified (h : Relation.EqvGen sides x y) :
    fold (plane t) x.1 = fold (plane t) y.1 := by
  induction h with
  | rel _ _ p => exact same p
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

def project (t : Bool) : Model t → Paper (plane t) :=
  Quotient.lift (fun z => fold (plane t) z.1) (fun _ _ h => identified h)

lemma cont (t : Bool) : Continuous (project t) :=
  ((fold_quot (plane t)).continuous.comp continuous_subtypeVal).quotient_lift _

lemma reduce (t : Bool) (z : ℂ) : ∃ w : ℂ,
    0 ≤ w.re ∧ w.re ≤ 1 ∧ -(1/2) ≤ w.im ∧ w.im ≤ 1/2 ∧
    fold (plane t) w = fold (plane t) z := by
  let i := ⌊z.re⌋
  let j := ⌊z.im+1/2⌋
  let v : ℂ := (i:ℂ)+j*Complex.I
  have p : v ∈ L .square := by simpa [P,Q,v] using comb .square i j
  have w : fold (plane t) (z-v) = fold (plane t) z := by
    simpa using Papers.shift t (z-v) p
  refine ⟨z-v,?_,?_,?_,?_,w⟩ <;> simp [v,i,j] <;>
    linarith [Int.fract_lt_one z.re,Int.floor_le z.re,Int.lt_floor_add_one z.re,Int.floor_le (z.im+1/2),
      Int.lt_floor_add_one (z.im+1/2)]

lemma onto (t : Bool) : Function.Surjective (project t) := by
  intro u
  obtain ⟨z,rfl⟩ := fold_surj _ u
  obtain ⟨w,p,q,a,b,e⟩ := reduce t z
  cases t
  · exact ⟨point ⟨w,p,q,a,b⟩,e⟩
  · by_cases s : w.re ≤ 1/2
    · exact ⟨point ⟨w,p,s,a,b⟩,e⟩
    · let v := conj (w-1/2)
      have m : v ∈ block true := by
        refine ⟨?_,?_,?_,?_⟩ <;> norm_num [v,width] <;> linarith
      refine ⟨point ⟨v,m⟩,?_⟩
      change fold (plane true) v = _
      rw [glide_move v,show 1/2 + conj v = w by unfold v; rw [starRingEnd_self_apply]; abel]
      exact e

end Arche.Lessons.Astra.GrpCrystalPatterns1.Rectangles
