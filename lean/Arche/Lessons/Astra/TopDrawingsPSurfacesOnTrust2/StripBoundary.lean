import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Shared

/-! Rotation on a clamped frame split at the corners of a net. A vertical side may collapse to one point. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripBoundary

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds Shared
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open Band
variable (s : Band)

def start : Fin 4 → ℂ :=
  ![(⟨s.a,s.c⟩ : ℂ),⟨s.b,s.c⟩,⟨s.b,s.d⟩,⟨s.a,s.d⟩]
def stop : Fin 4 → ℂ :=
  ![(⟨s.b,s.c⟩ : ℂ),⟨s.b,s.d⟩,⟨s.a,s.d⟩,⟨s.a,s.c⟩]
def run (j : Fin 4) (t : ℝ) := start s j + t * (stop s j - start s j)

lemma travel (j : Fin 4) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc (s.lo j) (s.hi j)) ∧
      φ 0 = s.lo j ∧ φ 1 = s.hi j ∧ ∀ t ∈ Icc (0:ℝ) 1, s.pull (run s j t) = s.pt j (φ t) := by
  have clamp (a b : ℝ) (ab : a ≤ b) (x : ℝ) :
      max a (min b x) ∈ Icc a b := ⟨le_max_left _ _,max_le ab (min_le_left _ _)⟩
  have lo (h : ℝ) (hh : h ∈ Icc s.a s.b) :
      max s.a (min s.b h) = h := by rw [min_eq_right hh.2,max_eq_right hh.1]
  obtain ⟨cl,lu,ud⟩ := s.bounds _ s.left
  obtain ⟨cl',lu',ud'⟩ := s.bounds _ s.right
  fin_cases j
  · have m : MapsTo (fun t => s.a + t * (s.b-s.a)) (Icc (0:ℝ) 1) (Icc s.a s.b) := by
      intro t ht
      dsimp
      constructor <;> nlinarith [ht.1,ht.2,s.ab]
    refine ⟨_,by fun_prop,m,by simp [Band.lo],by simp [hi],?_⟩
    intro t ht
    have e : run s 0 t = (⟨s.a + t * (s.b-s.a),s.c⟩ : ℂ) := by
      apply Complex.ext <;> simp [run,start,stop]
    obtain ⟨h,k,_⟩ := s.bounds _ (m ht)
    refine (congrArg s.pull e).trans ?_
    simp only [Strip.pull,Strip.base,lo _ (m ht),min_eq_right (h.trans k), max_eq_left h]
    rfl
  · let φ := fun t : ℝ => max (s.l s.b) (min (s.u s.b) (s.c + t*(s.d-s.c)))
    refine ⟨φ,by unfold φ; fun_prop,fun _ _ => clamp _ _ lu' _,?_,?_,?_⟩
    · simp [φ,Band.lo,min_eq_right (cl'.trans lu'),max_eq_left cl']
    · simp [φ,hi,min_eq_left ud',max_eq_right lu']
    intro t _
    have e : run s 1 t = (⟨s.b,s.c + t * (s.d-s.c)⟩ : ℂ) := by
      apply Complex.ext <;> simp [run,start,stop]
    refine (congrArg s.pull e).trans ?_
    simp only [Strip.pull,Strip.base,lo _ s.right]
    rfl
  · have m : MapsTo (fun t => -(s.b + t * (s.a-s.b))) (Icc (0:ℝ) 1) (Icc (-s.b) (-s.a)) := by
      intro t ht
      dsimp
      constructor <;> nlinarith [ht.1,ht.2,s.ab]
    refine ⟨_,by fun_prop,m,by simp [Band.lo],by simp [hi],?_⟩
    intro t ht
    have e : run s 2 t = (⟨s.b + t * (s.a-s.b),s.d⟩ : ℂ) := by
      apply Complex.ext <;> simp [run,start,stop]
    have h : s.b + t * (s.a-s.b) ∈ Icc s.a s.b :=
      ⟨neg_le_neg_iff.mp (m ht).2,neg_le_neg_iff.mp (m ht).1⟩
    obtain ⟨_,k,l⟩ := s.bounds _ h
    refine (congrArg s.pull e).trans ?_
    simp only [Strip.pull,Strip.base,lo _ h,min_eq_left l,max_eq_right k]
    simp [pt]
  · let φ := fun t : ℝ => -(max (s.l s.a) (min (s.u s.a) (s.d + t*(s.c-s.d))))
    refine ⟨φ,by unfold φ; fun_prop,?_,?_,?_,?_⟩
    · intro t _
      have h := clamp _ _ lu (s.d + t*(s.c-s.d))
      exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
    · simp [φ,Band.lo,min_eq_left ud,max_eq_right lu]
    · simp [φ,hi,min_eq_right (cl.trans lu),max_eq_left cl]
    intro t _
    have e : run s 3 t = (⟨s.a,s.d + t * (s.c-s.d)⟩ : ℂ) := by
      apply Complex.ext <;> simp [run,start,stop]
    refine (congrArg s.pull e).trans ?_
    simp only [Strip.pull,Strip.base,lo _ s.left]
    simp [pt,φ]

lemma frame_rim : MapsTo s.border (Icc (0:ℝ) 4) s.rim := by
  intro t ht
  refine ⟨s.mem _,fun h => ?_⟩
  have e := s.restrict h
  have k := s.core h
  simp only [Strip.border,Function.comp_apply,e] at k
  exact (frame_mem s.ab.le s.cd.le ht).2 k

lemma side {g : ℂ → ℂ} (cg : ContinuousOn g s.rim) (ng : ∀ z ∈ s.rim, g z ≠ 0)
    (j : Fin 4) (D : s.Division j) :
    ∑ i : Fin D.n, rot (g ∘ s.pt j) (D.cut i) (D.cut (i.val+1)) =
      seg (g ∘ s.pull) (start s j) (stop s j) := by
  have c := cg.comp (s.path j) (s.along j)
  have n : ∀ t ∈ Icc (s.lo j) (s.hi j), (g ∘ s.pt j) t ≠ 0 :=
    fun t ht => ng _ (s.along j ht)
  obtain ⟨θ,hθ⟩ := pathAngle c n
  obtain ⟨φ,cφ,m,a,b,e⟩ := travel s j
  calc
    _ = ∑ i : Fin D.n, (θ (D.cut (i.val+1)) - θ (D.cut i)) / (2 * Real.pi) :=
      Finset.sum_congr rfl fun i _ =>
        rot_along n hθ (φ := id) (D.inc _ i.isLt).le continuousOn_id (D.sub i)
    _ = rot (g ∘ s.pt j) (s.lo j) (s.hi j) := by
      rw [← Finset.sum_div,rot_eq (s.order j) n hθ]
      have h := Finset.sum_range_sub (fun i => θ (D.cut i)) D.n
      rw [← Fin.sum_univ_eq_sum_range,D.start,D.stop] at h
      rw [h]
    _ = _ := by
      rw [← rot_comp (s.order j) zero_le_one c n cφ m a b]
      exact rot_congr fun t ht => congrArg g (e t ht).symm

theorem pieces {g : ℂ → ℂ} (cg : ContinuousOn g s.rim) (ng : ∀ z ∈ s.rim, g z ≠ 0)
    (C : s.Cuts) :
    ∑ i : s.Occ C, rot (g ∘ (s.part C i).line) (s.part C i).a (s.part C i).b =
      rot (g ∘ s.border) 0 4 := by
  have c : Continuous s.border := s.cont.comp (continuous_frame _ _ _ _)
  have h := frame_sum (a := s.a) (b := s.b) (c := s.c) (d := s.d) (g := g ∘ s.pull)
    (cg.comp c.continuousOn (frame_rim s)) (fun _ ht => ng _ (frame_rim s ht))
  refine Eq.trans ?_ h.symm
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ j : Fin 4, seg (g ∘ s.pull) (start s j) (stop s j) :=
      Finset.sum_congr rfl fun j _ => side s cg ng j (C j)
    _ = _ := by rw [Fin.sum_univ_four]; rfl

structure Data where
  v : s.Field
  w : s.Field
  G : ℂ → Winds.M
  cg : ContinuousOn G s.region
  pg : ∀ z ∈ s.region, (G z).PosDef

namespace Data
variable {s : Band} (D : Data s)

def Q (z : ℂ) := q (D.G z) (D.v.v z) (D.w.v z)

lemma nz (f : s.Field) (z : ℂ) (hz : z ∈ s.rim) : f.v z ≠ 0 :=
  fun e => hz.2 (f.interior z ((f.zeros z).mpr ⟨hz.1,e⟩))

def arc (p : s.Segment) : Arc where
  a := p.a
  b := p.b
  ab := p.ab.le
  G := D.G ∘ p.line
  v := D.v.v ∘ p.line
  w := D.w.v ∘ p.line
  cg := D.cg.comp p.cont (fun _ ht => (p.on_rim ht).1)
  pg := fun _ ht => D.pg _ (p.on_rim ht).1
  cv := D.v.cv.comp p.cont (fun _ ht => (p.on_rim ht).1)
  nv := fun _ ht => nz D.v _ (p.on_rim ht)
  cw := D.w.cv.comp p.cont (fun _ ht => (p.on_rim ht).1)
  nw := fun _ ht => nz D.w _ (p.on_rim ht)

theorem face_sum (C : s.Cuts) :
    (∑ i : s.Occ C, rot (D.arc (s.part C i)).Q (s.part C i).a (s.part C i).b) =
      (∑ z ∈ D.v.Z, D.v.N z) - ∑ z ∈ D.w.Z, D.w.N z := by
  have c : Continuous s.border := s.cont.comp (continuous_frame _ _ _ _)
  have m : MapsTo s.border (Icc (0:ℝ) 4) s.region := fun _ ht => (frame_rim s ht).1
  have cl : s.border 0 = s.border 4 := congrArg s.pull frame_closed
  have h : ContinuousOn D.Q s.rim :=
    ((act_cont_on (root_cont D.cg D.pg) D.v.cv).mul
      (Complex.continuous_conj.comp_continuousOn
        (act_cont_on (root_cont D.cg D.pg) D.w.cv))).mono sdiff_subset
  have n : ∀ z ∈ s.rim, D.Q z ≠ 0 :=
    fun z hz => q_ne (D.pg z hz.1) (nz D.v z hz) (nz D.w z hz)
  refine (pieces s h n C).trans ?_
  rw [← s.local_sum D.v,← s.local_sum D.w]
  exact difference (by norm_num : (0:ℝ) ≤ 4) (D.cg.comp c.continuousOn m)
    (fun _ ht => D.pg _ (m ht)) (congrArg D.G cl) (D.v.cv.comp c.continuousOn m)
    (fun _ ht => nz D.v _ (frame_rim s ht)) (congrArg D.v.v cl) (D.w.cv.comp c.continuousOn m)
    (fun _ ht => nz D.w _ (frame_rim s ht)) (congrArg D.w.v cl)
end Data

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripBoundary
