import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Four

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Six
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Angles

variable {N : ℂ → ℝ} {u v : ℂ}

/-- The affine regular hexagon in the two given directions. -/
def hex (u v : ℂ) := convexHull ℝ ({u,v,v-u,-u,-v,-(v-u)} : Set ℂ)

def points (u v : ℂ) : ℕ → ℂ
  | 0 => u
  | 1 => v
  | 2 => v-u
  | 3 => -u
  | 4 => -v
  | 5 => -(v-u)
  | _ => u

lemma hull_points (u v : ℂ) : hull 6 (points u v) = hex u v := by
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i ≤ 6 at hi
    interval_cases i <;> simp [points]
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,by norm_num,rfl⟩
    · exact ⟨1,by norm_num,rfl⟩
    · exact ⟨2,by norm_num,rfl⟩
    · exact ⟨3,by norm_num,rfl⟩
    · exact ⟨4,by norm_num,rfl⟩
    · exact ⟨5,by norm_num,rfl⟩

lemma flip (u v : ℂ) : hex v u = hex u v := by
  unfold hex
  congr 1
  ext
  rw [show u-v = -(v-u) by abel, neg_neg]
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

def angles (a b c : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => a+π
  | 4 => b+π
  | 5 => c+π
  | _ => a+2*π

/-- The extra direction v − u comes between v and −u. -/
lemma order (d : 0 < det u v) : ∃ t, Turn 6 t ∧ ∀ i ≤ 6, Ray (t i) (points u v i) := by
  have ra := ray_arg (x := u) (by intro e; simp [e,det] at d)
  obtain ⟨b,⟨l,r⟩,rb⟩ := Angles.next ra d
  have e : det u (v-u) = det u v := by simp only [det, Complex.sub_re,Complex.sub_im]; ring
  obtain ⟨c,⟨s,t⟩,rc⟩ := Angles.next (y := v-u) ra (by rw [e]; exact d)
  have bc : b < c := by
    by_contra! h
    have low := Angles.nonneg rc rb h (by linarith)
    rw [show det (v-u) v = -det u v by simp only [det,Complex.sub_re,Complex.sub_im]; ring] at low
    linarith
  refine ⟨angles u.arg b c,⟨?_,rfl⟩,?_⟩
  · intro i hi j hj ij
    change i ≤ 6 at hi
    change j ≤ 6 at hj
    interval_cases i <;> interval_cases j <;> first | omega | simp only [angles]; linarith
  · intro i hi
    interval_cases i
    · exact ra
    · exact rb
    · exact rc
    · exact ra.neg
    · exact rb.neg
    · exact rc.neg
    · simpa only [Ray,angles,points,dir_per u.arg] using ra

lemma perimeter (h : IsNorm ℝ N) (hu : N u = 1) (hv : N v = 1) (hw : N (v-u) = 1) :
    travel N 6 (points u v) = 6 := by
  simp only [travel,Finset.sum_range_succ,Finset.sum_range_zero,points]
  rw [show v-u-v = -u by abel,show -u-(v-u) = -v by abel,show -v - -u = -(v-u) by abel,
      show -(v-u) - -v = u by abel,show u - -(v-u) = v by abel]
  simp only [h.neg,hu,hv,hw]
  norm_num

lemma realization (h : IsNorm ℝ N) (hu : N u = 1) (hv : N v = 1) (hw : N (v-u) = 1)
    (d : 0 < det u v) :
    ∃ t, Turn 6 t ∧ travel N 6 (Shared.unit N ∘ t) = 6 ∧ hull 6 (Shared.unit N ∘ t) = hex u v := by
  obtain ⟨t,ord,rays⟩ := order d
  obtain ⟨e,f⟩ := Lists.agree h rays (by
    intro i hi
    interval_cases i <;> simp only [points,h.neg,hu,hv,hw])
  exact ⟨t,ord,e.trans (perimeter h hu hv hw),f.trans (hull_points _ _)⟩

/-- Step 6. Travel along the positive half of the unit circle from u. -/
theorem partner (h : IsNorm ℝ N) (hu : N u = 1) :
    ∃ v, N v = 1 ∧ N (v-u) = 1 ∧ 0 < det u v := by
  let f : ℝ → ℝ := fun t => N (Shared.unit N t-u)
  have con : Continuous f := (continuous_norm h).comp ((unit_radial h).cont.sub continuous_const)
  have l : f u.arg = 0 := by simp [f,unit_arg h hu,h.zero]
  have r : f (u.arg+π) = 2 := by
    unfold f
    rw [unit_pi h,unit_arg h hu,show -u - u = -((2:ℝ) • u) by rw [two_smul]; abel,
      h.neg,homogeneous h (by norm_num : (0:ℝ) ≤ 2),hu,mul_one]
  obtain ⟨t,⟨ht,ht'⟩,eq⟩ := intermediate_value_Icc (show u.arg ≤ u.arg + π from
    le_add_of_nonneg_right Real.pi_pos.le) con.continuousOn (show (1:ℝ) ∈ Icc (f u.arg) (f (u.arg+π)) by
      rw [l,r]; constructor <;> norm_num)
  refine ⟨_,unit_norm h t,eq,Angles.pos (ray_arg ?_) ((unit_radial h).ray t) ?_ ?_⟩
  · intro e; rw [e,h.zero] at hu; exact zero_ne_one hu
  · exact lt_of_le_of_ne ht (by intro e; rw [e,eq] at l; norm_num at l)
  · exact lt_of_le_of_ne ht' (by intro e; rw [e,r] at eq; norm_num at eq)

theorem lower (h : IsNorm ℝ N) : 6 ≤ circumference N := by
  obtain ⟨v,hv,hw,d⟩ := partner h (unit_norm h 0)
  obtain ⟨t,ord,e,_⟩ := realization h (unit_norm h 0) hv hw d
  exact le_csSup (s := lengths N) ⟨8,fun _ => Four.every h⟩ ⟨6,t,ord,e⟩

/-- The oblique coordinates support the six points, so they really are
on the boundary whenever the given hexagon is the ball. -/
lemma boundary (h : IsNorm ℝ N) (d : det u v ≠ 0) (e : ball N = hex u v) :
    N u = 1 ∧ N v = 1 ∧ N (v-u) = 1 := by
  obtain ⟨aa,ab,ba,bb⟩ := values d
  have x : ∀ z ∈ ball N, |first u v z| ≤ 1 := by
    rw [e]
    apply Four.abs_hull
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [aa,ab]
  have y : ∀ z ∈ ball N, |second u v z| ≤ 1 := by
    rw [e]
    apply Four.abs_hull
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ba,bb]
  exact ⟨Lists.of_ball h (by rw [e]; apply subset_convexHull ℝ; simp) (Four.support_both _ x aa).1,
    Lists.of_ball h (by rw [e]; apply subset_convexHull ℝ; simp) (Four.support_both _ y bb).1,
    Lists.of_ball h (by rw [e]; apply subset_convexHull ℝ; simp)
      (Four.support_both _ y (x := v-u) (by rw [map_sub,bb,ba,sub_zero])).1⟩

lemma oriented (h : IsNorm ℝ N) (d : 0 < det u v) (e : ball N = hex u v) :
    circumference N = 6 := by
  obtain ⟨hu,hv,hw⟩ := boundary h d.ne' e
  obtain ⟨t,ord,len,eq⟩ := realization h hu hv hw d
  exact (Lists.polygon_ball h ord (e.trans eq.symm)).trans len

theorem six (h : IsNorm ℝ N) (d : det u v ≠ 0) (e : ball N = hex u v) :
    circumference N = 6 := by
  rcases d.lt_or_gt with lo | hi
  · exact oriented (u := v) (v := u) h (by rw [swap]; linarith) (by rw [flip,e])
  · exact oriented h hi e

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Six
