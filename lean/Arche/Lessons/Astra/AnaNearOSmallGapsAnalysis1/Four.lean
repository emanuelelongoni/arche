import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Lists

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Four
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Angles

variable {N : ℂ → ℝ} {a b x y u v : ℂ}

def quad (a b : ℂ) : ℕ → ℂ
  | 0 => a
  | 1 => b
  | 2 => -a
  | 3 => -b
  | _ => a

def diamond (a b : ℂ) := convexHull ℝ ({a,b,-a,-b} : Set ℂ)

lemma hull_quad (a b : ℂ) : hull 4 (quad a b) = diamond a b := by
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i ≤ 4 at hi
    interval_cases i <;> simp [quad]
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by norm_num,rfl⟩
    · exact ⟨1,by norm_num,rfl⟩
    · exact ⟨2,by norm_num,rfl⟩
    · exact ⟨3,by norm_num,rfl⟩

lemma swap_diamond (a b : ℂ) : diamond b a = diamond a b := by
  unfold diamond
  congr 1
  ext
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

lemma support_outside {C : Set ℂ} (L : ℂ →ₗ[ℝ] ℝ) (le : ∀ z ∈ C, L z ≤ 1) (eq : L x = 1) :
    x ∉ interior C := by
  intro hi
  have ct : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
  have mem : C ∈ 𝓝 ((1:ℝ) • x) := by
    rw [one_smul]; exact mem_interior_iff_mem_nhds.mp hi
  have near : ∀ᶠ r : ℝ in 𝓝[>] 1, r ∈ Ioi (1:ℝ) ∧ r • x ∈ C :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ct.continuousAt.preimage_mem_nhds mem))
  obtain ⟨r,hr,inC⟩ := near.exists
  have e := le _ inC
  rw [map_smul,smul_eq_mul,eq,mul_one] at e
  exact (mem_Ioi.mp hr).not_ge e

lemma support_both {C : Set ℂ} (L : ℂ →ₗ[ℝ] ℝ) (le : ∀ z ∈ C, |L z| ≤ 1)
    (eq : L x = 1) : x ∉ interior C ∧ -x ∉ interior C := by
  refine ⟨support_outside L (fun z hz => (le_abs_self _).trans (le z hz)) eq,
    support_outside (-L) (fun z hz => ?_) ?_⟩
  · exact (neg_le_abs _).trans (le z hz)
  · simp [eq]

lemma abs_hull {S : Set ℂ} (L : ℂ →ₗ[ℝ] ℝ) (le : ∀ z ∈ S, |L z| ≤ 1) :
    ∀ z ∈ convexHull ℝ S, |L z| ≤ 1 := by
  intro z hz
  have low := convexHull_min (show S ⊆ {w | -1 ≤ L w} from fun w hw => (abs_le.mp (le w hw)).1)
    (convex_halfSpace_ge L.isLinear (-1))
  have high := convexHull_min (show S ⊆ {w | L w ≤ 1} from fun w hw => (abs_le.mp (le w hw)).2)
    (convex_halfSpace_le L.isLinear 1)
  exact abs_le.mpr ⟨low hz,high hz⟩

lemma bound (L : ℂ →ₗ[ℝ] ℝ) (u : |L a| ≤ 1) (v : |L b| ≤ 1) :
    ∀ z ∈ diamond a b, |L z| ≤ 1 := by
  apply abs_hull
  intro z hz
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> simp [u,v]

lemma inside (d : det a b ≠ 0) : (0:ℂ) ∈ interior (diamond a b) := by
  apply Lists.surrounds (convex_convexHull ℝ _) d <;> apply subset_convexHull ℝ <;> simp

lemma corners (d : det a b ≠ 0) :
    a ∉ interior (diamond a b) ∧ -a ∉ interior (diamond a b) ∧
    b ∉ interior (diamond a b) ∧ -b ∉ interior (diamond a b) := by
  obtain ⟨aa,ab,ba,bb⟩ := values d
  have x := support_both (first a b)
    (bound (a := a) (b := b) _ (by simp [aa]) (by simp [ab])) aa
  have y := support_both (second a b)
    (bound (a := a) (b := b) _ (by simp [ba]) (by simp [bb])) bb
  exact ⟨x.1,x.2,y⟩

def angles (s t : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => t
  | 2 => s+π
  | 3 => t+π
  | _ => s+2*π

lemma around (d : 0 < det a b) : ∃ t, Polygon 4 t (quad a b) := by
  have ha : a ≠ 0 := by intro e; simp [det,e] at d
  have ra := ray_arg ha
  obtain ⟨t,⟨l,r⟩,rb⟩ := Angles.next ra d
  refine ⟨angles a.arg t,⟨⟨?_,rfl⟩,?_,rfl,?_,?_⟩⟩
  · intro i hi j hj ij
    change i ≤ 4 at hi
    change j ≤ 4 at hj
    interval_cases i <;> interval_cases j <;> first | omega | simp only [angles]; linarith
  · intro i hi
    interval_cases i
    · exact ra
    · exact rb
    · exact ra.neg
    · exact rb.neg
    · simpa only [Ray,angles,quad,dir_per a.arg] using ra
  · rw [hull_quad]; exact inside d.ne'
  · intro i hi
    obtain ⟨u,v,w,q⟩ := corners d.ne'
    rw [hull_quad]
    interval_cases i
    · exact u
    · exact w
    · exact v
    · exact q
    · exact u

lemma perimeter (h : IsNorm ℝ N) (a b : ℂ) :
    travel N 4 (quad a b) = 2*N (b-a)+2*N (a+b) := by
  simp only [travel,Finset.sum_range_succ,Finset.sum_range_zero,quad]
  rw [show -a-b = -(a+b) by abel,show -b - -a = -(b-a) by abel,
    sub_neg_eq_add, h.neg,h.neg]
  ring

/-- The oblique coordinate square lies in the convex hull of its four corners. -/
lemma square {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (u v : ℂ) :
    s • u + t • v ∈ diamond (u-v) (u+v) := by
  let C := diamond (u-v) (u+v)
  have cv : Convex ℝ C := convex_convexHull ℝ _
  have l : -u + t • v ∈ C := by
    refine Lists.between cv ?_ ?_ ht
    · rw [show -u - v = -(u+v) by abel]; apply subset_convexHull ℝ; simp
    · rw [show -u + v = -(u-v) by abel]; apply subset_convexHull ℝ; simp
  have r : u + t • v ∈ C := by
    refine Lists.between cv ?_ ?_ ht <;> apply subset_convexHull ℝ <;> simp
  change s • u + t • v ∈ C
  rw [add_comm (s • u)]
  refine Lists.between cv ?_ ?_ hs
  · rw [sub_eq_add_neg,add_comm (t • v)]; exact l
  · rw [add_comm (t • v)]; exact r

lemma rect_det (u v : ℂ) : det (u-v) (u+v) = 2*det u v := by
  simp only [det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

lemma rect_perim (h : IsNorm ℝ N) (hu : N u = 1) (hv : N v = 1) :
    travel N 4 (quad (u-v) (u+v)) = 8 := by
  rw [perimeter h, show u+v-(u-v) = (2:ℝ) • v by rw [two_smul]; abel,
    show u-v+(u+v) = (2:ℝ) • u by rw [two_smul]; abel,
    homogeneous h (by norm_num : (0:ℝ) ≤ 2), homogeneous h (by norm_num : (0:ℝ) ≤ 2), hu,hv]
  norm_num

/-- Step 5. Maximize the oriented determinant on the two copies of S.
Changing a sign also bounds its absolute value. -/
theorem largest (h : IsNorm ℝ N) :
    ∃ u v, N u = 1 ∧ N v = 1 ∧ 0 < det u v ∧
      ∀ x y, N x = 1 → N y = 1 → |det x y| ≤ det u v := by
  obtain ⟨x,y,hx,hy,d⟩ := Lists.anchors h
  have comp := (sphere_compact h).prod (sphere_compact h)
  let f : ℂ × ℂ → ℝ := fun z => det z.1 z.2
  have cont : Continuous f := by unfold f det; fun_prop
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,high⟩ := comp.exists_isMaxOn ⟨(x,y),hx,hy⟩ cont.continuousOn
  have m (a b) (ha : N a = 1) (hb : N b = 1) : det a b ≤ det u v := high (show
    (a,b) ∈ sphere N ×ˢ sphere N from ⟨ha,hb⟩)
  refine ⟨u,v,hu,hv,d.trans_le (m x y hx hy),fun a b ha hb => abs_le.mpr ⟨?_,m a b ha hb⟩⟩
  rw [swap a b]
  exact neg_le_neg (m b a hb ha)

lemma ball_bound (h : IsNorm ℝ N) (L : ℂ →ₗ[ℝ] ℝ)
    (bound : ∀ z, N z = 1 → |L z| ≤ 1) (hx : x ∈ ball N) : |L x| ≤ 1 := by
  by_cases z : x = 0
  · simp [z]
  have p := h.pos z
  have m := bound ((N x)⁻¹ • x) (by
    rw [homogeneous h (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne'])
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p,mul_one] at m
  exact m.trans hx

theorem enclosing (h : IsNorm ℝ N) :
    ∃ u v : ℂ, N u = 1 ∧ N v = 1 ∧ 0 < det u v ∧
      (∀ x y, N x = 1 → N y = 1 → |det x y| ≤ det u v) ∧
      ball N ⊆ diamond (u-v) (u+v) ∧ travel N 4 (quad (u-v) (u+v)) = 8 := by
  obtain ⟨u,v,hu,hv,d,m⟩ := largest h
  refine ⟨u,v,hu,hv,d,m,?_,rect_perim h hu hv⟩
  intro z hz
  have x : |first u v z| ≤ 1 := by
    refine ball_bound h _ (fun w hw => ?_) hz
    rw [first_apply,abs_div,abs_of_pos d,div_le_one d]
    exact m _ _ hw hv
  have y : |second u v z| ≤ 1 := by
    refine ball_bound h _ (fun w hw => ?_) hz
    rw [second_apply,abs_div,abs_of_pos d,div_le_one d]
    exact m _ _ hu hw
  exact (basis d.ne' z) ▸ square x y u v

lemma every (h : IsNorm ℝ N) {r : ℝ} (hr : r ∈ lengths N) : r ≤ 8 := by
  obtain ⟨u,v,_,_,d,_,sub,e⟩ := enclosing h
  obtain ⟨t,P⟩ := around (a := u-v) (b := u+v) (by rw [rect_det]; positivity)
  exact (Lists.upper h P (by rw [hull_quad]; exact sub) hr).trans_eq e

theorem upper (h : IsNorm ℝ N) : circumference N ≤ 8 :=
  csSup_le (Lists.nonempty h) (fun _ => every h)

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Four
