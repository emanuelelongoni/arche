import Arche.Lessons.Morse.TreeSpace
import Arche.Lessons.Simplicial.CircleClass

/-! The space of a complex near the three edges of a triangle that is not filled and meets no other
simplex: this part is a component, and it is a circle (used for
top.simplicial.false-homology.witness). -/
noncomputable section
namespace Arche.Lessons.Simplicial.TriangleSpace
open Finset Metric
open Chains (Complex)
open Morse.Space (space)
open CircleClass (S1)

variable {V : Type} [Fintype V] [DecidableEq V] {K : Complex V}

/-- `a, b, c` are the vertices of a triangle whose edges lie in `K`, but not the triangle itself, and
every other simplex has no vertex in common with it. -/
structure Triangle (K : Complex V) (a b c : V) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  edges : ({a,b} : Finset V) ∈ K.faces ∧ ({b,c} : Finset V) ∈ K.faces ∧ ({a,c} : Finset V) ∈ K.faces
  hollow : ({a,b,c} : Finset V) ∉ K.faces
  apart : ∀ s ∈ K.faces, s ⊆ {a,b,c} ∨ Disjoint s {a,b,c}

variable {a b c : V} (t : Triangle K a b c)

/-- The points of `|K|` on the three edges. -/
def part (K : Complex V) (a b c : V) : Set (space K) := {x | x.val a + x.val b + x.val c = 1}

include t in
lemma sumThree (x : V → ℝ) : ∑ v ∈ {a,b,c}, x v = x a + x b + x c := by
  rw [sum_insert (by simp [t.ab,t.ac]),sum_insert (by simp [t.bc]),sum_singleton,add_assoc]

include t in
/-- Each point of `|K|` lies on the three edges, or its three coordinates are 0. -/
lemma alternative (x : space K) : x ∈ part K a b c ∨ x.val a + x.val b + x.val c = 0 := by
  obtain ⟨_,total,s,hs,h⟩ := Morse.Space.memSpace.mp x.prop
  rw [part,Set.mem_ofPred_eq,← sumThree t]
  rcases t.apart s hs with g | g
  · left
    rw [← total]
    exact sum_subset (subset_univ _) fun v _ hv => h v fun k => hv (g k)
  · right
    exact sum_eq_zero fun v hv => h v fun k => disjoint_left.mp g k hv

include t in
/-- One of the three coordinates is 0, and all others outside the triangle are 0. -/
lemma onPart {x : space K} (hx : x ∈ part K a b c) :
    (x.val a = 0 ∨ x.val b = 0 ∨ x.val c = 0) ∧ ∀ v, v ≠ a → v ≠ b → v ≠ c → x.val v = 0 := by
  obtain ⟨pos,total,s,hs,h⟩ := Morse.Space.memSpace.mp x.prop
  constructor
  · by_contra g
    push Not at g
    refine t.hollow (K.down hs fun v hv => ?_)
    by_contra k
    have := h v k
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact g.1 this
    · exact g.2.1 this
    · exact g.2.2 this
  · intro v va vb vc
    have e : ∑ u ∈ insert v {a,b,c}, x.val u = x.val v + 1 := by
      rw [sum_insert (by simp [va,vb,vc]),sumThree t,show x.val a + x.val b + x.val c = 1 from hx]
    have le : ∑ u ∈ insert v {a,b,c}, x.val u ≤ 1 := by
      rw [← total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => pos u
    linarith [pos v]

/-- The point of the plane that belongs to a point on the edges, if the corners are `1`, `i` and
`-1-i`. -/
def plane (a b c : V) (x : V → ℝ) : ℂ := ⟨x a - x c,x b - x c⟩

include t in
lemma planeNe {x : space K} (hx : x ∈ part K a b c) : plane a b c x.val ≠ 0 := by
  intro h
  have re : x.val a - x.val c = 0 := congrArg Complex.re h
  have im : x.val b - x.val c = 0 := congrArg Complex.im h
  have : x.val a + x.val b + x.val c = 1 := hx
  rcases (onPart t hx).1 with g | g | g <;> linarith

/-- The smallest of the numbers `re z`, `im z` and `0`. -/
def low (z : ℂ) : ℝ := min (min z.re z.im) 0
/-- The sum of the numbers `re z`, `im z` and `0`, each less the smallest one. -/
def size (z : ℂ) : ℝ := z.re + z.im - 3 * low z

lemma lowLe (z : ℂ) : low z ≤ z.re ∧ low z ≤ z.im ∧ low z ≤ 0 :=
  ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _⟩

lemma lowEq (z : ℂ) : low z = z.re ∨ low z = z.im ∨ low z = 0 := by
  unfold low
  rcases min_choice (min z.re z.im) 0 with h | h
  · rw [h]
    rcases min_choice z.re z.im with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · exact .inr (.inr h)

lemma sizePos {z : ℂ} (hz : z ≠ 0) : 0 < size z := by
  obtain ⟨x,y,w⟩ := lowLe z
  by_contra h
  unfold size at h
  exact hz (Complex.ext (by simp; linarith) (by simp; linarith))

/-- The point on the edges in the direction `z`. -/
def back (a b c : V) (z : ℂ) (v : V) : ℝ :=
  if v = a then (z.re - low z) / size z else if v = b then (z.im - low z) / size z
    else if v = c then -low z / size z else 0

include t in
lemma backAt (z : ℂ) : back a b c z a = (z.re - low z) / size z ∧
    back a b c z b = (z.im - low z) / size z ∧ back a b c z c = -low z / size z := by
  simp [back,t.ab.symm,t.ac.symm,t.bc.symm]

include t in
lemma backMem {z : ℂ} (hz : z ≠ 0) : ∃ h : back a b c z ∈ space K,
    (⟨_,h⟩ : space K) ∈ part K a b c := by
  have p := sizePos hz
  obtain ⟨x,y,w⟩ := lowLe z
  obtain ⟨ha,hb,hc⟩ := backAt t z
  have three : back a b c z a + back a b c z b + back a b c z c = 1 := by
    rw [ha,hb,hc,← add_div,← add_div,div_eq_one_iff_eq p.ne']
    unfold size; ring
  have out (v : V) (hv : v ∉ ({a,b,c} : Finset V)) : back a b c z v = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at hv
    simp [back,hv]
  refine ⟨Morse.Space.memSpace.mpr ⟨fun v => ?_,?_,?_⟩,three⟩
  · unfold back
    split
    · exact div_nonneg (by linarith) p.le
    split
    · exact div_nonneg (by linarith) p.le
    split
    · exact div_nonneg (by linarith) p.le
    · exact le_rfl
  · rw [← three,← sumThree t]
    exact (sum_subset (subset_univ _) fun v _ hv => out v hv).symm
  · rcases lowEq z with h | h | h
    · refine ⟨_,t.edges.2.1,fun v hv => ?_⟩
      by_cases e : v = a
      · rw [e,ha,h,sub_self,zero_div]
      · exact out v (by simpa [e] using hv)
    · refine ⟨_,t.edges.2.2,fun v hv => ?_⟩
      by_cases e : v = b
      · rw [e,hb,h,sub_self,zero_div]
      · exact out v (by simpa [e] using hv)
    · refine ⟨_,t.edges.1,fun v hv => ?_⟩
      by_cases e : v = c
      · rw [e,hc,h,neg_zero,zero_div]
      · exact out v (by simpa [e] using hv)

lemma scale {r : ℝ} (hr : 0 < r) (z : ℂ) : low (r • z) = r * low z ∧ size (r • z) = r * size z := by
  have : low (r • z) = r * low z := by
    simp only [low,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    rw [mul_min_of_nonneg _ _ hr.le,mul_min_of_nonneg _ _ hr.le,mul_zero]
  refine ⟨this,?_⟩
  simp only [size,this,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

omit [Fintype V] in
/-- Only the direction matters. -/
lemma backScale {r : ℝ} (hr : 0 < r) (z : ℂ) : back a b c (r • z) = back a b c z := by
  funext v
  simp only [back,(scale hr z).1,(scale hr z).2,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [← mul_sub,← mul_sub,← mul_neg,mul_div_mul_left _ _ hr.ne',mul_div_mul_left _ _ hr.ne',
    mul_div_mul_left _ _ hr.ne']

include t in
lemma backPlane {x : space K} (hx : x ∈ part K a b c) : back a b c (plane a b c x.val) = x.val := by
  have three : x.val a + x.val b + x.val c = 1 := hx
  have pos := x.prop.1
  obtain ⟨zero,out⟩ := onPart t hx
  have l : low (plane a b c x.val) = -x.val c := by
    have : min (min (x.val a) (x.val b)) (x.val c) = 0 := by
      refine le_antisymm ?_ (le_min (le_min (pos a) (pos b)) (pos c))
      rcases zero with g | g | g
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans g.le
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans g.le
      · exact (min_le_right _ _).trans g.le
    have e : low (plane a b c x.val) = min (min (x.val a) (x.val b)) (x.val c) - x.val c := by
      simp only [low,plane]
      rw [← min_sub_sub_right,← min_sub_sub_right,sub_self]
    rw [e,this,zero_sub]
  have s : size (plane a b c x.val) = 1 := by
    rw [size,l]; simp only [plane]; linarith
  funext v
  unfold back
  rw [l,s]
  simp only [plane]
  split
  · next h => rw [h]; ring
  split
  · next h => rw [h]; ring
  split
  · next h => rw [h]; ring
  · next p q r => exact (out v p q r).symm

include t in
lemma planeBack {z : ℂ} : plane a b c (back a b c z) = (size z)⁻¹ • z := by
  obtain ⟨ha,hb,hc⟩ := backAt t z
  apply Complex.ext
  · simp only [plane,ha,hc,Complex.smul_re,smul_eq_mul]; ring
  · simp only [plane,hb,hc,Complex.smul_im,smul_eq_mul]; ring

/-- The three edges of a triangle form a circle: send each point to its direction from the centre. -/
def circle : part K a b c ≃ₜ S1 where
  toFun x := ⟨‖plane a b c x.val.val‖⁻¹ • plane a b c x.val.val,by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (planeNe t x.prop))⟩
  invFun z := ⟨⟨back a b c z.val,(backMem t (ne_zero_of_mem_unit_sphere z)).1⟩,
    (backMem t (ne_zero_of_mem_unit_sphere z)).2⟩
  left_inv x := Subtype.ext (Subtype.ext (by
    change back a b c (‖plane a b c x.val.val‖⁻¹ • plane a b c x.val.val) = x.val.val
    rw [backScale (inv_pos.mpr (norm_pos_iff.mpr (planeNe t x.prop))),backPlane t x.prop]))
  right_inv z := Subtype.ext (by
    have p := sizePos (ne_zero_of_mem_unit_sphere z)
    change ‖plane a b c (back a b c z.val)‖⁻¹ • plane a b c (back a b c z.val) = z.val
    rw [planeBack t,norm_smul,mem_sphere_zero_iff_norm.mp z.prop,mul_one,norm_inv,
      Real.norm_of_nonneg p.le,inv_inv,smul_smul,mul_inv_cancel₀ p.ne',one_smul])
  continuous_toFun := by
    have ev (v : V) : Continuous fun x : part K a b c => x.val.val v :=
      (continuous_apply v).comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have cp : Continuous fun x : part K a b c => plane a b c x.val.val := by
      have : (fun x : part K a b c => plane a b c x.val.val) = fun x =>
          ((x.val.val a - x.val.val c : ℝ) : ℂ) + ((x.val.val b - x.val.val c : ℝ) : ℂ) * Complex.I := by
        funext x
        exact (Complex.re_add_im (plane a b c x.val.val)).symm
      rw [this]
      exact (Complex.continuous_ofReal.comp ((ev a).sub (ev c))).add
        ((Complex.continuous_ofReal.comp ((ev b).sub (ev c))).mul continuous_const)
    exact ((cp.norm.inv₀ fun x => norm_ne_zero_iff.mpr (planeNe t x.prop)).smul cp).subtype_mk _
  continuous_invFun := by
    have re : Continuous fun z : S1 => z.val.re := Complex.continuous_re.comp continuous_subtypeVal
    have im : Continuous fun z : S1 => z.val.im := Complex.continuous_im.comp continuous_subtypeVal
    have lo : Continuous fun z : S1 => low z.val := (re.min im).min continuous_const
    have si : Continuous fun z : S1 => size z.val := (re.add im).sub (continuous_const.mul lo)
    have ne (z : S1) : size z.val ≠ 0 := (sizePos (ne_zero_of_mem_unit_sphere z)).ne'
    refine ((continuous_pi fun v => ?_).subtype_mk _).subtype_mk _
    unfold back
    split
    · exact (re.sub lo).div si ne
    split
    · exact (im.sub lo).div si ne
    split
    · exact lo.neg.div si ne
    · exact continuous_const

include t in
/-- The three edges are a path component of `|K|`. -/
lemma component {x : space K} (hx : x ∈ part K a b c) : pathComponent x = part K a b c := by
  refine subset_antisymm (fun y hy => ?_) ?_
  · have : PathConnectedSpace (pathComponent x) :=
      isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
    have key := Morse.TreeSpace.integral (X := pathComponent x)
      (ψ := fun y => y.val.val a + y.val.val b + y.val.val c)
      (by
        have ev (v : V) : Continuous fun x : pathComponent x => x.val.val v :=
          (continuous_apply v).comp (continuous_subtypeVal.comp continuous_subtypeVal)
        exact ((ev a).add (ev b)).add (ev c))
      (fun y => (alternative t y.val).elim (fun h => ⟨1,by rw [Int.cast_one]; exact h⟩)
        fun h => ⟨0,by rw [Int.cast_zero]; exact h⟩) ⟨y,hy⟩ ⟨x,mem_pathComponent_self x⟩
    exact key.trans hx
  · have s1 : PathConnectedSpace S1 := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)
    have : PathConnectedSpace (part K a b c) := (circle t).symm.surjective.pathConnectedSpace
      (circle t).symm.continuous
    exact (isPathConnected_iff_pathConnectedSpace.mpr this).subset_pathComponent hx

include t in
/-- So this component is a circle. -/
theorem componentCircle {x : space K} (hx : x ∈ part K a b c) : Nonempty (pathComponent x ≃ₜ S1) :=
  ⟨(Homeomorph.setCongr (component t hx)).trans (circle t)⟩

end Arche.Lessons.Simplicial.TriangleSpace
