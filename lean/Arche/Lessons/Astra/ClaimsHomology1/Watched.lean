import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.Watched
open scoped InnerProductSpace
open Set
noncomputable section

/-- Cosine law in inner-product form. Two unwatched ends of a short
edge have inner product strictly greater than −1/2 as seen from P. -/
private lemma pair {A B P : ℂ} (h : dist A B ≤ Real.sqrt 3)
    (a : 1 < dist P A) (b : 1 < dist P B) :
    -(1/2 : ℝ) < ⟪A-P,B-P⟫_ℝ := by
  rw [dist_comm,dist_eq_norm] at a b
  have sq := pow_le_pow_left₀ dist_nonneg h 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), dist_eq_norm,
    show A-B = (A-P)-(B-P) by abel, norm_sub_sq_real] at sq
  nlinarith

/-- The three vectors to the sensors cannot all have length greater than
one. Otherwise the cosine bounds put them strictly to one side of the
line through P with normal the sum of those vectors. -/
theorem triangle {A B C P : ℂ} (ab : dist A B ≤ Real.sqrt 3)
    (bc : dist B C ≤ Real.sqrt 3) (ca : dist C A ≤ Real.sqrt 3)
    (inside : P ∈ convexHull ℝ ({A,B,C} : Set ℂ)) :
    dist P A ≤ 1 ∨ dist P B ≤ 1 ∨ dist P C ≤ 1 := by
  by_contra! h
  obtain ⟨a,b,c⟩ := h
  have u := pair ab a b
  have v := pair bc b c
  have w := pair ca c a
  let N := (A-P)+(B-P)+(C-P)
  have sides : ({A,B,C} : Set ℂ) ⊆ {X | ⟪N,P⟫_ℝ < ⟪N,X⟫_ℝ} := by
    rw [dist_comm,dist_eq_norm] at a b c
    intro X hx
    change ⟪N,P⟫_ℝ < ⟪N,X⟫_ℝ
    rw [← sub_pos, ← inner_sub_right]
    simp only [N,inner_add_left]
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with hx | hx | hx <;> subst X
    · rw [real_inner_self_eq_norm_sq,real_inner_comm (A-P) (B-P)]
      nlinarith
    · rw [real_inner_self_eq_norm_sq,real_inner_comm (B-P) (C-P)]
      nlinarith
    · rw [real_inner_self_eq_norm_sq,real_inner_comm (C-P) (A-P)]
      nlinarith
  have cv : Convex ℝ {X | ⟪N,P⟫_ℝ < ⟪N,X⟫_ℝ} :=
    convex_halfSpace_gt ⟨inner_add_right N,fun r y => real_inner_smul_right N y r⟩ _
  exact lt_irrefl ⟪N,P⟫_ℝ (convexHull_min sides cv inside)

open scoped Classical

/-- Edges are unoriented and their coefficients are taken modulo two. -/
abbrev Chain := Sym2 ℂ →₀ ZMod 2

def edge (A B : ℂ) : Chain := Finsupp.single s(A,B) 1

def rim (A B C : ℂ) : Chain := edge A B + edge B C + edge C A

/-- A frame lets us cast a ray in any direction by using the positive
horizontal ray in the new coordinates. -/
abbrev Frame := ℂ ≃L[ℝ] ℂ

variable (D : Frame) (P : ℂ)

def hits (U : Set ℂ) : Prop :=
  ∃ X ∈ U, (D X).im = (D P).im ∧ (D P).re < (D X).re

def above (X : ℂ) : ZMod 2 := if (D P).im < (D X).im then 1 else 0

/-- Count a crossing only when the two endpoints lie on different sides
of the horizontal cut, assigning points at the cut height to the lower
side. Thus the usual parity rule works also for rays through vertices. -/
def crossing (A B : ℂ) : ZMod 2 :=
  if hits D P (segment ℝ A B) then above D P A - above D P B else 0

private lemma symm (A B : ℂ) : crossing D P A B = crossing D P B A := by
  have eq : ∀ a b : ZMod 2, a-b = b-a := by decide
  unfold crossing
  rw [segment_symm, eq (above D P A)]

def parity : Chain →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (Sym2.lift ⟨crossing D P,symm D P⟩)

lemma parity_edge (A B : ℂ) : parity D P (edge A B) = crossing D P A B := by
  simp [parity,edge]

/-- Odd crossing rule for polygonal interiors. -/
def inside (F : Chain) (p : ℂ) : Prop := ∃ d : Frame, parity d p F = 1

private lemma cut {A B : ℂ} (ha : (D A).im ≤ (D P).im) (hb : (D P).im ≤ (D B).im) :
    ∃ X ∈ segment ℝ A B, (D X).im = (D P).im :=
  (convex_segment A B).isPreconnected.intermediate_value
    (f := fun z => (D z).im) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    (Continuous.continuousOn (by fun_prop)) ⟨ha,hb⟩

private lemma meet {A B : ℂ} (diff : above D P A ≠ above D P B) :
    ∃ X ∈ segment ℝ A B, (D X).im = (D P).im := by
  by_cases a : (D P).im < (D A).im <;> by_cases b : (D P).im < (D B).im
  · simp [above,a,b] at diff
  · rw [segment_symm]
    exact cut D P (le_of_not_gt b) a.le
  · exact cut D P (le_of_not_gt a) b.le
  · simp [above,a,b] at diff

/-- As P lies outside the convex set, any slice at its height meeting
the ray lies entirely to the right of P. -/
private lemma right {U : Set ℂ} (cv : Convex ℝ U) (out : P ∉ U) (hit : hits D P U)
    {X : ℂ} (hx : X ∈ U) (ex : (D X).im = (D P).im) : (D P).re < (D X).re := by
  obtain ⟨Y,hy,ey,ry⟩ := hit
  by_contra! h
  have line : Convex ℝ {z | (D z).im = (D P).im} :=
    convex_hyperplane (Complex.imLm.comp D.toLinearEquiv.toLinearMap).isLinear _
  obtain ⟨Z,hz,rz⟩ := (cv.inter line).isPreconnected.intermediate_value
    (f := fun z => (D z).re) (show X ∈ _ from ⟨hx,ex⟩) (show Y ∈ _ from ⟨hy,ey⟩)
    (Continuous.continuousOn (by fun_prop)) ⟨h,ry.le⟩
  have e : Z = P := D.injective (Complex.ext rz hz.2)
  exact out (e ▸ hz.1)

private lemma edge_rule {U : Set ℂ} (cv : Convex ℝ U) (out : P ∉ U)
    {A B : ℂ} (a : A ∈ U) (b : B ∈ U) :
    crossing D P A B = if hits D P U then above D P A - above D P B else 0 := by
  have sub := cv.segment_subset a b
  unfold crossing
  by_cases h : hits D P U
  · rw [ite_eq_left h]
    by_cases eq : above D P A = above D P B
    · simp [eq]
    obtain ⟨X,hx,ex⟩ := meet D P eq
    exact ite_eq_left ⟨X,hx,ex,right D P cv out h (sub hx) ex⟩
  · rw [ite_eq_right h]
    apply ite_eq_right
    rintro ⟨X,hx,ex,rx⟩
    exact h ⟨X,sub hx,ex,rx⟩

lemma even_rim {A B C : ℂ} (out : P ∉ convexHull ℝ ({A,B,C} : Set ℂ)) :
    parity D P (rim A B C) = 0 := by
  let U := convexHull ℝ ({A,B,C} : Set ℂ)
  have cv : Convex ℝ U := convex_convexHull _ _
  have a : A ∈ U := subset_convexHull ℝ _ (by simp)
  have b : B ∈ U := subset_convexHull ℝ _ (by simp)
  have c : C ∈ U := subset_convexHull ℝ _ (by simp)
  rw [rim,map_add,map_add,parity_edge,parity_edge,parity_edge,
    edge_rule D P cv out a b,edge_rule D P cv out b c,edge_rule D P cv out c a]
  split <;> abel

/-- A fence is any mod-two edge chain that bounds a finite patch of
triangles with mutually audible sensors at their vertices. Simplicity
of the fence is unnecessary when using the odd-crossing interior. -/
theorem forest {ι : Type*} [Fintype ι] (sensors : Set ℂ)
    (A B C : ι → ℂ) (corners : ∀ i, A i ∈ sensors ∧ B i ∈ sensors ∧ C i ∈ sensors)
    (short : ∀ i, dist (A i) (B i) ≤ Real.sqrt 3 ∧ dist (B i) (C i) ≤ Real.sqrt 3 ∧
      dist (C i) (A i) ≤ Real.sqrt 3)
    (F : Chain) (boundary : F = ∑ i, rim (A i) (B i) (C i))
    (p : ℂ) (hp : inside F p) :
    ∃ X ∈ sensors, dist p X ≤ 1 := by
  obtain ⟨d,odd⟩ := hp
  by_contra! h
  have even (i : ι) : parity d p (rim (A i) (B i) (C i)) = 0 := by
    apply even_rim
    intro ht
    obtain ⟨ab,bc,ca⟩ := short i
    obtain ⟨a,b,c⟩ := corners i
    rcases triangle ab bc ca ht with ha | hb | hc
    · exact (h _ a).not_ge ha
    · exact (h _ b).not_ge hb
    · exact (h _ c).not_ge hc
  rw [boundary,map_sum] at odd
  simp [even] at odd

/-- In particular, take the actual consecutive edges of a cyclic polygon,
counting each crossing along the walk before doing any cancellations. -/
theorem polygon {ι : Type*} [Fintype ι] (sensors : Set ℂ)
    (A B C : ι → ℂ) (corners : ∀ i, A i ∈ sensors ∧ B i ∈ sensors ∧ C i ∈ sensors)
    (short : ∀ i, dist (A i) (B i) ≤ Real.sqrt 3 ∧ dist (B i) (C i) ≤ Real.sqrt 3 ∧
      dist (C i) (A i) ≤ Real.sqrt 3)
    {n : ℕ} [NeZero n] (V : Fin n → ℂ)
    (boundary : ∑ j, edge (V j) (V (j+1)) = ∑ i, rim (A i) (B i) (C i))
    (p : ℂ) (d : Frame) (odd : ∑ j, crossing d p (V j) (V (j+1)) = 1) :
    ∃ X ∈ sensors, dist p X ≤ 1 := by
  apply forest sensors A B C corners short _ boundary p
  refine ⟨d,?_⟩
  simpa only [map_sum,parity_edge] using odd

end
end Arche.Lessons.Astra.ClaimsHomology1.Watched
