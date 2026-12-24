import Mathlib
noncomputable section

namespace Arche.Lessons.PlaneGeometry.Medians
variable {K : Type*} [Field K]

-- In the affine frame ABC, weight 1 represents points and weight 0 vectors.
def ray (w x a b c : K) : Prop :=
  ∃ s, a = w-s ∧ b = s*(1-x) ∧ c = s*x

def common (w x y z : K) : Prop :=
  ∃ a b c, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ray w x a b c ∧ ray w y b c a ∧ ray w z c a b

def equations (x y z a b c : K) : Prop :=
  x*b = (1-x)*c ∧ y*c = (1-y)*a ∧ z*a = (1-z)*b

lemma lineCriterion (w x a b c : K) :
    ray w x a b c ↔ a+b+c = w ∧ x*b = (1-x)*c := by
  constructor
  · rintro ⟨s,rfl,rfl,rfl⟩
    constructor <;> ring
  · rintro ⟨h,k⟩
    exact ⟨b+c, by linear_combination h, by linear_combination k,
      by linear_combination -k⟩

lemma incidence (w x y z : K) :
    common w x y z ↔ ∃ a b c, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      a+b+c = w ∧ equations x y z a b c := by
  simp only [common, lineCriterion, equations]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c => ?_
  rw [show b+c+a = a+b+c by ring, show c+a+b = a+b+c by ring]
  tauto

def meet (x y z : ℝ) : Prop :=
  (∃! p : ℝ × ℝ × ℝ, p.1+p.2.1+p.2.2 = 1 ∧ equations x y z p.1 p.2.1 p.2.2) ∧
  ¬ common 0 x y z

-- With x,z interior the first and third line equations fix every coordinate
-- once the sum has been prescribed.
lemma uniqueWeights {x y z a b c u v w : ℝ} (px : 0 < x) (hx : x < 1) (hz : 0 < z)
    (h : equations x y z a b c) (k : equations x y z u v w)
    (s : a+b+c = u+v+w) : a = u ∧ b = v ∧ c = w := by
  have pos : 0 < 1-x+x*z := by positivity
  have B : b = v := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination z*(1-x)*s - (1-x)*h.2.2 + (1-x)*k.2.2 + z*h.1 - z*k.1
  have A : a = u := by
    apply mul_left_cancel₀ hz.ne'
    rw [h.2.2,k.2.2,B]
  exact ⟨A,B, by linarith⟩

lemma finish {x y z a b c : ℝ} (px : 0 < x) (hx : x < 1) (hz : 0 < z)
    (h : equations x y z a b c) (s : a+b+c = 1) : meet x y z := by
  constructor
  · refine ⟨(a,b,c),⟨s,h⟩,?_⟩
    rintro ⟨u,v,w⟩ ⟨sum,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := uniqueWeights px hx hz eq h (sum.trans s.symm)
    rfl
  · intro hn
    obtain ⟨u,v,w,ne,sum,eq⟩ := (incidence ..).mp hn
    have zero : equations x y z 0 0 0 := by simp [equations]
    obtain ⟨U,V,W⟩ := uniqueWeights px hx hz eq zero (by simpa using sum)
    simp [U,V,W] at ne

-- The constructive implication of Ceva for interior division points.
lemma cevaPositive {x y z : ℝ} (hx : 0 < x) (ix : x < 1) (iy : y < 1)
    (hz : 0 < z) (iz : z < 1) (product : x/(1-x)*(y/(1-y))*(z/(1-z)) = 1) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ equations x y z a b c := by
  rw [div_mul_div_comm,div_mul_div_comm,div_eq_iff (by positivity),one_mul] at product
  refine ⟨(1-z)*(1-x),z*(1-x),x*z,by positivity,by positivity,by positivity,
    by ring,?_,by ring⟩
  linear_combination product

lemma step1 : meet (1/2) (1/2) (1/2) := by
  have ratio : (1/2 : ℝ)/(1-1/2) = 1 := by norm_num
  have product : (1/2 : ℝ)/(1-1/2)*((1/2)/(1-1/2))*((1/2)/(1-1/2)) = 1 := by
    rw [ratio]; norm_num
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := cevaPositive (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) product
  have equal : a = b ∧ b = c := by
    constructor <;> linarith [h.1,h.2.2]
  have normalized : a/(a+b+c) = 1/3 ∧ b/(a+b+c) = 1/3 ∧ c/(a+b+c) = 1/3 := by
    have pos : 0 < a+b+c := by positivity
    obtain ⟨e,f⟩ := equal
    constructor
    · rw [div_eq_iff pos.ne']; linarith
    constructor <;> rw [div_eq_iff pos.ne'] <;> linarith
  have thirds : equations (1/2 : ℝ) (1/2) (1/2) (1/3) (1/3) (1/3) := by
    have scaled : equations (1/2 : ℝ) (1/2) (1/2) (a/(a+b+c)) (b/(a+b+c)) (c/(a+b+c)) := by
      simp only [equations,← mul_div_assoc,h.1,h.2.1,h.2.2,and_self]
    rwa [normalized.1,normalized.2.1,normalized.2.2] at scaled
  exact finish (by norm_num) (by norm_num) (by norm_num) thirds (by norm_num)

abbrev Pt := ℝ × ℝ
def area (u v : Pt) := (u.1*v.2-u.2*v.1)/2
def dot (u v : Pt) := u.1*v.1+u.2*v.2
def len (u : Pt) := Real.sqrt (dot u u)
def splitAt (u v : Pt) (x : ℝ) := (1-x) • u + x • v

-- Equal oriented angles via their sine and cosine, cancelling the common
-- length of the cevian. The interior condition selects the internal ray.
def bisects (u v : Pt) (x : ℝ) :=
  0 < x ∧ x < 1 ∧
  area u (splitAt u v x)/len u = area (splitAt u v x) v/len v ∧
  dot u (splitAt u v x)/len u = dot (splitAt u v x) v/len v

lemma heights (u v : Pt) (x : ℝ) :
    area u (splitAt u v x) = x*area u v ∧
    area (splitAt u v x) v = (1-x)*area u v := by
  simp [splitAt,area]
  constructor <;> ring

lemma lengthPos {u v : Pt} (h : area u v ≠ 0) : 0 < len u := by
  apply Real.sqrt_pos.mpr
  unfold dot
  by_contra! e
  have hx : u.1 = 0 := by nlinarith [sq_nonneg u.2]
  have hy : u.2 = 0 := by nlinarith [sq_nonneg u.1]
  exact h (by simp [area,hx,hy])

lemma swap (u v : Pt) : area v u = -area u v := by unfold area; ring

lemma angleRatio {u v : Pt} {x : ℝ} (h : area u v ≠ 0) (b : bisects u v x) :
    x/(1-x) = len u / len v := by
  obtain ⟨_,ix,sine,_⟩ := b
  have U := lengthPos h
  have V := lengthPos (show area v u ≠ 0 by rw [swap]; exact neg_ne_zero.mpr h)
  obtain ⟨left,right⟩ := heights u v x
  rw [left,right,div_eq_div_iff U.ne' V.ne'] at sine
  rw [div_eq_div_iff (sub_pos.mpr ix).ne' V.ne']
  apply mul_right_cancel₀ h
  linear_combination sine

lemma existsBisector {u v : Pt} (h : area u v ≠ 0) : ∃ x, bisects u v x := by
  have U := lengthPos h
  have V := lengthPos (show area v u ≠ 0 by rw [swap]; exact neg_ne_zero.mpr h)
  have uu : dot u u = len u ^ 2 := (Real.sq_sqrt (by unfold dot; nlinarith [sq_nonneg u.1,sq_nonneg u.2])).symm
  have vv : dot v v = len v ^ 2 := (Real.sq_sqrt (by unfold dot; nlinarith [sq_nonneg v.1,sq_nonneg v.2])).symm
  let x := len u/(len u+len v)
  have D := add_pos U V
  refine ⟨x,div_pos U D,(div_lt_one D).mpr (by linarith),?_,?_⟩
  · rw [(heights u v x).1,(heights u v x).2]
    unfold x; field_simp; ring
  · have l : dot u (splitAt u v x) = (1-x)*dot u u+x*dot u v := by
      simp [splitAt,dot]; ring
    have r : dot (splitAt u v x) v = (1-x)*dot u v+x*dot v v := by
      simp [splitAt,dot]; ring
    rw [l,r,uu,vv]
    unfold x; field_simp; ring

lemma reverseLen (A B : Pt) : len (A-B) = len (B-A) := by
  unfold len
  congr 1
  simp [dot]
  ring

lemma step2 (A B C : Pt) (h : area (B-A) (C-A) ≠ 0) :
    (∃ x, bisects (B-A) (C-A) x) ∧ (∃ y, bisects (C-B) (A-B) y) ∧
    (∃ z, bisects (A-C) (B-C) z) ∧
    ∀ x y z, bisects (B-A) (C-A) x → bisects (C-B) (A-B) y →
      bisects (A-C) (B-C) z → meet x y z := by
  have k : area (C-B) (A-B) ≠ 0 := by
    rw [show area (C-B) (A-B) = area (B-A) (C-A) by simp [area]; ring]; exact h
  have l : area (A-C) (B-C) ≠ 0 := by
    rw [show area (A-C) (B-C) = area (B-A) (C-A) by simp [area]; ring]; exact h
  refine ⟨existsBisector h,existsBisector k,existsBisector l,?_⟩
  intro x y z X Y Z
  have product : x/(1-x)*(y/(1-y))*(z/(1-z)) = 1 := by
    rw [angleRatio h X,angleRatio k Y,angleRatio l Z,reverseLen C A,reverseLen A B,
      reverseLen B C]
    have U := lengthPos h
    have V := lengthPos k
    have W := lengthPos l
    field_simp
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := cevaPositive X.1 X.2.1 Y.2.1 Z.1 Z.2.1 product
  let s := a+b+c
  have hs : 0 < s := by unfold s; positivity
  apply finish X.1 X.2.1 Z.1 (a := a/s) (b := b/s) (c := c/s)
  · simp only [equations,← mul_div_assoc,eq.1,eq.2.1,eq.2.2,and_self]
  · rw [← add_div,← add_div,div_self hs.ne']

/-- x.geo.plane.medians.solution. Unique finite concurrence in both cases. -/
theorem medians (A B C : Pt) (h : area (B-A) (C-A) ≠ 0) :
    meet (1/2) (1/2) (1/2) ∧
    (∃ x, bisects (B-A) (C-A) x) ∧ (∃ y, bisects (C-B) (A-B) y) ∧
    (∃ z, bisects (A-C) (B-C) z) ∧
    ∀ x y z, bisects (B-A) (C-A) x → bisects (C-B) (A-B) y →
      bisects (A-C) (B-C) z → meet x y z :=
  ⟨step1,step2 A B C h⟩

end Arche.Lessons.PlaneGeometry.Medians
