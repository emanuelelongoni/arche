import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.EulerLine

abbrev P := ℝ × ℝ
def mid (x y : P) := (1/2 : ℝ) • (x+y)
def G (a b c : P) := (1/3 : ℝ) • (a+b+c)
def dot (x y : P) := x.1*y.1+x.2*y.2
def det (x y : P) := x.1*y.2-x.2*y.1
def median (a b c x : P) := det (x-a) (mid b c-a) = 0
def altitude (a b c x : P) := dot (x-a) (b-c) = 0
def allThree (L : P → P → P → P → Prop) (a b c x : P) :=
  L a b c x ∧ L b c a x ∧ L c a b x
def circle (o : P) (r : ℝ) (x : P) := dot (x-o) (x-o) = r^2

lemma med (a b c : P) : median a b c (G a b c) := by
  have sectionPoint : G a b c - a = (2/3 : ℝ) • (mid b c-a) := by
    unfold G mid; module
  unfold median
  rw [sectionPoint]
  simp [det]; ring

lemma alt (a b c : P) (h : dot b b = dot c c) : altitude a b c (a+b+c) := by
  unfold altitude
  rw [show a+b+c-a = b+c by abel]
  simp [dot] at *
  linear_combination h

lemma unique (x u v : P) (d : det u v ≠ 0)
    (h : det x u = 0 ∧ det x v = 0 ∨ dot x u = 0 ∧ dot x v = 0) : x = 0 := by
  apply Prod.ext
  · change x.1 = 0
    apply mul_left_cancel₀ d
    unfold det
    rcases h with ⟨p,q⟩|⟨p,q⟩
    · unfold det at *; linear_combination u.1*q-v.1*p
    · unfold dot at *; linear_combination v.2*p-u.2*q
  · change x.2 = 0
    apply mul_left_cancel₀ d
    unfold det
    rcases h with ⟨p,q⟩|⟨p,q⟩
    · unfold det at *; linear_combination u.2*q-v.2*p
    · unfold dot at *; linear_combination u.1*q-v.1*p

lemma nine (a b c : P) (R : ℝ) (ha : dot a a = R^2)
    (hb : dot b b = R^2) (hc : dot c c = R^2) :
    let h := a+b+c
    let onC := circle ((1/2 : ℝ) • h) (R/2)
    onC (mid b c) ∧ onC (mid h a) ∧
    ∀ f, (∃ t : ℝ, f = c+t • (b-c)) → altitude a b c f → onC f := by
  intro h onC
  let o := (1/2 : ℝ) • h
  let m := mid b c
  let n := mid h a
  have left : m-o = (-1/2 : ℝ) • a := by unfold m mid o h; module
  have right : n-o = (1/2 : ℝ) • a := by unfold n mid o; module
  have onM : onC m := by
    change dot (m-o) (m-o) = _
    rw [left]
    simp [dot] at *
    linear_combination ha/4
  have onN : onC n := by
    change dot (n-o) (n-o) = _
    rw [right]
    simp [dot] at *
    linear_combination ha/4
  refine ⟨onM,onN,?_⟩
  rintro f ⟨t,ht⟩ hf
  have diam : n = o-(m-o) := by unfold n m mid o h; module
  have parallel : f-m = (t-1/2) • (b-c) := by rw [ht]; unfold m mid; module
  have perp : dot (f-n) (b-c) = 0 := by
    have hh := alt a b c (hb.trans hc.symm)
    change dot (h-a) (b-c) = 0 at hh
    unfold altitude at hf
    unfold n mid
    simp [dot] at hh hf ⊢
    linear_combination hf-hh/2
  have orth : dot (f-m) (f-n) = 0 := by
    rw [parallel]
    simp [dot] at perp ⊢
    linear_combination (t-1/2)*perp
  change dot (m-o) (m-o) = (R/2)^2 at onM
  change dot (f-o) (f-o) = (R/2)^2
  rw [diam] at orth
  simp [dot] at onM orth ⊢
  linear_combination orth+onM

/-- geo.plane.euler-line.proof -/
theorem euler (a b c : P) (R : ℝ) (_hr : 0 ≤ R)
    (ha : dot a a = R^2) (hb : dot b b = R^2) (hc : dot c c = R^2)
    (tri : det (b-a) (c-a) ≠ 0) :
    let h := a+b+c
    let g := G a b c
    let onC := circle ((1/2 : ℝ) • h) (R/2)
    (∀ x, allThree median a b c x ↔ x = g) ∧
    (∀ x, allThree altitude a b c x ↔ x = h) ∧
    h = (3:ℝ) • g ∧ det (g-0) (h-0) = 0 ∧
    allThree (fun u v w y => onC (mid v w) ∧ onC (mid y u) ∧
      ∀ f, (∃ t : ℝ, f = w+t • (v-w)) → altitude u v w f → onC f) a b c h := by
  intro h g onC
  have r : b+c+a = h := by unfold h; abel
  have s : c+a+b = h := by unfold h; abel
  have M : allThree median a b c g := by
    refine ⟨med a b c,?_,?_⟩
    · simpa only [G,r,g,h,add_assoc,add_comm,add_left_comm] using med b c a
    · simpa only [G,s,g,h,add_assoc,add_comm,add_left_comm] using med c a b
  have H : allThree altitude a b c h :=
    ⟨alt a b c (hb.trans hc.symm),r ▸ alt b c a (hc.trans ha.symm),
      s ▸ alt c a b (ha.trans hb.symm)⟩
  refine ⟨?_,?_,by unfold h g G; module,?_,?_⟩
  · intro x
    refine ⟨fun X => sub_eq_zero.mp (unique (x-g) (mid b c-a) (mid c a-b) ?_ (.inl ?_)),
      fun e => e.symm ▸ M⟩
    · rw [show det (mid b c-a) (mid c a-b) = 3/4*det (b-a) (c-a) by
        simp [det,mid]; ring]
      exact mul_ne_zero (by norm_num) tri
    · obtain ⟨p,q,_⟩ := X
      obtain ⟨u,v,_⟩ := M
      simp [median,det] at p q u v ⊢
      constructor
      · linear_combination p-u
      · linear_combination q-v
  · intro x
    refine ⟨fun X => sub_eq_zero.mp (unique (x-h) (b-c) (c-a) ?_ (.inr ?_)),
      fun e => e.symm ▸ H⟩
    · rw [show det (b-c) (c-a) = det (b-a) (c-a) by simp [det]; ring]
      exact tri
    · obtain ⟨p,q,_⟩ := X
      obtain ⟨u,v,_⟩ := H
      simp [altitude,dot] at p q u v ⊢
      constructor
      · linear_combination p-u
      · linear_combination q-v
  · simp [det,g,G,h]; ring
  · refine ⟨nine a b c R ha hb hc,?_,?_⟩
    · have N := nine b c a R hb hc ha
      dsimp only at N
      rw [r] at N
      exact N
    · have N := nine c a b R hc ha hb
      dsimp only at N
      rw [s] at N
      exact N

end Arche.Lessons.PlaneGeometry.EulerLine
