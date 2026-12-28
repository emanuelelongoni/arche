import Mathlib

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Ellipse

abbrev Pt := ℝ × ℝ
def circle (p : Pt) := p.1^2 + p.2^2 = 1
def stretch (a b : ℝ) (p : Pt) := (a*p.1,b*p.2)
def ellipse (a b : ℝ) : Set Pt := stretch a b '' {p | circle p}
def cross (p q r : Pt) := (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)
def area (p q r : Pt) := |cross p q r| / 2

lemma upper {p q r : Pt} (hp : circle p) (hq : circle q) (hr : circle r) :
    2 * cross p q r ≤ 3 * √3 := by
  have h : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have s := add_nonneg (add_nonneg (add_nonneg
    (sq_nonneg (√3*p.1-(q.2-r.2))) (sq_nonneg (√3*q.1-(r.2-p.2))))
    (sq_nonneg (√3*r.1-(p.2-q.2)))) (sq_nonneg (p.2+q.2+r.2))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √3)
  unfold circle at hp hq hr
  unfold cross
  linear_combination s + 3*hp + 3*hq + 3*hr + (p.1^2+q.1^2+r.1^2-3)*h

lemma bound {p q r : Pt} (hp : circle p) (hq : circle q) (hr : circle r) :
    area p q r ≤ 3 * √3 / 4 := by
  have e : cross p r q = -cross p q r := by unfold cross; ring
  have l := upper hp hr hq
  rw [e] at l
  unfold area
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),abs_le]
  constructor <;> linarith [upper hp hq hr]

def next (p : Pt) : Pt := ((-p.1-√3*p.2)/2, (√3*p.1-p.2)/2)
def prev (p : Pt) : Pt := ((-p.1+√3*p.2)/2, (-√3*p.1-p.2)/2)

lemma attain {p : Pt} (hp : circle p) :
    circle (next p) ∧ circle (prev p) ∧ area p (next p) (prev p) = 3 * √3 / 4 := by
  have h : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold circle at hp
  have e : cross p (next p) (prev p) = 3 * √3 / 2 := by
    unfold cross next prev
    dsimp only
    linear_combination 3 * √3 / 2 * hp
  refine ⟨?_,?_,?_⟩
  · simp only [circle,next]
    linear_combination hp + (p.1^2+p.2^2)/4*h
  · simp only [circle,prev]
    linear_combination hp + (p.1^2+p.2^2)/4*h
  · rw [area,e,abs_of_pos (by positivity)]
    ring

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

lemma scale (p q r : Pt) :
    area (stretch a b p) (stretch a b q) (stretch a b r) = area p q r * a * b := by
  have e : cross (stretch a b p) (stretch a b q) (stretch a b r) = cross p q r * a * b := by
    simp only [cross,stretch]; ring
  simp only [area,e,abs_mul,abs_of_pos ha,abs_of_pos hb]
  ring

lemma through {x : Pt} (hx : x ∈ ellipse a b) :
    ∃ y ∈ ellipse a b, ∃ z ∈ ellipse a b, area x y z = 3 * √3 / 4 * a * b := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨hq,hr,e⟩ := attain hp
  exact ⟨_,⟨_,hq,rfl⟩,_,⟨_,hr,rfl⟩, (scale ha hb p (next p) (prev p)).trans (by rw [e])⟩

omit ha hb in
def maximizers (a b : ℝ) : Set (Set Pt) :=
  {s | ∃ x ∈ ellipse a b, ∃ y ∈ ellipse a b, ∃ z ∈ ellipse a b,
      area x y z = 3 * √3 / 4 * a * b ∧ s = {x,y,z}}

theorem certificate :
    IsGreatest {v | ∃ x ∈ ellipse a b, ∃ y ∈ ellipse a b, ∃ z ∈ ellipse a b, area x y z = v}
      (3 * √3 / 4 * a * b) ∧
    (∀ x ∈ ellipse a b, ∃ y ∈ ellipse a b, ∃ z ∈ ellipse a b, area x y z = 3 * √3 / 4 * a * b) ∧
    (maximizers a b).Infinite := by
  have pts (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : stretch a b (t,√(1-t^2)) ∈ ellipse a b := by
    refine ⟨_,?_,rfl⟩
    change t^2 + (√(1-t^2))^2 = 1
    rw [Real.sq_sqrt (by nlinarith [ht.1,ht.2])]
    ring
  refine ⟨⟨?_,?_⟩,fun _ => through ha hb,?_⟩
  · have hx := pts 0 (by simp)
    exact ⟨_,hx,through ha hb hx⟩
  · rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩
    rw [scale ha hb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound hp hq hr) ha.le) hb.le
  · intro hf
    have fin := hf.sUnion (by
      rintro s ⟨x,_,y,_,z,_,_,rfl⟩
      exact ((Set.finite_singleton z).insert y).insert x)
    apply Set.Icc_infinite (by norm_num : (0:ℝ) < 1)
    apply (fin.image (fun x : Pt => x.1 / a)).subset
    intro t ht
    have hx := pts t ht
    obtain ⟨y,hy,z,hz,e⟩ := through ha hb hx
    refine ⟨_, Set.mem_sUnion.mpr ⟨_, ⟨_,hx,_,hy,_,hz,e,rfl⟩,Set.mem_insert _ _⟩,?_⟩
    exact mul_div_cancel_left₀ t ha.ne'

end Arche.Lessons.Astra.ClaimsDeterminant1.Ellipse
