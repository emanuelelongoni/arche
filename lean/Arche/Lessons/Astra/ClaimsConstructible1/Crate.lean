import Mathlib
import Arche.Lessons.Straightedge

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsConstructible1.Crate

noncomputable section
open Real Arche.Straightedge

/-- Wall height x and ground distance y. The ladder from (y,0) to (0,x)
has length three and its segment contains the corner (1,1). -/
def Fits (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ √(x^2 + y^2) = 3 ∧
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*y = 1 ∧ t*x = 1

lemma fits_iff (x y : ℝ) :
    Fits x y ↔ 0 < x ∧ 0 < y ∧ 1/x + 1/y = 1 ∧ x^2 + y^2 = 9 := by
  constructor
  · rintro ⟨hx,hy,hlen,t,_,_,a,b⟩
    refine ⟨hx,hy,?_,?_⟩
    · rw [← (eq_div_iff hx.ne').mpr b, ← (eq_div_iff hy.ne').mpr a]; ring
    · nlinarith [sq_sqrt (by positivity : 0 ≤ x^2+y^2)]
  · rintro ⟨hx,hy,h,e⟩
    refine ⟨hx,hy,by rw [e]; norm_num,1/x,by positivity,?_,?_,one_div_mul_cancel hx.ne'⟩
    · linarith [show 0 < 1/y by positivity]
    · rw [show 1-1/x = 1/y by linarith, one_div_mul_cancel hy.ne']

def σ : ℝ := 1 + √10
def δ : ℝ := √(7 - 2*√10)
def low : ℝ := (σ - δ)/2
def high : ℝ := (σ + δ)/2

lemma sigma_eq : σ^2 - 2*σ = 9 := by
  unfold σ
  linear_combination sq_sqrt (by norm_num : (0:ℝ) ≤ 10)

lemma disc_pos : 0 < 7 - 2*√10 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

lemma disc_eq : δ^2 = σ^2 - 4*σ := by
  rw [δ,sq_sqrt disc_pos.le]
  have h := sigma_eq
  unfold σ at *
  linarith

lemma total : low + high = σ := by unfold low high; ring

lemma product : low * high = σ := by
  unfold low high
  linear_combination -disc_eq / 4

lemma ordered : 0 < low ∧ low < high := by
  have h : 0 < σ := by unfold σ; positivity
  have e : 0 < δ := sqrt_pos.mpr disc_pos
  unfold low high
  constructor <;> nlinarith [disc_eq]

lemma roots (x : ℝ) : x^2 - σ*x + σ = 0 ↔ x = low ∨ x = high := by
  have e : x^2 - σ*x + σ = (x-low)*(x-high) := by
    linear_combination x * total - product
  rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]

lemma fits_pair (x y : ℝ) : Fits x y ↔ (x = low ∧ y = high) ∨ (x = high ∧ y = low) := by
  rw [fits_iff]
  constructor
  · rintro ⟨hx,hy,h,e⟩
    field_simp at h
    have s : x+y = σ := by
      have bad : (x+y-σ)*(x+y+σ-2) = 0 := by nlinarith [sigma_eq]
      have big : 2 < σ := by
        unfold σ
        nlinarith [sqrt_nonneg 10,sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_right (by linarith))
    have ex : x^2 - σ*x + σ = 0 := by rw [← s]; nlinarith
    rcases (roots x).mp ex with rfl|rfl
    · exact Or.inl ⟨rfl,by linarith [total]⟩
    · exact Or.inr ⟨rfl,by linarith [total]⟩
  · have hl := ordered.1
    have hh := hl.trans ordered.2
    have h : 1/low + 1/high = 1 := by field_simp; linarith [total,product]
    have e : low^2 + high^2 = 9 := by
      nlinarith [congrArg (fun z : ℝ => z^2) total,product,sigma_eq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨hl,hh,h,e⟩
    · exact ⟨hh,hl,by rwa [add_comm],by rwa [add_comm]⟩

lemma drawn_roots : Xmark low ∧ Xmark high := by
  have h : √10 ∈ drawn := by
    apply squareMark
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
    norm_num
  have s : σ ∈ drawn := drawn.add_mem (one_mem _) h
  have d : δ ∈ drawn := by
    apply squareMark
    rw [δ,sq_sqrt disc_pos.le]
    exact drawn.sub_mem (by norm_num) (drawn.mul_mem (by norm_num) h)
  exact ⟨half (drawn.sub_mem s d),half (drawn.add_mem s d)⟩

lemma sizes : 1.67 < low ∧ low < 1.68 ∧ 2.49 < high ∧ high < 2.50 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have lo : 3.1622 < √10 := by nlinarith [sqrt_nonneg 10]
  have hi : √10 < 3.1623 := by nlinarith
  have e := sq_sqrt disc_pos.le
  have a : 0.821 < δ := by unfold δ; nlinarith [sqrt_nonneg (7-2*√10)]
  have b : δ < 0.822 := by unfold δ; nlinarith
  unfold low high σ
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩

lemma heights (x : ℝ) : (∃ y, Fits x y) ↔ x^2 - σ*x + σ = 0 := by
  rw [roots]
  simp_rw [fits_pair]
  constructor
  · rintro ⟨_,⟨h,_⟩|⟨h,_⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨high,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨low,Or.inr ⟨h,rfl⟩⟩

/-- Both placements, explicit radicals, and actual ruler-and-compass
reachability on the axis in the Straightedge model. -/
theorem certificate :
    (∀ x y, Fits x y ↔ 0 < x ∧ 0 < y ∧ 1/x + 1/y = 1 ∧ x^2 + y^2 = 9) ∧
    (∀ x y, Fits x y ↔ (x = low ∧ y = high) ∨ (x = high ∧ y = low)) ∧
    (∀ x, (∃ y, Fits x y) ↔ x^2 - σ*x + σ = 0) ∧
    (∀ x, x^2 - σ*x + σ = 0 ↔ x = low ∨ x = high) ∧
    low = (1 + √10 - √(7 - 2*√10))/2 ∧ high = (1 + √10 + √(7 - 2*√10))/2 ∧
    0 < low ∧ low < high ∧ (Xmark low ∧ Xmark high) ∧
    (1.67 < low ∧ low < 1.68 ∧ 2.49 < high ∧ high < 2.50) ∧
    (∀ x y, Fits x y → x^4 - 2*x^3 - 7*x^2 + 18*x - 9 = 0) := by
  refine ⟨fits_iff,fits_pair,heights,roots,rfl,rfl,ordered.1,ordered.2,drawn_roots,sizes,?_⟩
  intro x y h
  have e := (heights x).mp ⟨y,h⟩
  linear_combination (x^2 - (2-σ)*x + (2-σ))*e + (1-x)^2*sigma_eq

end
end Arche.Lessons.Astra.ClaimsConstructible1.Crate
