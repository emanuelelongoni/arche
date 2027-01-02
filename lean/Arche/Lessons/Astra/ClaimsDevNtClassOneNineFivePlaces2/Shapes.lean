import Mathlib

open Complex Set

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Shapes

def lat (u v : ℂ) : Set ℂ := {z | ∃ x y : ℤ, (x : ℂ)*u + (y : ℂ)*v = z}

def square : Set ℂ := lat 1 I

def shape (s : Set ℂ) : Prop :=
  ∃ μ : ℂ, μ ≠ 0 ∧ (fun z : ℂ => μ*z) '' square = s

private theorem scale (μ : ℂ) :
    (fun z : ℂ => μ*z) '' square = lat μ (μ*I) := by
  ext z
  constructor
  · rintro ⟨w, ⟨x,y,rfl⟩, rfl⟩
    exact ⟨x,y,by ring⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨(x : ℂ)*1 + (y : ℂ)*I, ⟨x,y,rfl⟩, by ring⟩

private theorem rectangle_different : ¬ shape (lat 1 (2*I)) := by
  rintro ⟨μ, _, h⟩
  have one : (1 : ℂ) ∈ square := ⟨1,0,by simp⟩
  have i : I ∈ square := ⟨0,1,by simp⟩
  have hm : μ ∈ lat 1 (2*I) := by rw [← h]; exact ⟨1,one,mul_one _⟩
  have hmi : μ*I ∈ lat 1 (2*I) := by rw [← h]; exact ⟨I,i,rfl⟩
  obtain ⟨x,y,hxy⟩ := hm
  obtain ⟨v,w,hvw⟩ := hmi
  have hx : x = 2*w := by
    have e := congrArg Complex.im (hvw.trans (congrArg (· * I) hxy).symm)
    have e' : 2*(w : ℝ) = x := by
      simpa [add_im, mul_im, mul_re, mul_comm] using e
    exact_mod_cast e'.symm
  have ho : (1 : ℂ) ∈ lat 1 (2*I) := ⟨1,0,by simp⟩
  rw [← h] at ho
  obtain ⟨z,⟨a,b,rfl⟩,he⟩ := ho
  rw [← hxy, hx] at he
  have hre := congrArg Complex.re he
  have hreal : 2*((w : ℝ)*a-y*b) = 1 := by
    simp [add_re, add_im, mul_re, mul_im] at hre
    linear_combination hre
  have hint : (2*(w*a-y*b) : ℤ) = 1 := by exact_mod_cast hreal
  omega

theorem same_number :
    shape (lat 2 (2*I)) ∧ ¬ shape (lat 1 (2*I)) ∧
    shape (lat (1+I) (1-I)) ∧ shape (lat 1 (5+I)) := by
  refine ⟨⟨2, by norm_num, scale 2⟩, rectangle_different, ?_, ?_⟩
  · refine ⟨1+I, ?_, ?_⟩
    · intro he
      have hh := congrArg Complex.re he
      norm_num at hh
    · rw [scale]
      have h : (1+I)*I = -(1-I) := by
        rw [add_mul, one_mul, I_mul_I]
        ring
      rw [h]
      ext z
      constructor <;> rintro ⟨x,y,rfl⟩ <;> exact ⟨x,-y,by push_cast; ring⟩
  · refine ⟨1,by norm_num,?_⟩
    rw [scale, one_mul]
    ext z
    constructor
    · rintro ⟨x,y,rfl⟩
      exact ⟨x-5*y,y,by push_cast; ring⟩
    · rintro ⟨x,y,rfl⟩
      exact ⟨x+5*y,y,by push_cast; ring⟩

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Shapes
