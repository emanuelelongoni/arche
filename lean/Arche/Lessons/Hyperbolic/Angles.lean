import Mathlib

noncomputable section
namespace Arche.Lessons.Hyperbolic.Angles
open Real UpperHalfPlane MeasureTheory Set

def angle (A B C : ℍ) : ℝ :=
  arccos ((cosh (dist A C) * cosh (dist A B) - cosh (dist B C)) /
    (sinh (dist A C) * sinh (dist A B)))

def ratio (x y z : ℝ) := (cos x + cos y * cos z) / (sin y * sin z)

lemma side {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z < π) : ∃ a : ℝ, 0 < a ∧ cosh a = ratio x y z := by
  have h := cos_lt_cos_of_nonneg_of_le_pi hx.le (y := π-(y+z)) (by linarith) (by linarith)
  rw [cos_pi_sub, cos_add] at h
  have h₁ : 1 < ratio x y z := by
    apply (lt_div_iff₀ (mul_pos (sin_pos_of_pos_of_lt_pi hy (by linarith))
      (sin_pos_of_pos_of_lt_pi hz (by linarith)))).2
    linarith
  exact ⟨_, arcosh_pos h₁, cosh_arcosh h₁.le⟩

def delta (x y z : ℝ) := cos x^2 + cos y^2 + cos z^2 + 2*cos x*cos y*cos z - 1

lemma square {x y z a : ℝ} (ha : cosh a = ratio x y z)
    (hy : 0 < sin y) (hz : 0 < sin z) :
    (sinh a * sin y * sin z)^2 = delta x y z := by
  rw [mul_pow, mul_pow, sinh_sq, ha, ratio]
  field_simp
  rw [sin_sq, sin_sq]
  unfold delta
  ring

lemma law {x y z a b c : ℝ} (hx : 0 < sin x) (hy : 0 < sin y) (hz : 0 < sin z)
    (pa : 0 < a) (pb : 0 < b)
    (ha : cosh a = ratio x y z) (hb : cosh b = ratio y z x)
    (hc : cosh c = ratio z x y) :
    cosh a * cosh b - sinh a * sinh b * cos z = cosh c := by
  have A := square ha hy hz
  have B := square hb hz hx
  have sa := sinh_pos_iff.mpr pa
  have sb := sinh_pos_iff.mpr pb
  have eq : sinh a * sin y * sin z = sinh b * sin z * sin x := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [A, B]; unfold delta; ring
  have prod : sinh a * sinh b = delta x y z / (sin x * sin y * sin z^2) := by
    apply (eq_div_iff (by positivity)).2
    calc
      _ = (sinh a * sin y * sin z) * (sinh b * sin z * sin x) := by ring
      _ = _ := by rw [← eq, ← sq, A]
  rw [prod, ha, hb, hc]
  unfold ratio delta
  field_simp
  linear_combination -(cos z + cos x * cos y) * (sin_sq_add_cos_sq z)

def point (x y : ℝ) (h : 0 < y) : ℍ := ⟨⟨x,y⟩, h⟩

def Proper (A B C : ℍ) : Prop :=
  ¬ (A.re = B.re ∧ B.re = C.re) ∧
  ¬ ∃ k : ℝ, (A.re-k)^2 + A.im^2 = (B.re-k)^2 + B.im^2 ∧
    (B.re-k)^2 + B.im^2 = (C.re-k)^2 + C.im^2

lemma sas (a b z : ℝ) (pa : 0 < a) (pb : 0 < b) (sz : 0 < sin z) :
    ∃ A B C : ℍ, Proper A B C ∧ cosh (dist B C) = cosh a ∧ cosh (dist C A) = cosh b ∧
      cosh (dist A B) = cosh a * cosh b - sinh a * sinh b * cos z := by
  let d := cosh a - sinh a * cos z
  let e := cosh b + sinh b
  have hd : 0 < d := by
    have := mul_le_of_le_one_right (sinh_pos_iff.mpr pa).le (cos_le_one z)
    unfold d
    linarith [cosh_sub_sinh a, exp_pos (-a)]
  have he : 0 < e := by unfold e; rw [cosh_add_sinh]; positivity
  have u : (sinh a * sin z)^2 + 1 = d * (cosh a + sinh a * cos z) := by
    unfold d; rw [mul_pow, sin_sq]
    linear_combination -(cosh_sq_sub_sinh_sq a)
  have v : 1 = e * (cosh b - sinh b) := by
    unfold e; linear_combination -(cosh_sq_sub_sinh_sq b)
  refine ⟨point 0 e he, point (sinh a * sin z / d) (1/d) (by positivity),
    point 0 1 one_pos, ?_, ?_, ?_, ?_⟩
  · have hi : 1 < e := by unfold e; rw [cosh_add_sinh]; exact one_lt_exp_iff.mpr pb
    have h : 0 < sinh a * sin z / d := div_pos (mul_pos (sinh_pos_iff.mpr pa) sz) hd
    simp only [Proper,point,UpperHalfPlane.re,UpperHalfPlane.im]
    constructor
    · exact fun f => h.ne f.1
    · rintro ⟨k,hk,hk'⟩
      nlinarith
  all_goals
    simp only [cosh_dist', point, UpperHalfPlane.re, UpperHalfPlane.im] ; field_simp
  · unfold d at *
    linear_combination u
  · unfold e at *
    linear_combination v
  · unfold d e at *
    linear_combination u + (cosh a - sinh a * cos z)* (cosh a + sinh a * cos z) * v

lemma recover {a b c x : ℝ} (pa : 0 < a) (pb : 0 < b) (hx : 0 < x) (h : x < π)
    (law₁ : cosh a * cosh b - sinh a * sinh b * cos x = cosh c) :
    arccos ((cosh a * cosh b - cosh c) / (sinh a * sinh b)) = x := by
  rw [← law₁, sub_sub_cancel, mul_div_cancel_left₀ _
    (mul_pos (sinh_pos_iff.mpr pa) (sinh_pos_iff.mpr pb)).ne', arccos_cos hx.le h.le]

/-- geo.hyperbolic.angles.proof. Angles measured by the first cosine law. -/
theorem triangle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z < π) :
    ∃ A B C : ℍ, Proper A B C ∧ angle A B C = x ∧ angle B C A = y ∧ angle C A B = z := by
  obtain ⟨c, pc, hc⟩ := side hz hx hy (by linarith)
  obtain ⟨a, pa, ha⟩ := side hx hy hz hs
  obtain ⟨b, pb, hb⟩ := side hy hz hx (by linarith)
  obtain ⟨A,B,C,pr,h₁,h₂,h₃⟩ := sas a b z pa pb (sin_pos_of_pos_of_lt_pi hz (by linarith))
  have sx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have L := law sx sy sz pa pb ha hb hc
  have da := cosh_strictMonoOn.injOn dist_nonneg pa.le h₁
  have db := cosh_strictMonoOn.injOn dist_nonneg pb.le h₂
  have dc := cosh_strictMonoOn.injOn dist_nonneg pc.le (h₃.trans L)
  refine ⟨A,B,C,pr, ?_⟩
  simp only [angle, dist_comm A C, dist_comm B A, dist_comm C B, da, db, dc]
  exact ⟨recover pb pc hx (by linarith) (law sy sz sx pb pc hb hc ha),
    recover pc pa hy (by linarith) (law sz sx sy pc pa hc ha hb),
    recover pa pb hz (by linarith) L⟩

end Arche.Lessons.Hyperbolic.Angles
