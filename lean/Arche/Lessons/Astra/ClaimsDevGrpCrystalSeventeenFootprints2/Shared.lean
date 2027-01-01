import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Complex (I I_ne_zero norm_I)

/-- Rectangular translation vectors, with coordinates in the two
indicated multiples of ℤ. -/
def net (a b : ℝ) : Set ℂ := {z | ∃ i j : ℤ, z = ⟨i*a,j*b⟩}

def shortest (S : Set ℂ) (z : ℂ) := z ∈ S ∧ z ≠ 0 ∧ ∀ w ∈ S, w ≠ 0 → ‖z‖ ≤ ‖w‖

def rightAngle (z w : ℂ) := z.re*w.re + z.im*w.im = 0

def perpendicularShortest (S : Set ℂ) :=
  ∃ z w, shortest S z ∧ shortest S w ∧ rightAngle z w

def shortestLength (S : Set ℂ) (d : ℝ) := ∃ z, shortest S z ∧ ‖z‖ = d

variable {a b d : ℝ} {z : ℂ}

lemma mem_horizontal (a b : ℝ) : (a:ℂ) ∈ net a b :=
  ⟨1,0,by apply Complex.ext <;> simp⟩

lemma mem_I (a : ℝ) : I ∈ net a 1 := ⟨0,1,by apply Complex.ext <;> simp⟩

lemma int_mul (i : ℤ) (hi : i ≠ 0) (ha : 0 < a) : a ≤ |(i:ℝ)*a| := by
  rw [abs_mul,abs_of_pos ha]
  have h : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |i| by rw [abs_eq_max_neg]; omega)
  exact le_mul_of_one_le_left ha.le h

lemma minLength (ha : 0 < a) (hb : 0 < b) (da : d ≤ a) (db : d ≤ b)
    (hz : z ∈ net a b) (nz : z ≠ 0) : d ≤ ‖z‖ := by
  obtain ⟨i,j,rfl⟩ := hz
  by_cases h : i = 0
  · have k : j ≠ 0 := by
      intro k
      apply nz
      apply Complex.ext <;> simp [h,k]
    exact db.trans ((int_mul j k hb).trans (Complex.abs_im_le_norm _))
  · exact da.trans ((int_mul i h ha).trans (Complex.abs_re_le_norm _))

lemma unitI (ha : 1 ≤ a) : shortest (net a 1) I := by
  refine ⟨mem_I _,I_ne_zero,fun w hw n => ?_⟩
  rw [norm_I]
  exact minLength (by linarith) zero_lt_one ha le_rfl hw n

lemma unitOne : shortest (net 1 1) 1 :=
  ⟨by simpa using mem_horizontal 1 1,one_ne_zero, fun w hw n => by
    rw [norm_one]; exact minLength zero_lt_one zero_lt_one le_rfl le_rfl hw n⟩

lemma onlyVertical (ha : 1 < a) (hz : shortest (net a 1) z) : z = I ∨ z = -I := by
  have B := hz.2.2 _ (mem_I a) I_ne_zero
  rw [norm_I] at B
  obtain ⟨i,j,rfl⟩ := hz.1
  have i0 : i = 0 := by
    by_contra h
    exact ha.not_ge ((int_mul i h (by linarith : 0 < a)).trans
      ((Complex.abs_re_le_norm _).trans B))
  have J : |(j:ℝ)*1| ≤ 1 := (Complex.abs_im_le_norm _).trans B
  rw [mul_one] at J
  have Z : |j| ≤ 1 := by exact_mod_cast J
  rw [abs_le] at Z
  have j0 : j ≠ 0 := by
    intro eq
    apply hz.2.1
    apply Complex.ext <;> simp [i0,eq]
  rcases (show j = 1 ∨ j = -1 by omega) with rfl|rfl
  · left; apply Complex.ext <;> simp [i0]
  · right; apply Complex.ext <;> simp [i0]

lemma perpendicular : perpendicularShortest (net 1 1) :=
  ⟨1,I,unitOne,unitI le_rfl,by simp [rightAngle]⟩

lemma parallel (ha : 1 < a) : ¬ perpendicularShortest (net a 1) := by
  rintro ⟨z,w,h,k,r⟩
  rcases onlyVertical ha h with rfl|rfl <;> rcases onlyVertical ha k with rfl|rfl <;>
    norm_num [rightAngle] at r

lemma changed : ¬ shortestLength (net 2 2) 1 := by
  rintro ⟨z,h,e⟩
  have l := minLength (a := 2) (b := 2) (by norm_num) (by norm_num) le_rfl le_rfl h.1 h.2.1
  linarith
end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
