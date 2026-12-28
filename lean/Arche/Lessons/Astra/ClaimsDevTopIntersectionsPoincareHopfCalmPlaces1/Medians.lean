import Arche.Lessons.VectorFields.PoincareHopf

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians
open Complex Set Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.SelfIntersection
open scoped ComplexConjugate Real
noncomputable section

def wind (P M C : ℂ) (p m c : ℝ) :=
  (p*m:ℝ) • (M-P) + (m*c:ℝ) • (C-M) + (p*c:ℝ) • (C-P)

-- The observed corner is at the origin. The remaining two vertices A and B
-- are in increasing label order. Choose the local orientation with A before B.
def relative (A B : ℂ) (s q r t : ℝ) : ℂ :=
  let u := r*(1-t)
  let v := r*t
  ((s*(1-r)*u) • A + (q*(1-r)*v) • B + (u*v) • (B-A)) * conj (u • A + v • B)

lemma inside {A B : ℂ} (h : 0 < cross A B) {s q r t : ℝ} (hs : s ≤ q)
    (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < (relative A B s q r t).im := by
  have e : (relative A B s q r t).im =
      (r*(1-t))*(r*t)*((q-s)*(1-r)+r)*cross A B := by
    simp [relative,Complex.mul_im, cross]
    ring
  rw [e]
  have h1 := sub_nonneg.mpr hs
  have h2 := sub_pos.mpr hr.2
  have h3 := sub_pos.mpr ht.2
  have h4 := hr.1
  have h5 := ht.1
  positivity

lemma ends (A B : ℂ) (s q r : ℝ) :
    relative A B s q r 0 = Complex.ofReal (s*((1-r)*r^2*‖A‖^2)) ∧
    relative A B s q r 1 = Complex.ofReal (q*((1-r)*r^2*‖B‖^2)) := by
  constructor <;> rw [Complex.sq_norm] <;> apply Complex.ext <;>
    simp [relative,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring

lemma sector {A B : ℂ} (h : 0 < cross A B) {s q r : ℝ} (hs : s ≤ q)
    (ns : s ≠ 0) (nq : q ≠ 0) (hr : r ∈ Ioo (0:ℝ) 1) :
    rot (relative A B s q r) 0 1 = (arg (q:ℂ) - arg (s:ℂ))/(2*π) := by
  have na : A ≠ 0 := by rintro rfl; simp [cross] at h
  have nb : B ≠ 0 := by rintro rfl; simp [cross] at h
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have pa : 0 < (1-r)*r^2*‖A‖^2 := by positivity
  have pb : 0 < (1-r)*r^2*‖B‖^2 := by positivity
  obtain ⟨u,v⟩ := ends A B s q r
  have both (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      relative A B s q r t ≠ 0 ∧ 0 ≤ (relative A B s q r t).im := by
    rcases ht.1.eq_or_lt with e|l
    · rw [← e,u]; simp [ns,pa.ne']
    rcases ht.2.eq_or_lt with e|k
    · rw [e,v]; simp [nq,pb.ne']
    have g := inside h hs hr (show t ∈ Ioo _ _ from ⟨l,k⟩)
    exact ⟨fun a => by rw [a] at g; simp at g,g.le⟩
  rw [rot_upper zero_le_one (by unfold relative; fun_prop)
    (fun t ht => (both t ht).1) (fun t ht => (both t ht).2),u,v]
  rw [Complex.ofReal_mul q,Complex.ofReal_mul s,Complex.arg_mul_ofReal _ pb,
    Complex.arg_mul_ofReal _ pa]

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians
