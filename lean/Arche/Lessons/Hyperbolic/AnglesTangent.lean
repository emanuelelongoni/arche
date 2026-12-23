import Mathlib
import Arche.Lessons.Hyperbolic.Laws
import Arche.Lessons.Hyperbolic.Angles

open Arche.Lessons.Hyperbolic.HalfPlane Arche.Lessons.Hyperbolic.Geodesics
open Arche.Lessons.Hyperbolic.Parallels Arche.Lessons.Hyperbolic.Laws
open UpperHalfPlane Set
open UpperHalfPlane (I)
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.AnglesTangent
open Real

/-- The three corners do not lie on one hyperbolic line. -/
def Noncollinear (A B C : ℍ) : Prop := ¬ ∃ m, Line m ∧ A ∈ m ∧ B ∈ m ∧ C ∈ m

lemma rotDirection (t : ℝ) : (direction (rot t)).re = cos (2*t) ∧
    (direction (rot t)).im = -sin (2*t) := by
  obtain ⟨_,r,i⟩ := components (rot t) ((atI _).mpr ⟨rfl,rfl⟩)
  rw [r,i,cos_two_mul',sin_two_mul]
  change cos t^2-sin t^2 = _ ∧ -2*cos t*sin t = _
  exact ⟨rfl,by ring⟩

/-- Two sides and the angle between them: the corner `C` at `i`, the corner `A` above it,
and `B` on the ray that is turned by `z`. The angle is the one of `Laws`. -/
lemma sas (a b z : ℝ) (pa : 0 < a) (pb : 0 < b) (hz : 0 < z) (hz' : z < π) :
    ∃ A B C : ℍ, Noncollinear A B C ∧ distance B C = a ∧ distance C A = b ∧
      Laws.angle A B C = z := by
  let k := rot (z/2)
  have ki : k • I = I := (atI k).mpr ⟨rfl,rfl⟩
  have ray (x : ℝ) (hx : 0 < x) : distance I (Laws.up x) = x := by
    rw [upright rfl (upRe x) (by rw [upIm]; exact (one_lt_exp_iff.mpr hx).le),upIm,log_exp]
    change x - log 1 = x
    simp
  have dB : distance (k • Laws.up a) I = a := by
    rw [symmetry]
    nth_rw 1 [← ki]
    rw [((invariance k).1.2 _ _).2,ray a pa]
  have dA := ray b pb
  obtain ⟨re,im⟩ := rotDirection (z/2)
  rw [show 2*(z/2) = z by ring] at re im
  have off : (k • Laws.up a).re ≠ 0 := by
    intro h
    have q := (formula (k • Laws.up a) I).2.2
    rw [dB,rhs] at q
    have p := (k • Laws.up a).im_pos
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      coe_re,coe_im,h] at q
    have hh := height k ki a
    rw [re] at hh
    change 1/(k • Laws.up a).im = _ at hh
    have i1 : I.im = 1 := rfl
    have i2 : I.re = 0 := rfl
    rw [i1,i2] at q
    generalize (k • Laws.up a).im = y at *
    have q' : cosh a = (y+1/y)/2 := by rw [q]; field_simp; ring
    have c := cosh_sq a
    have sa := sinh_pos_iff.mpr pa
    have hy : y*(1/y) = 1 := by field_simp
    have : (sinh a)^2*(1-cos z^2) = 0 := by
      have y1 : y = cosh a+sinh a*cos z := by linarith
      rw [hh,y1] at hy
      linear_combination hy - c
    rw [← sin_sq] at this
    have := sin_pos_of_pos_of_lt_pi hz hz'
    exact absurd ‹(sinh a)^2*sin z^2 = 0› (by positivity)
  have ne : I ≠ Laws.up b := by
    intro h
    have := congrArg UpperHalfPlane.im h
    rw [upIm] at this
    exact (one_lt_exp_iff.mpr pb).ne this
  refine ⟨Laws.up b,k • Laws.up a,I,?_,dB,dA,?_⟩
  · rintro ⟨m,hm,ha,hb,hc⟩
    obtain ⟨_,_,_,_,_,uniq⟩ := uniqueLine ne
    have e := (uniq m hm hc ha).trans (uniq (vert 0) (.inl ⟨0,rfl⟩) rfl (upRe b)).symm
    rw [e] at hb
    exact off hb
  · have r := radial (Laws.up b) (k • Laws.up a) I 1 k (one_smul _ _) (by rw [one_smul,dA]) ki
      (by rw [one_smul,dB])
    rw [cosine,re,dA,dB] at r
    have p := mul_pos (sinh_pos_iff.mpr pa) (sinh_pos_iff.mpr pb)
    have c : cos (Laws.angle (Laws.up b) (k • Laws.up a) I) = cos z :=
      mul_left_cancel₀ p.ne' (by linarith)
    exact injOn_cos ⟨arccos_nonneg _,arccos_le_pi _⟩ ⟨hz.le,hz'.le⟩ c

/-- The first law determines the angle from the sides. -/
lemma recover {A B C : ℍ} {a b c z : ℝ} (pa : 0 < a) (pb : 0 < b) (hz : 0 < z) (hz' : z < π)
    (da : distance B C = a) (db : distance C A = b) (dc : distance A B = c)
    (h : cosh a * cosh b - sinh a * sinh b * cos z = cosh c) : Laws.angle A B C = z := by
  have r := cosine A B C
  rw [da,db,dc,← h] at r
  have p := mul_pos (sinh_pos_iff.mpr pa) (sinh_pos_iff.mpr pb)
  have c : cos (Laws.angle A B C) = cos z := mul_left_cancel₀ p.ne' (by linarith)
  exact injOn_cos ⟨arccos_nonneg _,arccos_le_pi _⟩ ⟨hz.le,hz'.le⟩ c

/-- geo.hyperbolic.angles.proof. The angle `Laws.angle X Y Z` is the angle at `Z` between the
tangent directions of the sides to `X` and `Y`. The angles at `A`, `B`, `C` are `x`, `y`, `z`. -/
theorem triangle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z < π) :
    ∃ A B C : ℍ, Noncollinear A B C ∧
      Laws.angle B C A = x ∧ Laws.angle C A B = y ∧ Laws.angle A B C = z := by
  obtain ⟨c, pc, hc⟩ := Angles.side hz hx hy (by linarith)
  obtain ⟨a, pa, ha⟩ := Angles.side hx hy hz hs
  obtain ⟨b, pb, hb⟩ := Angles.side hy hz hx (by linarith)
  obtain ⟨A,B,C,pr,da,db,ang⟩ := sas a b z pa pb hz (by linarith)
  have sx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have third := cosine A B C
  rw [da,db,ang,Angles.law sx sy sz pa pb ha hb hc] at third
  have dc : distance A B = c := cosh_strictMonoOn.injOn (formula A B).2.1 pc.le third
  exact ⟨A,B,C,pr,
    recover pb pc hx (by linarith) db dc da (Angles.law sy sz sx pb pc hb hc ha),
    recover pc pa hy (by linarith) dc da db (Angles.law sz sx sy pc pa hc ha hb),ang⟩

end Arche.Lessons.Hyperbolic.AnglesTangent
