import Arche.Lessons.Surfaces.Girard

namespace Arche.Lessons.Astra.ClaimsRotations1.Lunes
noncomputable section
open Real Set Arche.Lessons.Surfaces.Shared Arche.Lessons.Surfaces.Sphere
open Arche.Lessons.Surfaces.Girard

def degrees (a : ℝ) := a * 180 / π

theorem certificate {R : ℝ} (hr : 0 < R) {a b c : Vec}
    (li : LinearIndependent ℝ ![a,b,c]) :
    area R (pair a b c) / area R univ = degrees (ang a b c) / 180 ∧
    area R (pair b c a) / area R univ = degrees (ang b c a) / 180 ∧
    area R (pair c a b) / area R univ = degrees (ang c a b) / 180 ∧
    degrees (ang a b c) + degrees (ang b c a) + degrees (ang c a b) =
      180 + 720 * (area R (triangle R a b c) / area R univ) := by
  have ha := det_ne li
  have hb : det b c a ≠ 0 := by rw [det_cycle]; exact ha
  have hc : det c a b ≠ 0 := by rw [det_cycle]; exact hb
  rw [whole,(lune hr ha).2,(lune hr hb).2,(lune hr hc).2,(girard hr li).2.2.2.2.2.2]
  unfold degrees
  split_ands <;> field_simp <;> ring

end
end Arche.Lessons.Astra.ClaimsRotations1.Lunes
