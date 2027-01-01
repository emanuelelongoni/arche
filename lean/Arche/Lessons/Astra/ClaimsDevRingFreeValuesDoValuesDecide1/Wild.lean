import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingFreeValuesDoValuesDecide1.Wild

open Polynomial

theorem certificate (n : ℕ) (hn : 2 ≤ n) (p : (ZMod n)[X])
    (g : ℤ) (hg : g ∣ (n:ℤ)) (a b : ℤ) (h : a ≡ b [ZMOD g]) :
    ((p.eval (a:ZMod n)).val:ℤ) ≡ (p.eval (b:ZMod n)).val [ZMOD g] ∧
    ∀ u v : ℤ, (u:ZMod n) = p.eval (a:ZMod n) → (v:ZMod n) = p.eval (b:ZMod n) →
      u ≡ v [ZMOD g] := by
  have : NeZero n := ⟨by omega⟩
  have d : g.natAbs ∣ n := by simpa using Int.natAbs_dvd_natAbs.mpr hg
  let f := ZMod.castHom d (ZMod g.natAbs)
  have eq (x y : ℤ) : x ≡ y [ZMOD g] ↔ (x:ZMod g.natAbs) = y := by
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    simp
  have same (u v : ℤ) (hu : (u:ZMod n) = p.eval (a:ZMod n))
      (hv : (v:ZMod n) = p.eval (b:ZMod n)) : u ≡ v [ZMOD g] := by
    rw [eq,← map_intCast f u,← map_intCast f v,hu,hv,← eval₂_hom,← eval₂_hom,
      map_intCast,map_intCast,(eq a b).mp h]
  exact ⟨same _ _ (by simp) (by simp),same⟩

example (p : (ZMod 6)[X]) :
    ((p.eval 1).val:ℤ) ≡ (p.eval 4).val [ZMOD 3] := by
  simpa using (certificate 6 (by decide) p 3 (by decide) 1 4 (by decide)).1

end Arche.Lessons.Astra.ClaimsDevRingFreeValuesDoValuesDecide1.Wild
