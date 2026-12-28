import Arche.Lessons.SimplicialCohomology.Even
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Products
open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology
open Shared CupFormula DualEdges
open Arche.Lessons.Morse.HeightsSurface (IsSurface)
open Arche.Lessons.Morse.Paths (Connected)

variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
    (o : Directions K)
abbrev e : 1 + 1 = 2 := rfl

theorem triangle {R : Type} [CommRing R] (f g : (chains R K).ZC 1)
    (a b c : V) (h : [a,b,c].toFinset ∈ K.faces) (ord : [a,b,c].Pairwise o.lt)
    (p : f.val (sx R [a,b] rfl (sub_face (by simp) h)) = 2)
    (q : f.val (sx R [a,c] rfl (sub_face (by simp) h)) = 1)
    (r : g.val (sx R [a,b] rfl (sub_face (by simp) h)) = 3)
    (s : g.val (sx R [b,c] rfl (sub_face (by simp) h)) = 4) :
    cup o e f.val g.val (sx R [a,b,c] rfl h) = 8 ∧
    cup o e g.val f.val (sx R [a,b,c] rfl h) = -3 := by
  have d := Cx.mem_ZC.mp f.property (sx R [a,b,c] rfl h)
  rw [bd_triangle, map_add, map_sub, q,p] at d
  rw [cup_triangle o _ _ _ _ _ h ord, cup_triangle o _ _ _ _ _ h ord,p,r,s]
  constructor
  · norm_num
  · linear_combination 3 * d

theorem totals (z : (chains ℚ K).Z 2) (x y : (chains ℚ K).HC 1)
    (h : Duality.form o z x y = 1) :
    Duality.form o z ((2:ℚ) • x + y) (x + (3:ℚ) • y) = 5 ∧
    Duality.form o z (x + (2:ℚ) • y) ((2:ℚ) • x + (4:ℚ) • y) = 0 := by
  have swap (u v : (chains ℚ K).HC 1) : Duality.form o z v u = -Duality.form o z u v := by
    have a := Cup.exchange o e e u v
    rw [mul_one,pow_one,neg_one_smul] at a
    rw [Duality.form_apply, Duality.form_apply, a, map_neg, LinearMap.neg_apply]
  have a : Duality.form o z x x = 0 := by linarith [swap x x]
  have b : Duality.form o z y y = 0 := by linarith [swap y y]
  norm_num [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, a, b, swap x y, h]

theorem vanished (hK : IsSurface K) (conn : Connected K)
    (ε : Face K 3 → ℚ) (signs : ∀ t, ε t = 1 ∨ ε t = -1)
    (cycle : (chains ℚ K).bd 1 (whole ε) = 0)
    (f g : (chains ℚ K).ZC 1) (h : cup o e f.val g.val (whole ε) = 0) :
    cup o e f.val g.val ∈ (chains ℚ K).BC 2 := by
  let w : (chains ℚ K).ZC 2 := ⟨_,cup_cocycle o e f.property g.property⟩
  apply (Cx.ccl_zero w).mp
  apply Universal.pairing_inj
  rw [map_zero]
  ext x
  change w.val x.val = 0
  obtain ⟨r,hr⟩ := Even.multiples hK conn signs cycle (x := x.val) x.property
  rw [hr,map_smul]
  change r • cup o e f.val g.val (whole ε) = 0
  rw [h,smul_zero]

end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Products
