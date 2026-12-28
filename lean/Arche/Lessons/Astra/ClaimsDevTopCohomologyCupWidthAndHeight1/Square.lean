import Arche.Lessons.SimplicialCohomology.CupFormula
import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Square

noncomputable section

open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology.Shared Arche.Lessons.SimplicialCohomology.CupFormula

variable {R : Type} [CommRing R] {V : Type} [Finite V] [DecidableEq V]
  {K : Complex V} (o : Directions K)

def Reverses (h : (chains R K).Co 1) : Prop :=
  ∀ (a b : V) (hab : [a,b].toFinset ∈ K.faces) (hba : [b,a].toFinset ∈ K.faces),
    h (sx R [b,a] rfl hba) = -h (sx R [a,b] rfl hab)

theorem reverses (h : (chains R K).Co 1) : Reverses h := by
  intro a b hab hba
  rw [← map_neg]
  apply congrArg h
  apply Subtype.ext
  change word R [b,a] = -word R [a,b]
  simp only [word, mul_one]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private theorem longEdge (f : (chains R K).ZC 1)
    (a b c : V) (hK : [a,b,c].toFinset ∈ K.faces) :
    f.val (sx R [a,c] rfl (sub_face (by simp) hK)) =
      f.val (sx R [a,b] rfl (sub_face (by simp) hK)) +
      f.val (sx R [b,c] rfl (sub_face (by simp) hK)) := by
  have hf := Cx.mem_ZC.mp f.property (sx R [a,b,c] rfl hK)
  rw [bd_triangle, map_add, map_sub] at hf
  linear_combination -hf

private theorem assign (F : (chains R K).X 1 → R) :
    ∃ h : (chains R K).Co 1, ∀ (a b : V) (hK : [a,b].toFinset ∈ K.faces), o.lt a b →
      h (sx R [a,b] rfl hK) = F (sx R [a,b] rfl hK) := by
  refine ⟨values o 1 (fun l => F (proj R K 1 (word R l))), ?_⟩
  intro a b hK hab
  rw [values_sx o _ _ _ _ (by simpa using hab)]
  exact congrArg F (proj_val (sx R [a,b] rfl hK))

theorem anti (f g : (chains R K).ZC 1) :
    ∃ h : (chains R K).Co 1,
      (∀ (a b : V) (hK : [a,b].toFinset ∈ K.faces), o.lt a b →
        h (sx R [a,b] rfl hK) = f.val (sx R [a,b] rfl hK) * g.val (sx R [a,b] rfl hK)) ∧
      Reverses h ∧ cup o rfl f.val g.val + cup o rfl g.val f.val = -(chains R K).δ 1 h := by
  obtain ⟨h, hh⟩ := assign o (fun x => f.val x * g.val x)
  refine ⟨h, hh, reverses h, o.ext fun l hl hK hs => ?_⟩
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  have ho : (o.lt a b ∧ o.lt a c) ∧ o.lt b c := by simpa using hs
  obtain ⟨⟨ab,ac⟩,bc⟩ := ho
  rw [LinearMap.add_apply, cup_triangle o _ _ _ _ _ hK hs, cup_triangle o _ _ _ _ _ hK hs,
    LinearMap.neg_apply, Cx.δ_apply, bd_triangle, map_add, map_sub,
    hh _ _ _ bc, hh _ _ _ ac, hh _ _ _ ab, longEdge f a b c hK, longEdge g a b c hK]
  ring

private theorem triangular (a b : ℤ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have twice (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
    Int.mul_ediv_cancel' x.even_mul_pred_self.two_dvd
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [twice, mul_add, mul_add, twice, twice]
  ring

theorem squareCochain (f : (chains ℤ K).ZC 1) :
    ∃ k : (chains ℤ K).Co 1,
      (∀ (a b : V) (hK : [a,b].toFinset ∈ K.faces), o.lt a b →
        k (sx ℤ [a,b] rfl hK) =
          f.val (sx ℤ [a,b] rfl hK) * (f.val (sx ℤ [a,b] rfl hK) - 1) / 2) ∧
      Reverses k ∧ cup o rfl f.val f.val = -(chains ℤ K).δ 1 k := by
  obtain ⟨k, hk⟩ := assign o (fun x => f.val x * (f.val x - 1) / 2)
  refine ⟨k, hk, reverses k, o.ext fun l hl hK hs => ?_⟩
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  have ho : (o.lt a b ∧ o.lt a c) ∧ o.lt b c := by simpa using hs
  obtain ⟨⟨ab,ac⟩,bc⟩ := ho
  rw [cup_triangle o _ _ _ _ _ hK hs, LinearMap.neg_apply, Cx.δ_apply, bd_triangle,
    map_add, map_sub, hk _ _ _ bc, hk _ _ _ ac, hk _ _ _ ab, longEdge f a b c hK, triangular]
  ring

theorem squareInt (x : (chains ℤ K).HC 1) : prod o (show 1 + 1 = 2 from rfl) x x = 0 := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  obtain ⟨k, _, _, hk⟩ := squareCochain o f
  rw [prod_ccl, Cx.ccl_zero]
  exact ⟨-k, (map_neg _ _).trans hk.symm⟩

theorem squareRing (hu : IsUnit (2 : R)) (x : (chains R K).HC 1) :
    prod o (show 1 + 1 = 2 from rfl) x x = 0 := by
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  obtain ⟨h, _, _, hh⟩ := anti o f f
  rw [prod_ccl, Cx.ccl_zero]
  obtain ⟨u, hu⟩ := hu
  refine ⟨(u⁻¹).val • (-h), ?_⟩
  change (chains R K).δ 1 _ = cup o rfl f.val f.val
  rw [map_smul, map_neg, ← hh, ← two_smul R (cup o rfl f.val f.val), ← hu, smul_smul, Units.inv_mul, one_smul]

theorem square : (type_of% @squareCochain) ∧ (type_of% @squareInt) ∧ (type_of% @squareRing) :=
  ⟨@squareCochain, @squareInt, @squareRing⟩

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Square

