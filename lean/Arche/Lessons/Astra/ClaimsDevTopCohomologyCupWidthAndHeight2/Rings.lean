import Arche.Lessons.SimplicialCohomology.FalseSquare

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Rings

open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology Shared CupFormula

def Vanishes (R : Type) [CommRing R] :=
  ∀ (V : Type) [Finite V] [DecidableEq V] (K : Complex V) (o : Directions K)
    (x : (chains R K).HC 1), prod o (show 1 + 1 = 2 from rfl) x x = 0

lemma unit_two (R : Type) [CommRing R] (h : IsUnit (2 : R)) : Vanishes R :=
  fun V _ _ K o x => (FalseSquare.false_square.2.2 V K o R x).2 h

def primitive (n : ℤ) : ℤ := -(n*(n-1)/2)

lemma twice (n : ℤ) : 2 * primitive n = -(n*(n-1)) := by
  have h : 2 ∣ n*(n-1) := by
    rcases (show 2 ∣ n ∨ 2 ∣ n-1 by omega) with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  rw [primitive,mul_neg,Int.mul_ediv_cancel' h]

lemma coboundary (a b c : ℤ) (h : b-c+a = 0) :
    primitive b - primitive c + primitive a = a*b := by
  have e : c = b+a := by omega
  subst c
  nlinarith [twice a,twice b,twice (b+a)]

variable {V : Type} [Finite V] [DecidableEq V] {K : Complex V}

def edgeCo (o : Directions K) (f : (chains ℤ K).Co 1) : (chains ℤ K).Co 1 :=
  values o 1 fun l => primitive (f (proj ℤ K 1 (word ℤ l)))

lemma edgeCo_sx (o : Directions K) (f : (chains ℤ K).Co 1) (a b : V)
    (hK : [a,b].toFinset ∈ K.faces) (h : o.lt a b) :
    edgeCo o f (sx ℤ [a,b] rfl hK) = primitive (f (sx ℤ [a,b] rfl hK)) := by
  rw [edgeCo,values_sx o _ _ _ _ (by simpa using h)]
  exact congrArg (fun x => primitive (f x)) (proj_val (sx ℤ [a,b] rfl hK))

lemma integer_primitive (o : Directions K) (f : (chains ℤ K).ZC 1) :
    (chains ℤ K).δ 1 (edgeCo o f.val) = cup o (show 1+1=2 from rfl) f.val f.val := by
  refine o.ext fun l hl hK hs => ?_
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  obtain ⟨⟨ab,ac⟩,bc⟩ : (o.lt a b ∧ o.lt a c) ∧ o.lt b c := by simpa using hs
  have h := Cx.mem_ZC.mp f.property (sx ℤ [a,b,c] rfl hK)
  rw [bd_triangle,map_add,map_sub] at h
  rw [Cx.δ_apply,bd_triangle,map_add,map_sub,edgeCo_sx _ _ _ _ _ bc,
    edgeCo_sx _ _ _ _ _ ac,edgeCo_sx _ _ _ _ _ ab,cup_triangle o _ _ _ _ _ hK hs]
  exact coboundary _ _ _ h

lemma integers : Vanishes ℤ := by
  intro V _ _ K o x
  obtain ⟨f,rfl⟩ := Cx.ccl_onto x
  rw [prod_ccl]
  exact (Cx.ccl_zero _).mpr ⟨_,integer_primitive o f⟩

theorem certificate :
    Vanishes ℚ ∧ Vanishes ℤ ∧ ¬ Vanishes (ZMod 2) ∧ Vanishes (ZMod 3) := by
  refine ⟨unit_two _ (by norm_num),integers,?_,unit_two _ (isUnit_iff_ne_zero.mpr (by decide))⟩
  obtain ⟨x,hx⟩ := FalseSquare.false_square.1
  exact fun h => hx (ofOrder _) (h _ _ _ x)

end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Rings
