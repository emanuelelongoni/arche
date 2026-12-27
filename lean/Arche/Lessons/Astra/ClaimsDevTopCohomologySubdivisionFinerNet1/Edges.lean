import Arche.Lessons.Simplicial.Chains

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Edges
open Arche.Lessons.Simplicial.Chains
noncomputable section
variable {V : Type} [Finite V] [DecidableEq V]

omit [Finite V] [DecidableEq V] in
lemma pushed (l : V → V) (x y : V) :
    push ℤ l (word ℤ [x,y]) = word ℤ [l x,l y] := by
  simp [push,word,vtx]

theorem certificate (a b m c n t : V) (l : V → V) (S : E ℤ V →ₗ[ℤ] E ℤ V)
    (ha : l a = a) (hb : l b = b) (hm : l m = b)
    (cut : S (word ℤ [a,b]) = word ℤ [a,m] + word ℤ [m,b]) :
    S (push ℤ l (word ℤ [m,b])) = 0 ∧
    S (push ℤ l (word ℤ [a,m])) = word ℤ [a,m] + word ℤ [m,b] ∧
    d ℤ (word ℤ [a,n,t] + word ℤ [n,c,t]) =
      word ℤ [a,n] + word ℤ [n,c] - word ℤ [t,c] - word ℤ [a,t] := by
  refine ⟨?_,?_,?_⟩
  · rw [pushed,hm,hb,word_zero ℤ (l := [b,b]) (by simp),map_zero]
  · rw [pushed,ha,hm,cut]
  · have e : vtx ℤ t * vtx ℤ c = -(vtx ℤ c * vtx ℤ t) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp only [map_add,word,d_join,show d ℤ (vtx ℤ t) = 1 by simpa using d_join ℤ t 1,mul_one,mul_sub,e]
    abel
end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Edges
