import Arche.Lessons.SimplicialCohomology.Subdivision
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Edges
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology.Shared Arche.Lessons.SimplicialCohomology.Subdivision
noncomputable section

variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

theorem certificate (a b : V) (h : a < b) (hab : [a,b].toFinset ∈ K.faces)
    (x y m : Simp K) (hx : x.val = [a].toFinset) (hy : y.val = [b].toFinset)
    (hm : m.val = [a,b].toFinset)
    (h₁ : [x,m].toFinset ∈ (bary K).faces) (h₂ : [m,y].toFinset ∈ (bary K).faces) :
    ((S ℤ K).comp (pushHom last_map)).f 1 (sx ℤ [m,y] rfl h₂) = 0 ∧
    (((S ℤ K).comp (pushHom last_map)).f 1 (sx ℤ [x,m] rfl h₁)).val =
      word ℤ [x,m] + word ℤ [m,y] ∧
    ∀ A n c t : Simp K, d ℤ (word ℤ [A,n,t] + word ℤ [n,c,t]) =
      word ℤ [A,n] + word ℤ [n,c] - word ℤ [t,c] - word ℤ [A,t] := by
  have ha : [a].toFinset ∈ K.faces := hx ▸ x.property.1
  have hb : [b].toFinset ∈ K.faces := hy ▸ y.property.1
  have lx : last K x = a := by simpa [hx] using last_mem x
  have ly : last K y = b := by simpa [hy] using last_mem y
  have lm : last K m = b := by
    have he := last_mem m
    have le : b ≤ last K m := Finset.le_max' m.val b (by simp [hm])
    simp [hm] at he
    exact he.resolve_left (fun e => h.not_ge (e ▸ le))
  refine ⟨?_,?_,?_⟩
  · have e : (pushHom last_map).f 1 (sx ℤ [m,y] rfl h₂) = 0 := by
      apply Subtype.ext
      change push ℤ (last K) (word ℤ [m,y]) = 0
      rw [Boundary.onWord]
      simp only [List.map_cons,List.map_nil,lm,ly]
      exact word_zero ℤ (by simp)
    change (S ℤ K).f 1 ((pushHom last_map).f 1 _) = 0
    rw [e,map_zero]
  · have e : (pushHom last_map).f 1 (sx ℤ [x,m] rfl h₁) = sx ℤ [a,b] rfl hab := by
      apply Subtype.ext
      change push ℤ (last K) (word ℤ [x,m]) = word ℤ [a,b]
      simp [Boundary.onWord,lx,lm]
    have bd : (chains ℤ K).bd 0 (sx ℤ [a,b] rfl hab) =
        sx ℤ [b] rfl hb - sx ℤ [a] rfl ha := by
      apply Subtype.ext
      rw [bd_val]
      change d ℤ (word ℤ [a,b]) = word ℤ [b] - word ℤ [a]
      simp only [word,mul_one,d_join,d_vtx]
    change cut ℤ K 1 ((pushHom last_map).f 1 _) = _
    rw [e,cut_simplex (n := 0) _ _ _ (by simp [h.ne]),bd,map_sub,cut_vertex,cut_vertex]
    have ex : (⟨[a].toFinset,ha,by simp⟩ : Simp K) = x := Subtype.ext hx.symm
    have ey : (⟨[b].toFinset,hb,by simp⟩ : Simp K) = y := Subtype.ext hy.symm
    have em : (⟨[a,b].toFinset,hab,by simp⟩ : Simp K) = m := Subtype.ext hm.symm
    rw [ex,ey,em,mul_sub,show vtx ℤ m * vtx ℤ x = -(vtx ℤ x * vtx ℤ m) from
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]
    simp [word,add_comm]
  · intro A n c t
    have e : vtx ℤ t * vtx ℤ c = -(vtx ℤ c * vtx ℤ t) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp only [map_add,word,d_join,d_vtx,mul_one,mul_sub,e]
    abel
end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Edges
