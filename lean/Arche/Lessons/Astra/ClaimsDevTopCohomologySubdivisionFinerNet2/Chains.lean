import Arche.Lessons.SimplicialCohomology.Shared

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Chains
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology.Shared
noncomputable section

theorem pushLeft {V : Type} (a b m : V) (l : V → V)
    (ha : l a = a) (hb : l b = b) (hm : l m = a ∨ l m = b) :
    push ℤ l (word ℤ [a,m] + word ℤ [m,b]) = word ℤ [a,b] := by
  rw [map_add]
  have z (x : V) : word ℤ [x,x] = 0 := word_zero ℤ (by simp)
  rcases hm with h|h <;> simp [Boundary.onWord,ha,hb,h,z]

-- The two coordinates at a,b give the vertex group, and [a,b] generates the edge group.
def boundary : ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun k := (-k,k)
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp

theorem swap (f₀ : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) (f₁ : ℤ →ₗ[ℤ] ℤ) (k : ℤ)
    (ha : f₀ (1,0) = (0,1)) (hb : f₀ (0,1) = (1,0))
    (comm : ∀ x, boundary (f₁ x) = f₀ (boundary x)) (hk : f₁ 1 = k) : k = -1 := by
  have e := comm 1
  rw [hk,show boundary 1 = (0,1) - (1,0) by simp [boundary],map_sub,ha,hb] at e
  simpa [boundary] using congrArg Prod.snd e

theorem cycle {A B : Cx ℤ} {φ ψ : Cx.Hom A B} (h : Cx.Hty φ ψ) (n : ℕ)
    (z : A.X n) (hz : z ∈ A.Z n) : B.bd n (h.h n z) = φ.f n z - ψ.f n z := by
  cases n with
  | zero => exact h.low z
  | succ i =>
    have e : A.bd i z = 0 := hz
    simpa only [e,map_zero,add_zero] using h.high i z

theorem fill {V : Type} [Finite V] [DecidableEq V] (L : Complex V) (p : V)
    (cone : ∀ s ∈ L.faces, insert p s ∈ L.faces) (n : ℕ) (hn : 1 ≤ n)
    (c : E ℤ V) (hc : c ∈ Z ℤ L false (n+1)) :
    vtx ℤ p * c ∈ C ℤ L (n+2) ∧ d ℤ (vtx ℤ p * c) = c ∧ c ∈ B ℤ L false (n+1) := by
  have hd : d ℤ c = 0 := by
    have h := LinearMap.mem_ker.mp hc.2
    simpa [diff,show 1 < n+1 by omega] using h
  have hi := join_mem ℤ (L := L) p (fun s hs _ => cone s hs) hc.1
  have he : d ℤ (vtx ℤ p * c) = c := by rw [d_join,hd,mul_zero,sub_zero]
  exact ⟨hi,he,_,hi,by simpa [diff] using he⟩

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Chains
