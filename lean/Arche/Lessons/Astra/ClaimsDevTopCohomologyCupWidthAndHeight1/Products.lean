import Arche.Lessons.SimplicialCohomology.TorusHomology
import Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Square

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Products
noncomputable section

open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology Shared CupFormula TorusProducts TorusHomology

variable {R : Type} [CommRing R] {V : Type} [Finite V] [DecidableEq V] {K : Complex V}

theorem width (a a' b b' : R) :
    (a+a')*(b+b') - a*b - a'*b' = a*b' + a'*b ∧
    (chains R torus).bd 1 (z R) = 0 ∧
    cup cyclic rfl (f R).val (g R).val (z R) = 7 :=
  ⟨by ring, z_cycle, cup_z⟩

private lemma exact_zero (k : (chains R torus).Co 1) :
    (chains R torus).δ 1 k (z R) = 0 := by
  rw [Cx.δ_apply, z_cycle, map_zero]

theorem clocks (o : Directions K) (F G : (chains R K).ZC 1)
    (u : (chains R K).Co 0) :
    (∃ k l : (chains R K).Co 1,
      (∀ a b (h : [a,b].toFinset ∈ K.faces), o.lt a b →
        k (sx R [a,b] rfl h) = u (sx R [a] rfl (sub_face (by simp) h)) *
          G.val (sx R [a,b] rfl h) ∧
        l (sx R [a,b] rfl h) = F.val (sx R [a,b] rfl h) *
          u (sx R [b] rfl (sub_face (by simp) h))) ∧
      Square.Reverses k ∧ Square.Reverses l ∧
      cup o rfl ((chains R K).δ 0 u) G.val = (chains R K).δ 1 k ∧
      cup o rfl F.val ((chains R K).δ 0 u) = -(chains R K).δ 1 l) ∧
    ∀ k : (chains R torus).Co 1, (chains R torus).δ 1 k (z R) = 0 := by
  refine ⟨⟨cup o rfl u G.val, cup o rfl F.val u, ?_, Square.reverses _, Square.reverses _,
    ?_, ?_⟩, exact_zero⟩
  · intro a b h hab
    have ho : [a,b].Pairwise o.lt := by simpa using hab
    exact ⟨cup_apply o rfl u G.val [a,b] rfl h ho, cup_apply o rfl F.val u [a,b] rfl h ho⟩
  · rw [leibniz, show (chains R K).δ 1 G.val = 0 from G.property]
    simp [cup, pr_zero_right]
  · rw [leibniz, show (chains R K).δ 1 F.val = 0 from F.property]
    simp [cup, pr_zero_left]


end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Products
