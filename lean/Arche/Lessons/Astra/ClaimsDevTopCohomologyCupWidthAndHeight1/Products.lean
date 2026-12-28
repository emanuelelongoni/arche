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

private abbrev mix (p q : R) : (chains R torus).ZC 1 := p • f R + q • g R

private lemma det (p q r s : R) :
    cup cyclic rfl (mix p q).val (mix r s).val (z R) = 7 * (p*s-q*r) := by
  have one (i : Fin 7) : cup cyclic rfl (mix p q).val (mix r s).val
      (sx R [i,i+1,i+3] rfl (first_face i)) = p*s := by
    obtain ⟨k1, _, _, k4, _, h1, _, h3, h4, _⟩ := kinds i
    rw [cup_triangle cyclic _ _ _ _ _ (first_face i) (by simp [h1,h3,h4])]
    simp [mix, f, g, constant_edge _ _ _ _ h1, constant_edge _ _ _ _ h4,k1,k4]
  have two (i : Fin 7) : cup cyclic rfl (mix p q).val (mix r s).val
      (sx R [i,i+2,i+3] rfl (second_face i)) = q*r := by
    obtain ⟨_, k2, _, _, k5, _, h2, h3, _, h5⟩ := kinds i
    rw [cup_triangle cyclic _ _ _ _ _ (second_face i) (by simp [h2,h3,h5])]
    simp [mix, f, g, constant_edge _ _ _ _ h2, constant_edge _ _ _ _ h5,k2,k5]
  rw [z,map_sub,map_sum,map_sum,Finset.sum_congr rfl fun i _ => one i,
    Finset.sum_congr rfl fun i _ => two i]
  simp [mul_sub]

private lemma unchanged (F G : (chains R torus).ZC 1) (u v : (chains R torus).Co 0) :
    cup cyclic rfl (F.val + (chains R torus).δ 0 u) (G.val + (chains R torus).δ 0 v)
      (z R) = cup cyclic rfl F.val G.val (z R) := by
  have hv : (chains R torus).δ 0 v ∈ (chains R torus).ZC 1 := by
    apply Cx.mem_ZC.mpr
    intro x
    rw [Cx.δ_apply, Cx.sq, map_zero]
  let G' : (chains R torus).ZC 1 := ⟨_, Submodule.add_mem _ G.property hv⟩
  obtain ⟨k, _, _, _, _, hk, _⟩ := (clocks cyclic F G' u).1
  obtain ⟨_, l, _, _, _, _, hl⟩ := (clocks cyclic F G v).1
  change cup cyclic rfl _ G'.val _ = _
  rw [cup_add_left,hk,LinearMap.add_apply,exact_zero,add_zero]
  change cup cyclic rfl _ (G.val + (chains R torus).δ 0 v) _ = _
  rw [cup_add_right,hl,LinearMap.add_apply,LinearMap.neg_apply,exact_zero,neg_zero,add_zero]

theorem order :
    (type_of% @Square.anti) ∧
    cup cyclic rfl (g R).val (f R).val (z R) = -7 ∧
    ∀ p q r s : R,
      cup cyclic rfl (p • (f R).val + q • (g R).val)
        (r • (f R).val + s • (g R).val) (z R) = 7 * (p*s-q*r) ∧
      ∀ u v : (chains R torus).Co 0,
        cup cyclic rfl (p • (f R).val + q • (g R).val + (chains R torus).δ 0 u)
          (r • (f R).val + s • (g R).val + (chains R torus).δ 0 v)
          (z R) = 7 * (p*s-q*r) := by
  refine ⟨@Square.anti, ?_, fun p q r s => ⟨det p q r s, fun u v =>
    (unchanged (mix p q) (mix r s) u v).trans (det p q r s)⟩⟩
  simpa [mix] using det (0 : R) 1 1 0


end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Products
