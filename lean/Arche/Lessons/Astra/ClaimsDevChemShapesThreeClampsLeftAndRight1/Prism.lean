import Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Shared
import Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Diagonal
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Prism
open Shared
noncomputable section

def orientation {h : ℝ} (F : Sym h) :=
  LinearMap.det F.val.toAffineEquiv.linear.toLinearMap

-- The full symmetry group contains an orientation reversal.
private lemma mirror (h : ℝ) (hh : 0 < h) : ∃ F : Sym h, orientation F = -1 := by
  refine ⟨equiv h hh (1,true),?_⟩
  rw [orientation,Shared.det]
  simp [parity]

-- The two distinguished vertices already force the identity,
-- before imposing the clamps on the remaining vertices.
theorem singles (h : ℝ) (hh : 0 < h) (i j : Fin 3) (ne : i ≠ j) :
    Nat.card (Sym h) = 12 ∧ (∃ F : Sym h, orientation F = -1) ∧
    ∀ F : Sym h, F.val (point h (i,true)) = point h (i,true) →
      F.val (point h (j,false)) = point h (j,false) →
      F.val = AffineIsometryEquiv.refl ℝ E ∧ orientation F = 1 := by
  refine ⟨?_,mirror h hh,?_⟩
  · rw [← Nat.card_congr (equiv h hh),Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_bool]
    rfl
  intro F a b
  obtain ⟨g,rfl⟩ := (equiv h hh).surjective F
  rw [moves] at a b
  have e := Diagonal.fixed j i ne.symm g (injective h hh b) (injective h hh a)
  subst g
  refine ⟨Shared.identity h hh,?_⟩
  rw [orientation,Shared.det]
  simp [parity]

-- The endpoints are interchangeable. The image of each vertex
-- determines the image of its partner.
def keeps {h : ℝ} (m : Diagonal.Perm) (F : Sym h) :=
  ∀ v, ∃ w, F.val (point h v) = point h w ∧
    F.val (point h (Diagonal.partner m v)) = point h (Diagonal.partner m w)

theorem diagonals (h : ℝ) (hh : 0 < h) (m : Diagonal.Perm) (hm : ∀ i, m i ≠ i) :
    (∃ F : Sym h, orientation F = -1) ∧ ∀ F : Sym h, keeps m F → orientation F = 1 := by
  refine ⟨mirror h hh,?_⟩
  intro F keep
  obtain ⟨g,rfl⟩ := (equiv h hh).surjective F
  have hs := Diagonal.sign m hm g (by
    intro v
    obtain ⟨w,a,b⟩ := keep v
    rw [moves] at a b
    obtain rfl := injective h hh a
    exact injective h hh b)
  rw [orientation,Shared.det,parity,hs]
  cases g.2 <;> norm_num

end
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Prism
