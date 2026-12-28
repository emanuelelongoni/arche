import Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Chain
import Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.CubeOrders
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Puzzle
open Set
noncomputable section
open Arche.Lessons.Next.N2Pieces.CubeGroup Equiv
open Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Cube Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Chain

/-- At each stage we move a marked sticker to distinct positions while
fixing all earlier ones. Multiplying the resulting lower bounds reaches
the full order allowed by parity, edge flips and corner twists. -/
theorem bound : Nat.card B ≤ Nat.card P := by
  rw [CubeOrders.orders.1]
  apply le_trans _ empty_bound
  change 43252003274489856000 ≤ Nat.card (F s0)
  have h := positive s18
  have h17 := l17
  have h16 := l16
  have h15 := l15
  have h14 := l14
  have h13 := l13
  have h12 := l12
  have h11 := l11
  have h10 := l10
  have h9 := l9
  have h8 := l8
  have h7 := l7
  have h6 := l6
  have h5 := l5
  have h4 := l4
  have h3 := l3
  have h2 := l2
  have h1 := l1
  have h0 := l0
  omega

/-- The cycle has exactly eleven edges and the displayed permutation
is its action on edge positions, independent of the sticker chosen. -/
theorem certificate :
    Nat.card Sticker = 48 ∧
    Nat.card P = 43252003274489856000 ∧
    Nat.card P = 2^27 * 3^14 * 5^3 * 7^2 * 11 ∧
    (∃ a : P, orderOf a = 11 ∧ ∃ t : Perm (Fin 12), t.cycleType = {11} ∧
      ∀ (i : Fin 12) (j : ZMod 2), ∃ k, a.val (.inr (i,j)) = .inr (t i,k)) ∧
    (∃ a : P, orderOf a = 7) ∧ (∃ a : P, orderOf a = 5) ∧ ¬ ∃ a : P, orderOf a = 13 := by
  obtain ⟨full,hinj,hcard⟩ := generation bound
  obtain ⟨n,e,⟨a,ha,ht⟩,⟨b,hb⟩,⟨c,hc⟩,_⟩ := CubeOrders.orders
  let lift (g : B) : P := ⟨push g,by rw [full]; exact ⟨g,rfl⟩⟩
  have ord (g : B) : orderOf (lift g) = orderOf g := by
    rw [← Subgroup.orderOf_coe]; exact orderOf_injective push hinj g
  refine ⟨by simp, hcard.trans n,hcard.trans e,
    ⟨lift a,(ord a).trans ha,a.τ,ht,fun i j => ⟨a.y (a.τ i) + j,rfl⟩⟩,
    ⟨lift b,(ord b).trans hb⟩,⟨lift c,(ord c).trans hc⟩,?_⟩
  rintro ⟨g,hg⟩
  have d := orderOf_dvd_natCard g
  rw [hg,hcard,n] at d
  contradiction
end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Puzzle
