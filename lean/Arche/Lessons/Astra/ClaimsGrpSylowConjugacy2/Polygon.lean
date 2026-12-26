import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
import Arche.Lessons.Catalogue.Sylow.DihedralGroups

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Polygon

open DihedralGroup
open scoped Matrix
open Arche.Lessons.Astra.ZooDihedralGroups1.Geometry
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
open Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon hiding r
open Arche.Lessons.Next.N11Portraits.PolygonGroup
open Arche.Lessons.Catalogue.Sylow.DihedralGroups

noncomputable section

variable {n : ℕ} [NeZero n]

theorem mirrors (hn : 3 ≤ n) :
    Function.Injective (plane n) ∧ (plane n).range = D n ∧
    Nat.card (D n) = 2*n ∧ (Set.range (plane n ∘ sr)).ncard = n ∧
    (∀ k : ZMod n, AngleFacts n k.val ∧
      ∀ z, xy (plane n (sr k) z) = mirrorMat (theta n k.val) *ᵥ xy z) ∧
    (Odd n → ∀ i j : ZMod n, ∃ t, r t * sr i * (r t)⁻¹ = sr j) ∧
    (Even n →
      (∀ i j : ZMod n, IsConj (sr i) (sr j) ↔ j.val % 2 = i.val % 2) ∧
      (∀ e : ℕ, e ≤ 1 → {g : DihedralGroup n | ∃ j, g = sr j ∧ j.val % 2 = e}.ncard = n/2) ∧
      ∀ k : ZMod n,
        (Even k.val → (fixedVerts k).ncard = 2 ∧ swaps k = ∅) ∧
        (Odd k.val → fixedVerts k = ∅ ∧ (swaps k).ncard = 2)) := by
  refine ⟨plane_injective,plane_range hn,?_,?_,?_,?_,?_⟩
  · rw [← plane_range hn, ← Nat.card_congr (MonoidHom.ofInjective (plane_injective (n := n))).toEquiv,
      DihedralGroup.nat_card]
  · rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofInjective (plane n ∘ sr)
      (plane_injective.comp (fun _ _ => sr.inj))),Nat.card_zmod]
  · intro k
    refine ⟨facts _,fun z => ?_⟩
    simpa [σ,ρ] using (matrices (n := n) k.val z).2
  · intro ho i j
    obtain ⟨t,rfl⟩ := (covers i j).mpr (fun he => (Nat.not_even_iff_odd.mpr ho he).elim)
    exact ⟨t,by simp only [r_mul_sr,inv_r,sr_mul_r,sr.injEq];ring⟩
  · intro he
    refine ⟨?_, half_count he, ?_⟩
    · intro i j
      change sr j ∈ conjugatesOf (sr i) ↔ _
      rw [direct_orbit]
      simp [orbit,he]
    · intro k
      obtain ⟨a,b⟩ := even_axes hn he k
      constructor
      · intro h
        obtain ⟨x,hx,f,s⟩ := a h
        exact ⟨Set.ncard_eq_two.mpr ⟨_,_,hx,f⟩,s⟩
      · intro h
        obtain ⟨x,hx,s,f⟩ := b h
        exact ⟨f,Set.ncard_eq_two.mpr ⟨_,_,hx,s⟩⟩

end
end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Polygon
