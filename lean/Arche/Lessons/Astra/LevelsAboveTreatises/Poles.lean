import Arche.Lessons.Linear.PoleCountingEquation
namespace Arche.Lessons.Astra.LevelsAboveTreatises.Poles
open Matrix Arche.Lessons.Linear.PolesOfRotationGroup Arche.Lessons.Linear.PoleCountingEquation
variable (G : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite G]

theorem certificate (hN : 1 < Nat.card G) :
    Equation G ∧ Row (Nat.card G) (sortedOrders G) ∧
    ((∃ p : Fin 3 → ℝ, p ≠ -p ∧ poles G = {p,-p} ∧
      ∀ g ∈ G, g ≠ 1 → fixed g = {p,-p}) ∨
    ∃ p q r : ℕ, sortedOrders G = [p,q,r] ∧ 2 ≤ p ∧ p ≤ q ∧ q ≤ r ∧
      1/(p:ℚ) + 1/(q:ℚ) + 1/(r:ℚ) = 1 + 2/(Nat.card G:ℚ)) := by
  obtain ⟨_,eq,_,tab⟩ := poleCountingEquation G hN
  refine ⟨eq,?_⟩
  rcases tab with ⟨he,_,ht⟩ | ⟨n,hn,he,hc,_⟩ | ⟨he,hc,_⟩ | ⟨he,hc,_⟩ | ⟨he,hc,_⟩
  · refine ⟨Or.inl he, Or.inl ?_⟩
    have facts := (polesOfRotationGroup G).2.1
    have axis (g) (hg : g ∈ G) (hne : g ≠ 1) : fixed g = poles G := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ facts.2.1
      · exact fun _ hx => ⟨g,hg,hne,hx⟩
      obtain ⟨p,hp,e⟩ := facts.1 g hg hne
      rw [e,Set.ncard_pair hp,Set.ncard]
      exact ht.le
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hN
    obtain ⟨g,hg⟩ := exists_ne (1:G)
    have ne : g.val ≠ 1 := fun h => hg (Subtype.ext h)
    obtain ⟨p,hp,e⟩ := facts.1 _ g.property ne
    have pe := (axis _ g.property ne).symm.trans e
    exact ⟨p,hp,pe,fun k hk hn => (axis k hk hn).trans pe⟩
  · refine ⟨Or.inr (Or.inl ⟨n,hn,he,hc⟩),Or.inr ⟨2,2,n,he,le_rfl,le_rfl,hn,?_⟩⟩
    rw [hc]
    push_cast
    have : 0 < n := by omega
    field_simp
    <;> ring
  · refine ⟨Or.inr (Or.inr (Or.inl ⟨he,hc⟩)),Or.inr ⟨2,3,3,he,by decide,by decide,by decide,?_⟩⟩
    norm_num [hc]
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨he,hc⟩))),Or.inr ⟨2,3,4,he,by decide,by decide,by decide,?_⟩⟩
    norm_num [hc]
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨he,hc⟩))),Or.inr ⟨2,3,5,he,by decide,by decide,by decide,?_⟩⟩
    norm_num [hc]
end Arche.Lessons.Astra.LevelsAboveTreatises.Poles

