import Mathlib

namespace Arche.Lessons.Colourings.Six

open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Sparse : Prop :=
  ∀ s : Finset V, 3 ≤ s.card → (G.induce (s : Set V)).edgeFinset.card ≤ 3*s.card - 6

omit [Fintype V] in
lemma small (h : Sparse G) (s : Finset V) (hs : s.Nonempty) :
    ∃ x ∈ s, (s.filter (G.Adj x)).card ≤ 5 := by
  by_cases hn : 3 ≤ s.card
  · let H := G.induce (s : Set V)
    have bound : ∑ v, H.degree v < ∑ _v : (s : Set V), (6 : ℕ) := by
      rw [H.sum_degrees_eq_twice_card_edges]
      have he : H.edgeFinset.card ≤ 3*s.card - 6 := h s hn
      simp only [sum_const, card_univ, nsmul_eq_mul]
      simp
      omega
    obtain ⟨v, _, hv⟩ := exists_lt_of_sum_lt bound
    refine ⟨v.val, v.property, ?_⟩
    have eq : s.filter (G.Adj v.val) = (H.neighborFinset v).image Subtype.val := by
      ext w
      simp only [mem_filter, mem_image, mem_neighborFinset]
      constructor
      · exact fun a => ⟨⟨w,a.1⟩,a.2,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.property,hu⟩
    rw [eq, card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree]
    exact Nat.le_of_lt_succ hv
  · obtain ⟨v,hv⟩ := hs
    exact ⟨v,hv,(card_filter_le _ _).trans (by omega)⟩

omit [Fintype V] in
lemma extend (h : Sparse G) (s : Finset V) :
    ∃ c : V → Fin 6, ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v,hv,hd⟩ := small G h s hs
    obtain ⟨c,hc⟩ := ih _ (erase_ssubset hv)
    let banned := (s.filter (G.Adj v)).image c
    have hb : banned.card ≤ 5 := card_image_le.trans hd
    obtain ⟨a,ha⟩ : ∃ a : Fin 6, a ∉ banned := by
      by_contra! hall
      have eq : banned = univ := eq_univ_of_forall hall
      simp [eq] at hb
    have safe : ∀ w ∈ s, G.Adj v w → a ≠ c w := by
      intro w hw e eq
      exact ha (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,e⟩,eq.symm⟩)
    refine ⟨fun w => if w = v then a else c w, ?_⟩
    intro x hx y hy e
    by_cases ex : x = v
    · subst x
      simpa [e.ne.symm] using safe y hy e
    by_cases ey : y = v
    · subst y
      simpa [ex] using (safe x hx e.symm).symm
    simpa [ex,ey] using hc x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) e

/-- comb.chromatic.six.proof -/
theorem six (h : Sparse G) : G.Colorable 6 := by
  obtain ⟨c,hc⟩ := extend G h univ
  exact ⟨SimpleGraph.Coloring.mk c (fun {x y} e => hc x (mem_univ _) y (mem_univ _) e)⟩

end Arche.Lessons.Colourings.Six
