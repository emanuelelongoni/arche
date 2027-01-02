import Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared

/-! Count incidences first by Hamilton cycle, then by road. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Incidences

open Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles

open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

lemma different (i : Fin (k+3)) : i + 1 ≠ i - 1 := by
  intro h
  have e : i + (1 + 1) = i := by rw [← add_assoc, h, sub_add_cancel]
  have z : (1 : Fin (k+3)) + 1 = 0 := add_left_cancel (e.trans (add_zero i).symm)
  have := congrArg Fin.val z
  rw [Fin.val_add] at this
  change 2 % (k + 3) = 0 at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  contradiction

lemma two_at (p : Ordering k G) (u : V) :
    ((G.neighborFinset u).filter fun v => s(u,v) ∈ edgeSet p).card = 2 := by
  obtain ⟨i,rfl⟩ := p.val.surjective u
  have eq : ((G.neighborFinset (p.val i)).filter fun v => s(p.val i,v) ∈ edgeSet p) =
      {p.val (i+1),p.val (i-1)} := by
    ext v
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      rcases Sym2.eq_iff.mp hj with ⟨a,b⟩ | ⟨b,a⟩
      · have ji := p.val.injective a
        exact Or.inl (ji ▸ b.symm)
      · have ji : j = i - 1 := eq_sub_iff_add_eq.mpr (p.val.injective a)
        exact Or.inr (ji ▸ b.symm)
    · rintro (rfl | rfl)
      · exact ⟨p.property i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      · refine ⟨?_,Finset.mem_image.mpr ⟨i-1,Finset.mem_univ _,?_⟩⟩
        · simpa only [sub_add_cancel] using (p.property (i-1)).symm
        · rw [sub_add_cancel, Sym2.eq_swap]
  rw [eq, Finset.card_pair (p.val.injective.ne (different i))]

lemma total (u : V) : ∑ v ∈ G.neighborFinset u, (through G u v).card =
    (cycles G).card * 2 := by
  have count (v : V) : (through G u v).card =
      ∑ E ∈ cycles G, if s(u,v) ∈ E then 1 else 0 := by
    change ((cycles G).filter (fun E => s(u,v) ∈ E)).card = _
    rw [Finset.card_filter]
  simp_rw [count]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _E ∈ cycles G, (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro E hE
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hE
      rw [← Finset.card_filter]
      exact two_at p u
    _ = _ := by simp

/-- Each of the three incident edges is used twice. This holds in every order
and at every vertex, and the sum of the three counts is six. -/
theorem certificate (G : SimpleGraph V) (cub : Cubic G) (three : (cycles G).card = 3)
    (u : V) :
    (∑ v ∈ G.neighborFinset u, (through G u v).card) = 6 ∧
    ∀ v, G.Adj u v → (through G u v).card = 2 := by
  have six := total (G := G) u
  rw [three] at six
  refine ⟨six,?_⟩
  have atMost (v : V) (h : v ∈ G.neighborFinset u) : (through G u v).card ≤ 2 := by
    obtain ⟨m,hm⟩ := parity G cub ((G.mem_neighborFinset u v).mp h)
    have sub : through G u v ⊆ cycles G := Finset.filter_subset _ _
    have bound := Finset.card_le_card sub
    omega
  have each := (Finset.sum_eq_sum_iff_of_le atMost).mp (by
    rw [six, Finset.sum_const, neighbors G cub, smul_eq_mul])
  intro v hv
  exact each v ((G.mem_neighborFinset u v).mpr hv)

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Incidences
