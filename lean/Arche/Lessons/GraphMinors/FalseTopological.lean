import Arche.Lessons.GraphMinors.Lift

open SimpleGraph
namespace Arche.Lessons.GraphMinors.FalseTopological

/-- The graph of the witness. The vertices `x, y, 1, 2, 3, 4` are the numbers `0, 1, 2, 3, 4, 5`. -/
def G : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((2 ≤ a ∧ 2 ≤ b) ∨
    s(a, b) ∈ [s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)])
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.imp And.symm (by rw [Sym2.eq_swap (a := b)]; exact id)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun a b => by unfold G; infer_instance

/-- The branch sets `{x, y}, {1}, {2}, {3}, {4}`. -/
def B : Fin 5 → Set (Fin 6) := ![{0, 1}, {2}, {3}, {4}, {5}]

lemma minor : IsMinor K5 G := by
  have e01 : G.Adj 0 1 := by decide
  refine ⟨B, fun h => connected_iff.2 ?_, ?_, ?_⟩
  · fin_cases h <;> simp [B, Relation.ReflTransGen.refl, Link]
    exact ⟨.single ⟨e01, by simp, by simp⟩, .single ⟨e01.symm, by simp, by simp⟩⟩
  · intro h k; fin_cases h <;> fin_cases k <;> simp [B]
  · intro h k; fin_cases h <;> fin_cases k <;> simp [B] <;> decide

/-- `x` and `y` have three neighbours. -/
lemma three (v : Fin 6) (h : v = 0 ∨ v = 1) : (G.neighborSet v).ncard = 3 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  rcases h with rfl | rfl <;> decide

lemma no_subdivision : ¬ HasSubdiv K5 G := by
  rintro ⟨b, L, S⟩
  -- the five branch vertices are among `1, 2, 3, 4`
  have h : ∀ h, b h ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by
    intro h
    have f := S.four h
    have n : ¬ (b h = 0 ∨ b h = 1) := fun q => by rw [three _ q] at f; omega
    revert n; generalize b h = v; revert v; decide
  have := Finset.card_le_card_of_injOn b (s := Finset.univ) (fun i _ => h i) S.inj.injOn
  simp at this

/-- comb.minors.false-topological.witness. `K5` is a minor of `G`, but `G` contains no subdivision
of `K5`. The graph `K33` is a subgraph, with the groups `{x, 3, 4}` and `{y, 1, 2}`. The last part
is the general statement quoted at the end of the witness. -/
theorem witness :
    (IsMinor K5 G ∧ ¬ HasSubdiv K5 G) ∧
    (∀ a ∈ ({0, 4, 5} : Finset (Fin 6)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 6)), G.Adj a b) ∧
    HasSubdiv K33 G ∧
    (∀ (V W : Type) [Finite V] [Finite W] (H : SimpleGraph W) (G' : SimpleGraph V),
      (∀ h, (H.neighborSet h).ncard ≤ 3) → IsMinor H G' → HasSubdiv H G') := by
  refine ⟨⟨minor, no_subdivision⟩, by decide, ?_, fun V W _ _ H G' => Lift.lift.1 W H⟩
  refine hasSubdiv_of_hom (Sum.elim ![0, 4, 5] ![1, 2, 3]) (by decide) ?_
  rintro (i | i) (j | j) e <;> simp at e <;> fin_cases i <;> fin_cases j <;> decide

end Arche.Lessons.GraphMinors.FalseTopological
