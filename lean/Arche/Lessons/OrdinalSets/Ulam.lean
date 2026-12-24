import Mathlib
import Arche.Lessons.OrdinalSets.OmegaOne
namespace Arche.Lessons.OrdinalSets.Ulam
open Set OmegaOne

/-- logic.sets.ulam.proof. A stationary entry per column and an uncountable row. -/
theorem split : ∃ T : Set (Set W), ¬ T.Countable ∧ (∀ S ∈ T, Stationary S) ∧
    T.PairwiseDisjoint id := by
  classical
  have inj (a : W) : ∃ g : Iio a → ℕ, Function.Injective g :=
    (initial a).to_subtype.exists_injective_nat
  choose g hg using inj
  let A (n : ℕ) (b : W) := {a : W | ∃ h : b < a, g a ⟨b,h⟩ = n}
  have column (b : W) : ∃ n, Stationary (A n b) := by
    by_contra! bad
    unfold Stationary at bad
    push Not at bad
    choose C hc avoid using bad
    obtain ⟨a,ha,ba⟩ := (meet C hc).2 b
    exact Set.not_nonempty_iff_eq_empty.mpr (avoid (g a ⟨b,ba⟩)) ⟨a,⟨ba,rfl⟩,mem_iInter.mp ha _⟩
  choose row hr using column
  have many : ∃ n, ¬ {b | row b = n}.Countable := by
    by_contra! h
    apply large
    rw [← countable_univ_iff]
    exact (countable_iUnion h).mono (fun b _ => mem_iUnion.mpr ⟨row b,rfl⟩)
  obtain ⟨n,hn⟩ := many
  have stat (b : W) (hb : row b = n) : Stationary (A n b) := hb ▸ hr b
  have unique {a b c} (h : a ∈ A n b) (k : a ∈ A n c) : b = c := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact congrArg Subtype.val (hg a (hp.trans hq.symm))
  refine ⟨A n '' {b | row b = n}, fun hc => hn (countable_of_injective_of_countable_image ?_ hc), ?_, ?_⟩
  · intro b hb c _ e
    obtain ⟨a,ha,_⟩ := stat b hb univ ⟨fun _ _ _ => trivial, fun x => by
      obtain ⟨y,hy⟩ := higher x
      exact ⟨y,trivial,hy⟩⟩
    exact unique ha (show a ∈ A n c from by rw [← e]; exact ha)
  · rintro _ ⟨b,hb,rfl⟩
    exact stat b hb
  · rintro _ ⟨b,_,rfl⟩ _ ⟨c,_,rfl⟩ ne
    exact disjoint_left.mpr fun _ p q => ne (congrArg (A n) (unique p q))
end Arche.Lessons.OrdinalSets.Ulam
