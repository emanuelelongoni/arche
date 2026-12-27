import Mathlib

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Rows

theorem certificate {M : Type*} (op : M → M → M) (e : M) (right : ∀ a, op a e = a) :
    ((∀ a b x, op (op a b) x = op a (op b x)) ↔ ∀ a b, ∃ c, op a ∘ op b = op c) ∧
    (∀ a b c, op a ∘ op b = op c → c = op a b) ∧
    (∀ T : Set M, (∀ U : Set M, T ⊆ U → (∀ a ∈ U, ∀ b ∈ U, op a b ∈ U) → U = Set.univ) →
      (∀ a, ∀ b ∈ T, ∃ c, op a ∘ op b = op c) → ∀ a b x, op (op a b) x = op a (op b x)) := by
  have recover (a b c) (h : op a ∘ op b = op c) : c = op a b := by
    simpa only [Function.comp_apply,right] using (congrFun h e).symm
  have middle (b) (h : ∀ a, ∃ c, op a ∘ op b = op c) (a x) :
      op (op a b) x = op a (op b x) := by
    obtain ⟨c,hc⟩ := h a
    rw [← recover a b c hc]
    exact (congrFun hc x).symm
  refine ⟨⟨fun h a b => ⟨op a b,funext fun x => (h a b x).symm⟩,
    fun h a b => middle b (fun u => h u b) a⟩,recover,?_⟩
  intro T gen test
  let U : Set M := {s | ∀ a x, op (op a s) x = op a (op s x)}
  have all : U = Set.univ := by
    apply gen
    · exact fun b hb => middle b (fun a => test a b hb)
    · intro s hs t ht a x
      rw [← hs a t, ht, hs, ht]
  intro a b x
  have hb : b ∈ U := by rw [all]; trivial
  exact hb a x

end Arche.Lessons.Astra.FreeWordsAndRelations1.Rows
