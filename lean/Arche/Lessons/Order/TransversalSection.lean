import Mathlib.Data.Set.Function

namespace Arche.Lessons.Order.TransversalSection

theorem correspondence {X : Type*} (R : Setoid X) (T : Set X) :
    let p := Quotient.mk R
    let selects := fun s : Quotient R → X => Function.RightInverse s p ∧ Set.range s = T
    ((∀ c, ∃! x, x ∈ T ∧ p x = c) ↔ ∃ s, selects s) ∧
    ∀ s, selects s → (∀ t, selects t → t = s) ∧
      ∃ e : T ≃ Quotient R, (∀ x, e x = p x) ∧ ∀ c, (e.symm c).val = s c := by
  intro p selects
  have s1 (h : ∀ c, ∃! x, x ∈ T ∧ p x = c) : ∃ s, selects s := by
    choose s hs using fun c => (h c).exists
    refine ⟨s, fun c => (hs c).2, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨c,rfl⟩
      exact (hs c).1
    · exact fun hx => ⟨p x, (h _).unique (hs _) ⟨hx,rfl⟩⟩
  have s2 (s) (hs : selects s) (c) :
      (s c ∈ T ∧ p (s c) = c) ∧ ∀ x, x ∈ T ∧ p x = c → x = s c := by
    rw [← hs.2]
    refine ⟨⟨Set.mem_range_self _, hs.1 c⟩, ?_⟩
    rintro _ ⟨⟨d,rfl⟩,hd⟩
    exact congrArg s ((hs.1 d).symm.trans hd)
  refine ⟨⟨s1, ?_⟩, ?_⟩
  · rintro ⟨s,hs⟩ c
    exact ⟨s c, s2 s hs c⟩
  -- s3. Both inverse equations use the selected representative.
  intro s hs
  refine ⟨fun t ht => funext fun c => (s2 s hs c).2 _ (s2 t ht c).1, ?_⟩
  exact ⟨⟨fun x => p x, fun c => ⟨s c,(s2 s hs c).1.1⟩,
    fun x => Subtype.ext ((s2 s hs (p x)).2 x ⟨x.property,rfl⟩).symm,
    hs.1⟩, fun _ => rfl, fun _ => rfl⟩

#print axioms correspondence
end Arche.Lessons.Order.TransversalSection
