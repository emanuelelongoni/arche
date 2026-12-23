import Mathlib

namespace Arche.Lessons.InfiniteSets.Bernstein

open Function
variable {X Y : Type*}

private def starts {A : Type*} (d : A → A) (S : Set A) (a : A) :=
  ∃ b ∈ S, b ∉ Set.range d ∧ ∃ n : ℕ, d^[n] b = a

private lemma along {A : Type*} {d : A → A} (hd : Injective d) (S : Set A) (a : A) :
    starts d S (d a) ↔ starts d S a := by
  constructor
  · rintro ⟨b,hb,h,n,e⟩
    cases n with
    | zero => exact (h ⟨a,e.symm⟩).elim
    | succ n => rw [iterate_succ_apply'] at e; exact ⟨b,hb,h,n,hd e⟩
  · rintro ⟨b,hb,h,n,rfl⟩
    exact ⟨b,hb,h,n+1,by rw [iterate_succ_apply']⟩

private lemma separate {A : Type*} {d : A → A} (hd : Injective d)
    {S T : Set A} (hst : Disjoint S T) {a : A} :
    starts d S a → ¬ starts d T a := by
  rintro ⟨b,hb,h,n,rfl⟩
  induction n with
  | zero =>
    rintro ⟨c,hc,_,m,e⟩
    cases m with
    | zero => exact Set.disjoint_left.mp hst hb (show b ∈ T from (show c = b from e) ▸ hc)
    | succ m => rw [iterate_succ_apply'] at e; exact h ⟨_,e⟩
  | succ n => rw [iterate_succ_apply', along hd]; assumption

/-- set.size.schroeder-bernstein.proof — follow the two sorts of roots on the tagged union. -/
theorem ancestors (f : X → Y) (g : Y → X) (hf : Injective f) (hg : Injective g) :
    Nonempty (X ≃ Y) := by
  classical
  let d : X ⊕ Y → X ⊕ Y := Sum.elim (Sum.inr ∘ f) (Sum.inl ∘ g)
  have hd : Injective d := by
    rintro (x|y) (u|v) e <;> simp [d,hf.eq_iff,hg.eq_iff] at e ⊢ <;> assumption
  let A := starts d (Set.range Sum.inl)
  let B := starts d (Set.range Sum.inr)
  have exclusive : ∀ a, A a → ¬ B a := fun _ => separate hd (by
    apply Set.disjoint_left.mpr; rintro _ ⟨x,rfl⟩ ⟨y,e⟩; cases e)
  -- Neither predicate means the line never ends.
  have bf (x) : B (.inr (f x)) ↔ B (.inl x) := along hd _ (.inl x)
  have bg (y) : B (.inl (g y)) ↔ B (.inr y) := along hd _ (.inr y)
  have parentX (x) (hx : B (.inl x)) : ∃ y, g y = x := by
    by_contra h
    apply exclusive _ _ hx
    refine ⟨_,⟨x,rfl⟩,?_,0,rfl⟩
    rintro ⟨y|y,e⟩
    · cases e
    · exact h ⟨y,Sum.inl.inj e⟩
  have parentY (y) (hy : ¬ B (.inr y)) : ∃ x, f x = y := by
    by_contra h
    apply hy
    refine ⟨_,⟨y,rfl⟩,?_,0,rfl⟩
    rintro ⟨x|x,e⟩
    · exact h ⟨x,Sum.inr.inj e⟩
    · cases e
  let H (x : X) := if h : B (.inl x) then (parentX x h).choose else f x
  have inv (x) (h : B (.inl x)) : g (H x) = x := by
    simp only [H,dite_eq_left h]; exact (parentX x h).choose_spec
  have same (x) : B (.inr (H x)) ↔ B (.inl x) := by
    by_cases h : B (.inl x)
    · rw [← bg, inv x h]
    · simp only [H,dite_eq_right h,bf]
  refine ⟨Equiv.ofBijective H ⟨?_,?_⟩⟩
  · intro x z e
    have t := (same x).symm.trans (e ▸ same z : B (.inr (H x)) ↔ B (.inl z))
    by_cases h : B (.inl x)
    · exact (inv x h).symm.trans ((congrArg g e).trans (inv z (t.mp h)))
    · exact hf (by simpa only [H,dite_eq_right h,dite_eq_right (mt t.mpr h)] using e)
  · intro y
    by_cases h : B (.inr y)
    · exact ⟨g y,hg (inv _ ((bg y).mpr h))⟩
    · obtain ⟨x,rfl⟩ := parentY y h
      exact ⟨x,dite_eq_right (mt (bf x).mpr h)⟩

end Arche.Lessons.InfiniteSets.Bernstein
