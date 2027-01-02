import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic

namespace Arche.Lessons.Next.N8Compact.FiniteChoices

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
universe u v w

/-- A choice is a map `f` on `V` with `f x ∈ F x` for all `x`. -/
def IsChoice {V : Type u} {A : Type v} (F : V → Set A) (f : V → A) : Prop := ∀ x, f x ∈ F x

/-- The values at the places in the finite set `E` determine whether a choice satisfies `C`. -/
def DeterminedBy {V : Type u} {A : Type v} (F : V → Set A) (C : (V → A) → Prop)
    (E : Finset V) : Prop :=
  ∀ f g, IsChoice F f → IsChoice F g → (∀ x ∈ E, f x = g x) → (C f ↔ C g)

/-- A constant for each place and a relation symbol with one place for each value. -/
abbrev lang (V : Type u) (A : Type v) : FirstOrder.Language.{u, v} where
  Functions n := {_x : V // n = 0}
  Relations n := {_a : A // n = 1}

variable {V : Type u} {A : Type v}

/-- The sentence `R_a(c_x)`. -/
def lit (x : V) (a : A) : (lang V A).Sentence :=
  Relations.formula (L := lang V A) (n := 1) ⟨a, rfl⟩ fun _ => .func (l := 0) ⟨x, rfl⟩ Fin.elim0

section Theory
variable (F : V → Set A) [∀ x, Finite (F x)] {I : Type w} (C : I → (V → A) → Prop)
  (E : I → Finset V)

open scoped Classical in
/-- Exactly one of the finitely many sentences `R_a(c_x)` with `a ∈ F x` is true. -/
noncomputable def one (x : V) : (lang V A).Sentence :=
  Formula.iSup fun a : F x => Formula.iInf fun b : F x =>
    if b = a then lit x b.1 else (lit x b.1).not

/-- The families of values on `E i` that satisfy the condition `C i`. -/
abbrev Good (i : I) := {b : (x : E i) → F x.1 //
  ∃ f, IsChoice F f ∧ (∀ x : E i, f x.1 = (b x).1) ∧ C i f}

/-- For one of the finitely many families that satisfy the condition, `R_{b x}(c_x)` is true for
all `x` in `E i`. If there is no such family, this is the empty disjunction `⊥`. -/
noncomputable def cond (i : I) : (lang V A).Sentence :=
  Formula.iSup fun b : Good F C E i => Formula.iInf fun x : E i => lit x.1 (b.1 x).1

/-- The theory of Step 1, as a family of sentences. -/
noncomputable def sentence : V ⊕ I → (lang V A).Sentence := Sum.elim (one F) (cond F C E)

variable {F C E}

theorem one_iff (M : Type*) [(lang V A).Structure M] (x : V) :
    M ⊨ one F x ↔ ∃ a : F x, ∀ b : F x, M ⊨ lit x b.1 ↔ b = a := by
  unfold Sentence.Realize
  simp only [one, Formula.realize_iSup, Formula.realize_iInf]
  refine exists_congr fun a => forall_congr' fun b => ?_
  split <;> simp_all [Formula.realize_not]

theorem cond_iff (M : Type*) [(lang V A).Structure M] (i : I) :
    M ⊨ cond F C E i ↔ ∃ b : Good F C E i, ∀ x : E i, M ⊨ lit x.1 (b.1 x).1 := by
  unfold Sentence.Realize
  simp only [cond, Formula.realize_iSup, Formula.realize_iInf]

/-- Step 2: a choice that satisfies the conditions in `t` gives a model of all sentences for the
places and of the sentences for the conditions in `t`. Its elements are those of `V`, or there is
one element if `V` is empty. -/
theorem finite_part (t : Finset I) (f : V → A) (hf : IsChoice F f) (ht : ∀ i ∈ t, C i f) :
    ∃ (X : Type u) (_ : Nonempty X) (_ : (lang V A).Structure X),
      (∀ x, X ⊨ one F x) ∧ ∀ i ∈ t, X ⊨ cond F C E i := by
  obtain ⟨X, hX, name, inj⟩ : ∃ X : Type u, Nonempty X ∧ ∃ j : V → X, Function.Injective j := by
    rcases isEmpty_or_nonempty V with h | h
    · exact ⟨PUnit, inferInstance, h.elim, fun x => h.elim x⟩
    · exact ⟨V, h, id, Function.injective_id⟩
  let S : (lang V A).Structure X :=
    { funMap := fun c _ => name c.1
      RelMap := fun {_} R y => ∃ x, y ⟨0, by have := R.2; omega⟩ = name x ∧ f x = R.1 }
  have val (x : V) (a : A) : X ⊨ lit x a ↔ f x = a := by
    change (∃ y, name x = name y ∧ f y = a) ↔ f x = a
    exact ⟨fun ⟨y, h, e⟩ => inj h ▸ e, fun e => ⟨x, rfl, e⟩⟩
  refine ⟨X, hX, S, fun x => ?_, fun i hi => ?_⟩
  · exact (one_iff X x).mpr ⟨⟨f x, hf x⟩, fun b => by rw [val, Subtype.ext_iff, eq_comm]⟩
  · exact (cond_iff X i).mpr
      ⟨⟨fun x => ⟨f x.1, hf x.1⟩, f, hf, fun _ => rfl, ht i hi⟩, fun x => (val _ _).mpr rfl⟩

/-- Step 2, the compactness theorem applied to the theory. -/
theorem satisfiable (h : ∀ t : Finset I, ∃ f, IsChoice F f ∧ ∀ i ∈ t, C i f) :
    IsSatisfiable (Set.range (sentence F C E) : (lang V A).Theory) := by
  classical
  refine isSatisfiable_iff_isFinitelySatisfiable.mpr fun s hs => ?_
  rw [← Set.image_univ] at hs
  obtain ⟨p, -, rfl⟩ := Finset.subset_set_image_iff.mp hs
  -- only finitely many conditions occur
  obtain ⟨f, hf, hC⟩ := h (p.preimage Sum.inr Sum.inr_injective.injOn)
  obtain ⟨X, _, _, h1, h2⟩ := finite_part (E := E) _ f hf hC
  have : X ⊨ ((p.image (sentence F C E) : Finset _) : (lang V A).Theory) := by
    refine ⟨fun φ hφ => ?_⟩
    obtain ⟨x | i, hi, rfl⟩ := Finset.mem_image.mp hφ
    · exact h1 x
    · exact h2 i (Finset.mem_preimage.mpr hi)
  exact Model.isSatisfiable X

end Theory

/-- logic.compact.finite-choices.proof. If any finitely many of the conditions are satisfied by
some choice, one choice satisfies all conditions. -/
theorem finite_choices (F : V → Set A) (hfin : ∀ x, (F x).Finite) (_hne : ∀ x, (F x).Nonempty)
    {I : Type w} (C : I → (V → A) → Prop) (hC : ∀ i, ∃ E : Finset V, DeterminedBy F (C i) E)
    (h : ∀ t : Finset I, ∃ f, IsChoice F f ∧ ∀ i ∈ t, C i f) :
    ∃ f, IsChoice F f ∧ ∀ i, C i f := by
  have (x : V) : Finite (F x) := hfin x
  choose E hE using hC
  -- Step 3
  let M := (satisfiable (E := E) h).some
  have holds (p : V ⊕ I) : M ⊨ sentence F C E p :=
    realize_sentence_of_mem (Set.range (sentence F C E)) ⟨p, rfl⟩
  choose f hf using fun x => (one_iff M x).mp (holds (.inl x))
  have choice : IsChoice F fun x => (f x).1 := fun x => (f x).2
  refine ⟨fun x => (f x).1, choice, fun i => ?_⟩
  obtain ⟨⟨b, g, hg, hb, hCg⟩, hl⟩ := (cond_iff M i).mp (holds (.inr i))
  refine (hE i _ g choice hg fun x hx => ?_).mpr hCg
  rw [hb ⟨x, hx⟩, (hf x (b ⟨x, hx⟩)).mp (hl ⟨x, hx⟩)]

/-- logic.compact.finite-choices, "Why each `F_v` is finite": one place, the values `ℕ`, and the
conditions `f(v) > n`. -/
theorem finite_needed :
    (∀ t : Finset ℕ, ∃ f : Unit → ℕ, ∀ n ∈ t, n < f ()) ∧ ¬ ∃ f : Unit → ℕ, ∀ n, n < f () :=
  ⟨fun t => ⟨fun _ => t.sup id + 1, fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩,
    fun ⟨f, h⟩ => lt_irrefl _ (h (f ()))⟩

end Arche.Lessons.Next.N8Compact.FiniteChoices
