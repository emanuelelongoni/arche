import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Computability.DFA
import Mathlib.Tactic
import Arche.Lessons.Automata.Monoid
import Arche.Lessons.Automata.MyhillNerode

/-! The smallest monoid of a language. Words are lists; `FreeMonoid A` is the monoid of words. -/

namespace Arche.Lessons.Next.N13Memory.Syntactic

open Arche.Lessons.Automata

variable {A Q : Type}

/-- `u ≡ v`: the two words may be exchanged in every surrounding. -/
def Rel (L : Language A) (u v : List A) : Prop :=
  ∀ x y : List A, x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L

/-! ### Step 1 -/

lemma rel_equivalence (L : Language A) : Equivalence (Rel L) :=
  ⟨fun _ _ _ => Iff.rfl, fun h x y => (h x y).symm, fun h k x y => (h x y).trans (k x y)⟩

lemma rel_mul (L : Language A) {u v u' v' : List A} (h : Rel L u v) (h' : Rel L u' v') :
    Rel L (u ++ u') (v ++ v') := by
  intro x y
  have first : x ++ u ++ (u' ++ y) ∈ L ↔ x ++ v ++ (u' ++ y) ∈ L := h x (u' ++ y)
  have second : (x ++ v) ++ u' ++ y ∈ L ↔ (x ++ v) ++ v' ++ y ∈ L := h' (x ++ v) y
  simp only [List.append_assoc] at first second ⊢
  exact first.trans second

lemma rel_mem (L : Language A) {u v : List A} (h : Rel L u v) : u ∈ L ↔ v ∈ L := by
  simpa using h [] []

/-- The relation as a congruence of the monoid of words. -/
def syn (L : Language A) : Con (FreeMonoid A) where
  r u v := Rel L u.toList v.toList
  iseqv := ⟨fun _ => (rel_equivalence L).refl _, (rel_equivalence L).symm,
    (rel_equivalence L).trans⟩
  mul' h h' := rel_mul L h h'

/-- The monoid `S(L)` of the classes. -/
abbrev S (L : Language A) : Type := (syn L).Quotient

/-- The class of a word. -/
def cls (L : Language A) (u : List A) : S L := ((FreeMonoid.ofList u : FreeMonoid A) : S L)

lemma cls_eq (L : Language A) {u v : List A} : cls L u = cls L v ↔ Rel L u v :=
  (syn L).eq

lemma cls_mul (L : Language A) (u v : List A) : cls L (u ++ v) = cls L u * cls L v := rfl

lemma cls_surj (L : Language A) : Function.Surjective (cls L) := by
  intro s
  induction s using Con.induction_on with
  | H w => exact ⟨w.toList, rfl⟩

lemma recognised (L : Language A) (u : List A) : u ∈ L ↔ cls L u ∈ cls L '' {w | w ∈ L} := by
  constructor
  · exact fun h => ⟨u, h, rfl⟩
  · rintro ⟨v, hv, e⟩
    exact (rel_mem L ((cls_eq L).mp e)).mp hv

/-! ### Step 2 -/

variable {M : Type*} [Monoid M]

lemma finer (L : Language A) (h : FreeMonoid A →* M) (P : Set M)
    (hP : ∀ u : List A, u ∈ L ↔ h (FreeMonoid.ofList u) ∈ P) {u v : List A}
    (e : h (FreeMonoid.ofList u) = h (FreeMonoid.ofList v)) : Rel L u v := by
  intro x y
  have same : h (FreeMonoid.ofList (x ++ u ++ y)) = h (FreeMonoid.ofList (x ++ v ++ y)) := by
    simp only [FreeMonoid.ofList_append, map_mul, e]
  rw [hP, hP, same]

/-- If `h u` and the class of `u` determine each other, a surjective `h` gives an isomorphism. -/
lemma isoOf (L : Language A) (h : FreeMonoid A →* M) (surj : Function.Surjective h)
    (same : ∀ u v : List A, Rel L u v ↔ h (FreeMonoid.ofList u) = h (FreeMonoid.ofList v)) :
    ∃ e : S L ≃* M, ∀ u, e (cls L u) = h (FreeMonoid.ofList u) := by
  let f : S L →* M := (syn L).lift h fun u v r => (same u.toList v.toList).mp r
  have hf (u : List A) : f (cls L u) = h (FreeMonoid.ofList u) := rfl
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro s t e
    obtain ⟨u, rfl⟩ := cls_surj L s
    obtain ⟨v, rfl⟩ := cls_surj L t
    exact (cls_eq L).mpr ((same u v).mpr e)
  · intro m
    obtain ⟨w, rfl⟩ := surj m
    exact ⟨cls L w.toList, rfl⟩

/-! ### Step 3 -/

/-- `D` has the least possible number of states among the finite automata for its language. -/
def Smallest [Fintype Q] (D : DFA A Q) : Prop :=
  ∀ (P : Type) [Fintype P] (E : DFA A P), E.accepts = D.accepts → Fintype.card Q ≤ Fintype.card P

/-- The number of states of a smallest automaton is the number of the languages `x⁻¹L`. -/
lemma smallest_card [Fintype Q] (D : DFA A Q) (hD : Smallest D) :
    Fintype.card Q = Nat.card (MyhillNerode.R D.accepts) := by
  have fin : Finite (MyhillNerode.R D.accepts) :=
    (MyhillNerode.cert D.accepts).1.mp ⟨Q, inferInstance, D, rfl⟩
  obtain ⟨ok, least, _⟩ := (MyhillNerode.cert D.accepts).2 fin
  let _ := Fintype.ofFinite (MyhillNerode.R D.accepts)
  refine le_antisymm ?_ (least Q D rfl)
  rw [Nat.card_eq_fintype_card]
  exact hD _ _ ok

/-- The states of a smallest automaton are reached, and they are the languages `x⁻¹L`. -/
lemma states [Fintype Q] (D : DFA A Q) (hD : Smallest D) :
    Function.Surjective D.eval ∧ ∀ x y : List A,
      D.eval x = D.eval y ↔ MyhillNerode.res D.accepts x = MyhillNerode.res D.accepts y := by
  obtain ⟨reach, e, start, step, _⟩ := MyhillNerode.unique D (smallest_card D hD)
  have names (w : List A) : e (D.eval w) = MyhillNerode.state D.accepts w := by
    rw [← MyhillNerode.run]
    induction w using List.reverseRecOn with
    | nil => exact start
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, step, ih]
  refine ⟨reach, fun x y => ?_⟩
  rw [← e.injective.eq_iff, names, names]
  exact Subtype.ext_iff

lemma step3 [Fintype Q] (D : DFA A Q) (hD : Smallest D) (u v : List A) :
    Rel D.accepts u v ↔ ∀ q, D.evalFrom q u = D.evalFrom q v := by
  obtain ⟨reach, names⟩ := states D hD
  have move (x w : List A) : D.evalFrom (D.eval x) w = D.eval (x ++ w) :=
    (D.evalFrom_of_append _ _ _).symm
  have maps : (∀ q, D.evalFrom q u = D.evalFrom q v) ↔
      ∀ x, MyhillNerode.res D.accepts (x ++ u) = MyhillNerode.res D.accepts (x ++ v) := by
    rw [reach.forall]
    exact forall_congr' fun x => by rw [move, move, names]
  rw [maps]
  constructor
  · exact fun h x => Language.ext fun y => h x y
  · exact fun h x y => Set.ext_iff.mp (h x) y

/-! ### Step 4 -/

/-- The map `q ↦ q · u`. In the opposite monoid a product means first the left map. -/
def act (D : DFA A Q) : FreeMonoid A →* (Function.End Q)ᵐᵒᵖ where
  toFun u := MulOpposite.op fun q => D.evalFrom q u.toList
  map_one' := rfl
  map_mul' _ _ := MulOpposite.unop_injective <| funext fun q => D.evalFrom_of_append q _ _

lemma act_eq (D : DFA A Q) (u v : List A) :
    act D (FreeMonoid.ofList u) = act D (FreeMonoid.ofList v) ↔
      ∀ q, D.evalFrom q u = D.evalFrom q v :=
  MulOpposite.op_injective.eq_iff.trans funext_iff

/-- `S(L)` is the monoid of the maps of the states of a smallest automaton. -/
lemma transition [Fintype Q] (D : DFA A Q) (hD : Smallest D) :
    ∃ e : S D.accepts ≃* MonoidHom.mrange (act D),
      ∀ u q, (e (cls D.accepts u)).val.unop q = D.evalFrom q u := by
  obtain ⟨e, he⟩ := isoOf D.accepts (act D).mrangeRestrict (act D).mrangeRestrict_surjective
    fun _ _ => by
      rw [step3 D hD, ← act_eq]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact ⟨e, fun u q => by rw [he]; rfl⟩

lemma finite_of_regular (L : Language A) (h : L.IsRegular) : Finite (S L) := by
  have fin := (MyhillNerode.cert L).1.mp h
  obtain ⟨ok, least, _⟩ := (MyhillNerode.cert L).2 fin
  let _ := Fintype.ofFinite (MyhillNerode.R L)
  have small : Smallest (MyhillNerode.canonical L) := by
    intro P _ E hE
    rw [← Nat.card_eq_fintype_card]
    exact least P E (hE.trans ok)
  obtain ⟨e, _⟩ := transition _ small
  rw [ok] at e
  have : Finite (Function.End (MyhillNerode.R L))ᵐᵒᵖ :=
    @Finite.of_injective _ (MyhillNerode.R L → MyhillNerode.R L) _
      (fun f => f.unop) MulOpposite.unop_injective
  exact Finite.of_equiv _ e.symm.toEquiv

lemma regular_of_finite (L : Language A) (h : Finite (S L)) : L.IsRegular :=
  (Monoid.cert L).mpr ⟨S L, inferInstance, h, cls L, _, rfl, cls_mul L, recognised L⟩

/-- logic.finite.syntactic.proof. Parts (a), (b), (c) in this order. -/
theorem syntactic (L : Language A) :
    (Equivalence (Rel L) ∧
      (∀ u v u' v', Rel L u v → Rel L u' v' → Rel L (u ++ u') (v ++ v')) ∧
      (∀ u v, cls L u = cls L v ↔ Rel L u v) ∧ Function.Surjective (cls L) ∧
      cls L [] = 1 ∧ (∀ u u', cls L u * cls L u' = cls L (u ++ u')) ∧
      ∃ C : Set (S L), ∀ u, u ∈ L ↔ cls L u ∈ C) ∧
    (∀ (M : Type*) [Monoid M] (h : FreeMonoid A →* M) (P : Set M),
      (∀ u : List A, u ∈ L ↔ h (FreeMonoid.ofList u) ∈ P) →
      (∀ u v : List A, h (FreeMonoid.ofList u) = h (FreeMonoid.ofList v) → Rel L u v) ∧
      ∃ f : MonoidHom.mrange h →* S L, Function.Surjective f ∧
        ∀ u : List A, f ⟨h (FreeMonoid.ofList u), _, rfl⟩ = cls L u) ∧
    (L.IsRegular ↔ Finite (S L)) ∧
    ∀ (Q : Type) [Fintype Q] (D : DFA A Q), D.accepts = L → Smallest D →
      ∃ e : S L ≃* MonoidHom.mrange (act D),
        ∀ u q, (e (cls L u)).val.unop q = D.evalFrom q u := by
  refine ⟨⟨rel_equivalence L, fun _ _ _ _ => rel_mul L, fun _ _ => cls_eq L, cls_surj L, rfl,
    fun _ _ => rfl, _, recognised L⟩, ?_, ⟨finite_of_regular L, regular_of_finite L⟩, ?_⟩
  · intro M _ h P hP
    refine ⟨fun u v => finer L h P hP, ?_⟩
    have rule (m n : MonoidHom.mrange h) (u v : List A)
        (hu : h (FreeMonoid.ofList u) = m) (hv : h (FreeMonoid.ofList v) = n) (e : m = n) :
        cls L u = cls L v :=
      (cls_eq L).mpr (finer L h P hP (by rw [hu, hv, e]))
    choose w hw using fun m : MonoidHom.mrange h => m.property
    have hw' (m) : h (FreeMonoid.ofList (w m).toList) = m := hw m
    have val (u : List A) : cls L (w ⟨h (FreeMonoid.ofList u), _, rfl⟩).toList = cls L u :=
      rule _ _ _ _ (hw' _) rfl rfl
    refine ⟨⟨⟨fun m => cls L (w m).toList, ?_⟩, ?_⟩, ?_, val⟩
    · exact rule 1 1 _ [] (hw' 1) (map_one h) rfl
    · intro m n
      refine rule (m * n) (m * n) _ ((w m).toList ++ (w n).toList) (hw' _) ?_ rfl
      rw [FreeMonoid.ofList_append, map_mul, hw', hw']
      rfl
    · intro s
      obtain ⟨u, rfl⟩ := cls_surj L s
      exact ⟨_, val u⟩
  · rintro Q _ D rfl hD
    exact transition D hD

end Arche.Lessons.Next.N13Memory.Syntactic
