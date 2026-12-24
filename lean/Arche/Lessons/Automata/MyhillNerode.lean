import Mathlib

namespace Arche.Lessons.Automata.MyhillNerode

variable {A Q : Type}

def res (L : Language A) (u : List A) : Language A := {w | u ++ w ∈ L}

abbrev R (L : Language A) := Set.range (res L)

lemma future (D : DFA A Q) (w : List A) :
    res D.accepts w = D.acceptsFrom (D.eval w) := by
  apply Language.ext
  intro v
  change D.evalFrom D.start (w ++ v) ∈ D.accept ↔ _
  rw [DFA.evalFrom_of_append]
  rfl

lemma same (D : DFA A Q) {u v} (h : D.eval u = D.eval v) :
    res D.accepts u = res D.accepts v := by rw [future, future, h]

noncomputable def pick (D : DFA A Q) (r : R D.accepts) := D.eval r.property.choose

lemma recover (D : DFA A Q) (r : R D.accepts) :
    D.acceptsFrom (pick D r) = r.val :=
  (future D _).symm.trans r.property.choose_spec

lemma inj (D : DFA A Q) : Function.Injective (pick D) := by
  intro x y h
  exact Subtype.ext ((recover D x).symm.trans ((congrArg D.acceptsFrom h).trans (recover D y)))

variable (L : Language A)

def state (w : List A) : R L := ⟨_,w,rfl⟩

def canonical : DFA A (R L) where
  start := state L []
  accept := {r | [] ∈ r.val}
  step r a := ⟨res r.val [a], by
    obtain ⟨u,h⟩ := r.property
    refine ⟨u ++ [a], ?_⟩
    rw [← h]
    apply Language.ext
    intro w
    change (u ++ [a]) ++ w ∈ L ↔ u ++ ([a] ++ w) ∈ L
    rw [List.append_assoc]⟩

lemma run (w) : (canonical L).eval w = state L w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    apply Subtype.ext
    apply Language.ext
    intro v
    change w ++ ([a] ++ v) ∈ L ↔ (w ++ [a]) ++ v ∈ L
    rw [List.append_assoc]

lemma correct : (canonical L).accepts = L := by
  apply Language.ext
  intro w
  rw [DFA.mem_accepts, run]
  change w ++ [] ∈ L ↔ _
  rw [List.append_nil]

/-- logic.automata.myhill-nerode.proof (a,b). The canonical machine realizes the bound. -/
theorem existence : (L.IsRegular ↔ Finite (R L)) ∧ (Finite (R L) →
    (canonical L).accepts = L ∧ ∀ (P : Type) [Fintype P] (D : DFA A P),
      D.accepts = L → Nat.card (R L) ≤ Fintype.card P) := by
  refine ⟨⟨?_,fun h => ⟨_,Fintype.ofFinite _,canonical L,correct L⟩⟩,?_⟩
  · rintro ⟨P,i,D,rfl⟩
    exact Finite.of_injective _ (inj D)
  · intro h
    refine ⟨correct L, ?_⟩
    rintro P i D rfl
    simpa using Nat.card_le_card_of_injective _ (inj D)

/-- logic.automata.myhill-nerode.proof (c). Every optimum machine is isomorphic
to the same canonical machine by the map taking a state to its future. -/
theorem unique [Fintype Q] (D : DFA A Q)
    (size : Fintype.card Q = Nat.card (R D.accepts)) :
    Function.Surjective D.eval ∧ ∃ e : Q ≃ R D.accepts,
      e D.start = (canonical D.accepts).start ∧
      (∀ q a, e (D.step q a) = (canonical D.accepts).step (e q) a) ∧
      ∀ q, q ∈ D.accept ↔ e q ∈ (canonical D.accepts).accept := by
  have : Finite (R D.accepts) := Finite.of_injective _ (inj D)
  let := Fintype.ofFinite (R D.accepts)
  have b := (Fintype.bijective_iff_injective_and_card (pick D)).mpr
    ⟨inj D, by simpa using size.symm⟩
  have reach : Function.Surjective D.eval := by
    intro q
    obtain ⟨r,rfl⟩ := b.2 q
    exact ⟨_,rfl⟩
  let e := (Equiv.ofBijective _ b).symm
  have action (w) : e (D.eval w) = (canonical D.accepts).eval w := by
    rw [run]
    apply Subtype.ext
    rw [← recover, show pick D (e (D.eval w)) = D.eval w from e.symm_apply_apply _]
    exact (future D w).symm
  refine ⟨reach,e,action [],?_,?_⟩
  · intro q a
    obtain ⟨w,rfl⟩ := reach q
    rw [← DFA.eval_append_singleton, action, action, DFA.eval_append_singleton]
  · intro q
    obtain ⟨w,rfl⟩ := reach q
    rw [action, ← DFA.mem_accepts, ← DFA.mem_accepts, correct]

def Iso {P : Type} (D : DFA A Q) (E : DFA A P) : Prop :=
  ∃ e : Q ≃ P, e D.start = E.start ∧
    (∀ q a, e (D.step q a) = E.step (e q) a) ∧
    ∀ q, q ∈ D.accept ↔ e q ∈ E.accept

lemma toCanonical [Fintype Q] (D : DFA A Q) (h : D.accepts = L)
    (n : Fintype.card Q = Nat.card (R L)) : Iso D (canonical L) := by
  subst L
  exact (unique D n).2

/-- logic.automata.myhill-nerode.proof. Finite index, attainment of the
minimum, and pairwise uniqueness by composing the canonical bijections. -/
theorem cert : (L.IsRegular ↔ Finite (R L)) ∧ (Finite (R L) →
    (canonical L).accepts = L ∧
    (∀ (P : Type) [Fintype P] (D : DFA A P), D.accepts = L →
      Nat.card (R L) ≤ Fintype.card P) ∧
    ∀ (P T : Type) [Fintype P] [Fintype T] (D : DFA A P) (E : DFA A T),
      D.accepts = L → E.accepts = L → Fintype.card P = Nat.card (R L) →
      Fintype.card T = Nat.card (R L) → Iso D E) := by
  refine ⟨(existence L).1,fun h => ⟨correct L,((existence L).2 h).2,?_⟩⟩
  intro P T i j D E d e n m
  obtain ⟨f,fs,ft,fa⟩ := toCanonical L D d n
  obtain ⟨g,gs,gt,ga⟩ := toCanonical L E e m
  refine ⟨f.trans g.symm,?_,?_,?_⟩
  · apply g.injective
    simp [fs,gs]
  · intro p a
    apply g.injective
    simp [ft,gt]
  · intro p
    rw [fa,ga]
    simp

def equalNumbers : Language Bool :=
  {w | ∃ n, w = List.replicate n true ++ List.replicate n false}

/-- logic.automata.eg-equal-numbers. Test the residuals with blocks of b. -/
theorem exampleCert : ¬ equalNumbers.IsRegular := by
  have test (n m : ℕ) :
      List.replicate m false ∈ res equalNumbers (List.replicate n true) ↔ m = n := by
    constructor
    · rintro ⟨k,h⟩
      have a := congrArg (List.count true) h
      have b := congrArg (List.count false) h
      simp [List.count_replicate] at a b
      exact b.trans a.symm
    · rintro rfl
      exact ⟨_,rfl⟩
  intro reg
  have := (existence equalNumbers).1.mp reg
  have injection : Function.Injective (fun n => state equalNumbers (List.replicate n true)) := by
    intro m n e
    have h : res equalNumbers (List.replicate m true) =
        res equalNumbers (List.replicate n true) := congrArg Subtype.val e
    exact (test n m).mp (h ▸ (test m m).mpr rfl)
  have : Finite ℕ := Finite.of_injective _ injection
  exact not_finite ℕ

end Arche.Lessons.Automata.MyhillNerode
