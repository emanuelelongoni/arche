import Arche.Lessons.Undecidable.PostMachine

/-! What grp.undecidable.modular-halting.proof quotes, second part: the machine can clean the tape
before it stops. The new machine marks each field that it has visited. So the visited part of the
tape has ends that it can recognise. -/
namespace Arche.Lessons.Undecidable.CleanTape
open Turing Relation

section machines
variable {Γ Q : Type*} [Inhabited Γ]

/-- The instructions `(q, a, a', D, q')` of a Turing machine: at most one for each pair `(q, a)`.
The blank symbol is `default`. -/
abbrev Program (Γ Q : Type*) := Q → Γ → Option (Γ × Dir × Q)

/-- One step: write `a'`, move one field, change the state. -/
def Next (δ : Program Γ Q) (c c' : Q × Tape Γ) : Prop :=
  ∃ a D q, δ c.1 c.2.head = some (a, D, q) ∧ c' = (q, (c.2.write a).move D)

def blankTape : Tape Γ := ⟨default, ListBlank.mk [], ListBlank.mk []⟩
end machines

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {S : Finset Λ}

/-- The states of the new machine: the old states, for each old state a state that goes one field
back, and the states for the cleaning. -/
inductive St (S : Finset Λ)
  | run (q : S)
  | back (q : S)
  | goRight
  | goLeft
  | done

instance : Finite (St S) := by
  refine Finite.of_surjective (α := (S ⊕ S) ⊕ Fin 3) (fun
    | .inl (.inl q) => .run q
    | .inl (.inr q) => .back q
    | .inr 0 => .goRight
    | .inr 1 => .goLeft
    | .inr 2 => .done) ?_
  rintro (q | q | _ | _ | _)
  exacts [⟨.inl (.inl q), rfl⟩, ⟨.inl (.inr q), rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inr 2, rfl⟩]

instance : Finite PartrecToTM2.K' :=
  Finite.of_surjective (α := Fin 4) (fun
    | 0 => .main
    | 1 => .rev
    | 2 => .aux
    | 3 => .stack) (by rintro (_ | _ | _ | _); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])

instance : Finite (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ') :=
  inferInstanceAs (Finite (Bool × (PartrecToTM2.K' → Option PartrecToTM2.Γ')))

/-- The symbol `none` is on the fields that have not been visited. -/
abbrev old (x : Option Γ) : Γ := x.getD default

variable (M : TM0.Machine Γ Λ) (hS : TM0.Supports M ↑S)

/-- The instructions of the new machine. -/
def δ : Program (Option Γ) (St S)
  | .run q, x => match h : M q (old x) with
    | none => some (some (old x), .right, .goRight)
    | some (q', .move d) => some (some (old x), d, .run ⟨q', hS.2 h q.2⟩)
    | some (q', .write b) => some (some b, .right, .back ⟨q', hS.2 h q.2⟩)
  | .back q, x => some (some (old x), .left, .run q)
  | .goRight, some a => some (some a, .right, .goRight)
  | .goRight, none => some (none, .left, .goLeft)
  | .goLeft, some _ => some (none, .left, .goLeft)
  | .goLeft, none => some (none, .right, .done)
  | .done, _ => none

lemma run_none {q : S} {x : Option Γ} (h : M q (old x) = none) :
    δ M hS (.run q) x = some (some (old x), .right, .goRight) := by
  simp only [δ]; split <;> simp_all
lemma run_move {q : S} {x : Option Γ} {q' d} (h : M q (old x) = some (q', .move d)) :
    δ M hS (.run q) x = some (some (old x), d, .run ⟨q', hS.2 h q.2⟩) := by
  simp only [δ]; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl
lemma run_write {q : S} {x : Option Γ} {q' b} (h : M q (old x) = some (q', .write b)) :
    δ M hS (.run q) x = some (some b, .right, .back ⟨q', hS.2 h q.2⟩) := by
  simp only [δ]; split <;> rename_i h' <;> rw [h] at h' <;> cases h'; rfl

/-- A tape of the new machine: the fields next to the head on both sides have been visited. -/
def new (L : List Γ) (x : Option Γ) (R : List Γ) : Tape (Option Γ) :=
  ⟨x, ListBlank.mk (L.map some), ListBlank.mk (R.map some)⟩
/-- The corresponding tape of the old machine. -/
def orig (L : List Γ) (x : Option Γ) (R : List Γ) : Tape Γ :=
  ⟨old x, ListBlank.mk L, ListBlank.mk R⟩

omit [Inhabited Γ] in
lemma head_some (R : List Γ) : (R.map some).headI = R.head? := by cases R <;> rfl
lemma head_old (R : List Γ) : old R.head? = R.headI := by cases R <;> rfl

omit [Inhabited Γ] in
lemma new_right (L : List Γ) (x : Option Γ) (R : List Γ) (b : Γ) :
    ((new L x R).write (some b)).move .right = new (b :: L) R.head? R.tail := by
  simp [new, Tape.write, Tape.move, head_some]
omit [Inhabited Γ] in
lemma new_left (L : List Γ) (x : Option Γ) (R : List Γ) (b : Γ) :
    ((new L x R).write (some b)).move .left = new L.tail L.head? (b :: R) := by
  simp [new, Tape.write, Tape.move, head_some]
lemma orig_right (L : List Γ) (x : Option Γ) (R : List Γ) :
    (orig L x R).move .right = orig (old x :: L) R.head? R.tail := by
  simp [orig, Tape.move, head_old]
lemma orig_left (L : List Γ) (x : Option Γ) (R : List Γ) :
    (orig L x R).move .left = orig L.tail L.head? (old x :: R) := by
  simp [orig, Tape.move, head_old]

/-- The old machine stops if it starts in the configuration `c`. -/
def Stops (c : TM0.Cfg Γ Λ) : Prop := ∃ c', TM0.Reaches M c c' ∧ TM0.step M c' = none

/-- What is true in each configuration that the new machine reaches. -/
def Inv (c₀ : TM0.Cfg Γ Λ) : St S × Tape (Option Γ) → Prop
  | (.run q, T) => ∃ L x R, T = new L x R ∧ TM0.Reaches M c₀ ⟨q, orig L x R⟩
  | (.back q, T) => ∃ b L x R, T = new (b :: L) x R ∧
      TM0.Reaches M c₀ ⟨q, orig L (some b) (old x :: R)⟩
  | (.goRight, T) => Stops M c₀ ∧ ∃ L x R, T = new L x R ∧ (x = none → R = [])
  | (.goLeft, T) => Stops M c₀ ∧ ∃ L x, T = new L x [] ∧ (x = none → L = [])
  | (.done, T) => Stops M c₀ ∧ T = blankTape

variable {M}

omit [Inhabited Γ] in
lemma head_empty {R : List Γ} (h : R.head? = none) : R.tail = [] := by cases R <;> simp_all

omit [Inhabited Γ] in
lemma cons_blank (l : ListBlank (Option Γ)) (h : l = ListBlank.mk []) :
    l.cons none = ListBlank.mk [] := by
  subst h; exact ListBlank.cons_head_tail (ListBlank.mk [])

lemma old_cons (x : Option Γ) (R : List Γ) (L : List Γ) (b : Γ) :
    orig L (some b) (old x :: R) = ((orig (b :: L) x R).move .left) := by
  rw [orig_left]; rfl

/-- The invariant is preserved. -/
lemma inv_next (c₀ : TM0.Cfg Γ Λ) {c c'} (h : Inv M c₀ c) (hn : Next (δ M hS) c c') :
    Inv M c₀ c' := by
  obtain ⟨a, D, q', hδ, rfl⟩ := hn
  obtain ⟨s, T⟩ := c
  cases s with
  | run q =>
    obtain ⟨L, x, R, rfl, hr⟩ := h
    change δ M hS (.run q) x = _ at hδ
    have reach (c') (h : c' ∈ TM0.step M ⟨q, orig L x R⟩) : TM0.Reaches M c₀ c' := hr.tail h
    rcases hM : M q (old x) with _ | ⟨p, d | b⟩
    · rw [run_none M hS hM] at hδ
      simp only [Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      refine ⟨⟨_, hr, ?_⟩, _, _, _, new_right _ _ _ _, head_empty⟩
      simp [TM0.step, orig, hM]
    · rw [run_move M hS hM] at hδ
      simp only [Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      have := reach ⟨p, (orig L x R).move d⟩ (by simp [TM0.step, orig, hM])
      cases d
      · exact ⟨_, _, _, new_left _ _ _ _, by rwa [← orig_left]⟩
      · exact ⟨_, _, _, new_right _ _ _ _, by rwa [← orig_right]⟩
    · rw [run_write M hS hM] at hδ
      simp only [Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      have := reach ⟨p, orig L (some b) R⟩ (by simp [TM0.step, orig, hM, Tape.write])
      refine ⟨_, _, _, _, new_right _ _ _ _, ?_⟩
      have e : orig L (some b) (old R.head? :: R.tail) = orig L (some b) R := by
        have := orig_right L (some b) R
        rw [old_cons]
        change (orig (old (some b) :: L) _ _).move _ = _
        rw [← this, Tape.move_right_left]
      rwa [e]
  | back q =>
    obtain ⟨b, L, x, R, rfl, hr⟩ := h
    simp only [δ, Option.some.injEq, Prod.mk.injEq] at hδ
    obtain ⟨rfl, rfl, rfl⟩ := hδ
    exact ⟨_, _, _, new_left _ _ _ _, hr⟩
  | goRight =>
    obtain ⟨hs, L, x, R, rfl, hx⟩ := h
    cases x with
    | some y =>
      simp only [new, δ, Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      exact ⟨hs, _, _, _, new_right _ _ _ _, head_empty⟩
    | none =>
      simp only [new, δ, Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      obtain rfl := hx rfl
      refine ⟨hs, L.tail, L.head?, ?_, head_empty⟩
      simp only [new, Tape.write, Tape.move, ListBlank.head_mk, ListBlank.tail_mk, head_some,
        List.map_tail, List.map_nil, cons_blank]
  | goLeft =>
    obtain ⟨hs, L, x, rfl, hx⟩ := h
    cases x with
    | some y =>
      simp only [new, δ, Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      refine ⟨hs, L.tail, L.head?, ?_, head_empty⟩
      simp only [new, Tape.write, Tape.move, ListBlank.head_mk, ListBlank.tail_mk, head_some,
        List.map_tail, List.map_nil, cons_blank]
    | none =>
      simp only [new, δ, Option.some.injEq, Prod.mk.injEq] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := hδ
      obtain rfl := hx rfl
      refine ⟨hs, ?_⟩
      simp only [new, Tape.write, Tape.move, ListBlank.head_mk, ListBlank.tail_mk, List.map_nil,
        cons_blank, blankTape]
      rfl
  | done => simp [δ] at hδ

lemma inv_reaches (c₀ : TM0.Cfg Γ Λ) {c c'} (h : Inv M c₀ c)
    (hn : ReflTransGen (Next (δ M hS)) c c') : Inv M c₀ c' := by
  induction hn with
  | refl => exact h
  | tail _ hs ih => exact inv_next hS c₀ ih hs

/-- The cleaning comes to an end. -/
lemma cleanLeft (L : List Γ) : ∀ x : Option Γ, (x = none → L = []) →
    ∃ T, ReflTransGen (Next (δ M hS)) (.goLeft, new L x []) (.done, T) := by
  have next (L : List Γ) (y : Γ) : Next (δ M hS) (.goLeft, new L (some y) [])
      (.goLeft, new L.tail L.head? []) := by
    refine ⟨none, .left, .goLeft, rfl, ?_⟩
    simp only [new, Tape.write, Tape.move, ListBlank.head_mk, ListBlank.tail_mk, head_some,
      List.map_tail, List.map_nil, cons_blank]
  have last (L : List Γ) : ∃ T, ReflTransGen (Next (δ M hS)) (.goLeft, new L none []) (.done, T) :=
    ⟨_, .single ⟨none, .right, .done, rfl, rfl⟩⟩
  induction L with
  | nil =>
    rintro (_ | y) _
    · exact last _
    · obtain ⟨T, hT⟩ := last []
      exact ⟨T, .head (next [] y) hT⟩
  | cons a L ih =>
    rintro (_ | y) h
    · exact absurd (h rfl) (by simp)
    · obtain ⟨T, hT⟩ := ih (some a) (by simp)
      exact ⟨T, .head (next (a :: L) y) hT⟩

lemma cleanRight (R : List Γ) : ∀ L (x : Option Γ), (x = none → R = []) →
    ∃ T, ReflTransGen (Next (δ M hS)) (.goRight, new L x R) (.done, T) := by
  have next (L R : List Γ) (y : Γ) : Next (δ M hS) (.goRight, new L (some y) R)
      (.goRight, new (y :: L) R.head? R.tail) :=
    ⟨some y, .right, .goRight, rfl, by rw [new_right]⟩
  have last (L : List Γ) :
      ∃ T, ReflTransGen (Next (δ M hS)) (.goRight, new L none []) (.done, T) := by
    obtain ⟨T, hT⟩ := cleanLeft hS L.tail L.head? head_empty
    refine ⟨T, .head ⟨none, .left, .goLeft, rfl, ?_⟩ hT⟩
    simp only [new, Tape.write, Tape.move, ListBlank.head_mk, ListBlank.tail_mk, head_some,
      List.map_tail, List.map_nil, cons_blank]
  induction R with
  | nil =>
    rintro L (_ | y) _
    · exact last _
    · obtain ⟨T, hT⟩ := last (y :: L)
      exact ⟨T, .head (next L [] y) hT⟩
  | cons a R ih =>
    rintro L (_ | y) h
    · exact absurd (h rfl) (by simp)
    · obtain ⟨T, hT⟩ := ih (y :: L) (some a) (by simp)
      exact ⟨T, .head (next L (a :: R) y) hT⟩

/-- If the old machine stops, the new one reaches its last state. -/
lemma forward {c₀ c₁ : TM0.Cfg Γ Λ} (h : TM0.Reaches M c₀ c₁) (hs : TM0.step M c₁ = none) :
    ∀ (q : S) L x R, c₀ = ⟨q, orig L x R⟩ →
      ∃ T, ReflTransGen (Next (δ M hS)) (.run q, new L x R) (.done, T) := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rintro q L x R rfl
    have hM : M q (old x) = none := by simpa [TM0.step, orig] using hs
    obtain ⟨T, hT⟩ := cleanRight hS R.tail (old x :: L) R.head? head_empty
    exact ⟨T, .head ⟨_, _, _, run_none M hS hM, congrArg _ (new_right _ _ _ _).symm⟩ hT⟩
  | head h' _ ih =>
    rintro q L x R rfl
    rcases hM : M q (old x) with _ | ⟨p, d | b⟩
    · simp [TM0.step, orig, hM] at h'
    · have e := run_move M hS hM
      cases d
      · obtain ⟨T, hT⟩ := ih ⟨p, hS.2 hM q.2⟩ L.tail L.head? (old x :: R) (by
          rw [← orig_left]; simpa [TM0.step, orig, hM, eq_comm] using h')
        exact ⟨T, .head ⟨_, _, _, e, congrArg _ (new_left _ _ _ _).symm⟩ hT⟩
      · obtain ⟨T, hT⟩ := ih ⟨p, hS.2 hM q.2⟩ (old x :: L) R.head? R.tail (by
          rw [← orig_right]; simpa [TM0.step, orig, hM, eq_comm] using h')
        exact ⟨T, .head ⟨_, _, _, e, congrArg _ (new_right _ _ _ _).symm⟩ hT⟩
    · have e := run_write M hS hM
      have o : orig L (some b) (old R.head? :: R.tail) = orig L (some b) R := by
        have := orig_right L (some b) R
        rw [old_cons]
        change (orig (old (some b) :: L) _ _).move _ = _
        rw [← this, Tape.move_right_left]
      obtain ⟨T, hT⟩ := ih ⟨p, hS.2 hM q.2⟩ L (some b) (old R.head? :: R.tail) (by
        rw [o]; simpa [TM0.step, orig, hM, Tape.write, eq_comm] using h')
      refine ⟨T, .head ⟨_, _, _, e, congrArg _ (new_right _ _ _ _).symm⟩ (.head ⟨_, _, _, rfl, ?_⟩ hT)⟩
      rw [new_left]; rfl

/-- There is a Turing machine with a state `q₀` such that `q₀` has no instructions, `q₀` is reached
only when the tape is blank, and the set of the inputs for which `q₀` is reached is not decidable.
The machine starts in a state `q₁ ≠ q₀`. The inputs are numbers `n`, written on the tape as words
`w n` that a program can compute. -/
theorem exists_machine : ∃ (Γ Q : Type) (_ : Inhabited Γ) (_ : Finite Γ) (_ : Finite Q)
    (δ : Program Γ Q) (q₀ q₁ : Q) (w : ℕ → List Γ), q₁ ≠ q₀ ∧ (∀ a, δ q₀ a = none) ∧
      (∀ n T, ReflTransGen (Next δ) (q₁, Tape.mk₁ (w n)) (q₀, T) → T = blankTape) ∧
      (∀ c : Γ → ℕ, Computable fun n => (w n).map c) ∧
      ¬ ComputablePred fun n => ∃ T, ReflTransGen (Next δ) (q₁, Tape.mk₁ (w n)) (q₀, T) := by
  classical
  obtain ⟨Λ, _, S, M, hS, hM⟩ := PostMachine.exists_machine
  let q₁ : S := ⟨default, hS.1⟩
  let w : ℕ → List (Option _) := fun n => (PostMachine.input n).map some
  have start (n : ℕ) : ∃ L x R, (Tape.mk₁ (w n) = new L x R) ∧
      (TM0.init (PostMachine.input n) : TM0.Cfg _ Λ) = ⟨q₁, orig L x R⟩ := by
    refine ⟨[], (PostMachine.input n).head?, (PostMachine.input n).tail, ?_, ?_⟩
    · simp [w, Tape.mk₁, Tape.mk₂, Tape.mk', new, head_some]
    · simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', orig, head_old, q₁]
  have inv (n : ℕ) {c} (h : ReflTransGen (Next (δ M hS)) (.run q₁, Tape.mk₁ (w n)) c) :
      Inv M (TM0.init (PostMachine.input n)) c := by
    obtain ⟨L, x, R, e, e'⟩ := start n
    have h0 : Inv M (TM0.init (PostMachine.input n)) (.run q₁, Tape.mk₁ (w n)) :=
      ⟨L, x, R, e, by rw [← e']; exact .refl⟩
    exact inv_reaches hS _ h0 h
  refine ⟨Option (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'), St S, inferInstance,
    inferInstance, inferInstance, δ M hS, .done, .run q₁, w, by simp,
    fun _ => rfl, fun n T h => (inv n h).2, fun c => ?_, fun h => hM (h.of_eq fun n => ?_)⟩
  · simpa [w, Function.comp_def] using PostMachine.computable_input fun a => c (some a)
  · constructor
    · rintro ⟨T, hT⟩
      obtain ⟨c', h1, h2⟩ := (inv n hT).1
      exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (StateTransition.mem_eval.mpr ⟨h1, h2⟩)⟩
    · intro h
      obtain ⟨_, h⟩ := Part.dom_iff_mem.mp h
      obtain ⟨c', h, -⟩ := (Part.mem_map_iff _).mp h
      obtain ⟨h1, h2⟩ := StateTransition.mem_eval.mp h
      obtain ⟨L, x, R, e, e'⟩ := start n
      rw [e]
      exact forward hS h1 h2 q₁ L x R e'

end Arche.Lessons.Undecidable.CleanTape
