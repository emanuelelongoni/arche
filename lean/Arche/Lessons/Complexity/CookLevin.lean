import Mathlib

namespace Arche.Lessons.Complexity.CookLevin

variable {E : Type} {N : ℕ}
abbrev Cell (N : ℕ) := Fin (2*N+1)
abbrev Time (N : ℕ) := Fin (N+1)
abbrev Row (N : ℕ) (E : Type) := Cell N → E
structure Rules (N : ℕ) (E : Type) where
  blank : E
  step : E → E → E → E
  start : Cell N → E → E → Prop
  accept : E → Prop

def left (j : Cell N) : Option (Cell N) :=
  if j.val = 0 then none else some ⟨j.val-1,by omega⟩
def right (j : Cell N) : Option (Cell N) :=
  if h : j.val+1 < 2*N+1 then some ⟨_,h⟩ else none

variable (R : Rules N E)
def readAt (r : Row N E) : Option (Cell N) → E
  | none => R.blank
  | some j => r j
def nextRow (r : Row N E) (j : Cell N) :=
  R.step (readAt R r (left j)) (r j) (readAt R r (right j))
def run (r : Row N E) : ℕ → Row N E
  | 0 => r
  | t+1 => nextRow R (run r t)
def accepts := ∃ r : Row N E,
  (∀ j, R.start j (r j) (readAt R r (right j))) ∧ ∃ j, R.accept (run R r N j)

abbrev Bits (N : ℕ) (E : Type) := Time N → Cell N → E → Prop
def test (v : Cell N → E → Prop) : Option (Cell N) → E → Prop
  | none => fun a => R.blank = a
  | some j => v j

-- Indexed clause semantics. A finite existential is a disjunction.
-- Implications with a conjunction of bits as antecedent are single clauses.
structure Clauses (v : Bits N E) : Prop where
  someEntry : ∀ i j, ∃ a, v i j a
  exclusive : ∀ i j a b, v i j a → v i j b → a = b
  first : ∀ j a b, v 0 j a → test R (v 0) (right j) b → R.start j a b
  localStep : ∀ (i : Fin N) j a b c,
    test R (v i.castSucc) (left j) a → v i.castSucc j b →
    test R (v i.castSucc) (right j) c → v i.succ j (R.step a b c)
  last : ∃ j a, R.accept a ∧ v (Fin.last N) j a

lemma readTest (r : Row N E) (v : Cell N → E → Prop)
    (h : ∀ j a, v j a ↔ r j = a) (k) (a) :
    test R v k a ↔ readAt R r k = a := by
  cases k <;> simp [test,readAt,h]

/-- logic.complexity.cook-levin.proof. Local tableau equivalence with blank boundaries. -/
theorem tableau : accepts R ↔ ∃ v, Clauses R v := by
  constructor
  · rintro ⟨r,h,j,hj⟩
    let v : Bits N E := fun i k a => run R r i.val k = a
    have read (i : Time N) := readTest R (run R r i.val) (v i) (fun _ _ => Iff.rfl)
    refine ⟨v,fun i k => ⟨_,rfl⟩,fun _ _ _ _ a b => a.symm.trans b,?_,?_,j,_,hj,rfl⟩
    · intro k a b ha hb
      rw [← ha,← (read 0 _ _).mp hb]
      exact h k
    · intro i k a b c ha hb hc
      rw [← (read _ _ _).mp ha,← hb,← (read _ _ _).mp hc]
      change run R r (i.val+1) k = _
      rw [run]
      rfl
  · rintro ⟨v,h⟩
    choose row entry using h.someEntry
    have eq (i j a) : v i j a ↔ row i j = a :=
      ⟨h.exclusive i j _ _ (entry i j),fun e => e ▸ entry i j⟩
    have read (i k) := (readTest R (row i) (v i) (eq i) k _).mpr rfl
    refine ⟨row 0,fun j => h.first j _ _ (entry 0 j) (read 0 _),?_⟩
    have trace (i : Time N) : row i = run R (row 0) i.val := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        funext j
        have step := (eq i.succ j _).mp (h.localStep i j _ _ _
          (read _ _) (entry _ _) (read _ _))
        rw [step,ih]
        change _ = run R (row 0) (i.val+1) j
        rw [run]
        rfl
    obtain ⟨j,a,acc,bit⟩ := h.last
    have e := (eq _ _ _).mp bit
    rw [trace] at e
    exact ⟨j,e.symm ▸ acc⟩

abbrev Place (N : ℕ) := Time N × Cell N
abbrev Index (N : ℕ) (E : Type) :=
  Place N ⊕ (Place N × E × E) ⊕ (Cell N × E × E) ⊕
  (Fin N × Cell N × E × E × E) ⊕ Unit

/-- logic.complexity.cook-levin.proof. Clause slots include tautologies. -/
theorem sizes (N : ℕ) (E : Type) [Fintype E] :
    let e := Fintype.card E
    Fintype.card (Place N × E) = (N+1)*(2*N+1)*e ∧
    Fintype.card (Index N E) ≤ (N+1)*(2*N+1)*(2+2*e^2+e^3) := by
  simp [Place,Time,Cell,Index]
  ring_nf
  omega


-- Certificate slots follow the fixed input and separator. None denotes blank.
def padded : List (Option Bool) → Prop
  | [] => True
  | [_] => True
  | a::b::xs => (a = none → b = none) ∧ padded (b::xs)

lemma blankTail (xs : List (Option Bool)) (h : padded (none::xs)) :
    xs = List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [padded] at h
    obtain ⟨e,h⟩ := h
    specialize e rfl
    subst a
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (none :: ·) (ih h)

lemma dropFirst (a : Option Bool) (xs : List (Option Bool)) (h : padded (a::xs)) :
    padded xs := by
  cases xs with
  | nil => simp [padded]
  | cons => rw [padded] at h; exact h.2

/-- logic.complexity.cook-levin.proof. Adjacent blank constraints encode bounded words. -/
theorem certificate (xs : List (Option Bool)) :
    padded xs ↔ ∃ w : List Bool, w.length ≤ xs.length ∧
      xs = w.map some ++ List.replicate (xs.length-w.length) none := by
  constructor
  · intro h
    induction xs with
    | nil => exact ⟨[],by simp⟩
    | cons a xs ih =>
      cases a with
      | none =>
        refine ⟨[],by simp,?_⟩
        simp only [List.map_nil,List.nil_append,List.length_nil,Nat.sub_zero,
          List.length_cons,List.replicate_succ]
        exact congrArg (none :: ·) (blankTail xs h)
      | some b =>
        obtain ⟨w,le,e⟩ := ih (dropFirst _ _ h)
        exact ⟨b::w,by simpa using le,by simpa using congrArg (some b :: ·) e⟩
  · rintro ⟨w,le,e⟩
    generalize xs.length-w.length = k at e
    rw [e]
    clear e le
    induction w with
    | nil =>
      simp only [List.map_nil,List.nil_append]
      induction k with
      | zero => exact True.intro
      | succ k ih =>
        rw [List.replicate_succ]
        cases k with
        | zero => exact True.intro
        | succ k => rw [List.replicate_succ,padded]; exact ⟨fun _ => rfl,ih⟩
    | cons b w ih =>
      rw [List.map_cons,List.cons_append]
      generalize w.map some ++ List.replicate k none = ys at *
      cases ys with
      | nil => simp [padded]
      | cons => rw [padded]; exact ⟨by simp,ih⟩

end Arche.Lessons.Complexity.CookLevin
