import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsFixedPoints1.Sperner

variable {V : Type*}

abbrev Face (V : Type*) := V × V × V

def sides (t : Face V) : List (Sym2 V) :=
  [s(t.1,t.2.1), s(t.2.1,t.2.2), s(t.2.2,t.1)]

/-- The intermediate vertices in their order from a to b. -/
def path (a b : V) : List V → List (Sym2 V)
  | [] => [s(a,b)]
  | v :: vs => s(a,v) :: path v b vs

/-- Only incidence data are needed. Edges are unoriented. Comparing the
lists up to permutation counts the entire boundary once and the interior
twice. This allows arbitrary subdivisions, without choosing a grid. -/
structure Division (V : Type*) where
  a : V
  b : V
  c : V
  ab : List V
  bc : List V
  ca : List V
  faces : List (Face V)
  interior : List (Sym2 V)
  incidence : (faces.flatMap sides).Perm
    (path a b ab ++ path b c bc ++ path c a ca ++ interior ++ interior)

abbrev Label := Fin 3

def allowed (f : V → Label) (A B : Label) (l : List V) :=
  ∀ v ∈ l, f v = A ∨ f v = B

structure Legal (D : Division V) (f : V → Label) : Prop where
  distinct : f D.a ≠ f D.b ∧ f D.b ≠ f D.c ∧ f D.c ≠ f D.a
  ab : allowed f (f D.a) (f D.b) D.ab
  bc : allowed f (f D.b) (f D.c) D.bc
  ca : allowed f (f D.c) (f D.a) D.ca

def door (f : V → Label) (A B : Label) (e : Sym2 V) : Bool :=
  decide (e.map f = s(A,B))

def full (f : V → Label) (t : Face V) : Bool :=
  decide (f t.1 ≠ f t.2.1 ∧ f t.2.1 ≠ f t.2.2 ∧ f t.2.2 ≠ f t.1)


lemma pass (f : V → Label) (A B : Label) (a b : V) :
    door f A B s(a,b) = true ↔ f a = A ∧ f b = B ∨ f a = B ∧ f b = A := by
  simp [door]

lemma walk (f : V → Label) {A B : Label} (hne : A ≠ B) (a b : V) (l : List V)
    (ha : f a = A ∨ f a = B) (hb : f b = B) (hl : allowed f A B l) :
    (path a b l).countP (door f A B) % 2 = if f a = A then 1 else 0 := by
  induction l generalizing a with
  | nil =>
    simp only [path,List.countP_cons,List.countP_nil,pass]
    grind
  | cons v l ih =>
    have hv := hl v (by simp)
    have h := ih v hv (fun u hu => hl u (by simp [hu]))
    simp only [path,List.countP_cons,pass]
    split_ifs <;> grind

lemma blocked (f : V → Label) {A B C : Label} (h : C = A ∨ C = B)
    (a b : V) (l : List V) (ha : f a ≠ C) (hb : f b ≠ C) (hl : ∀ v ∈ l, f v ≠ C) :
    (path a b l).countP (door f A B) = 0 := by
  induction l generalizing a with
  | nil => simp only [path,List.countP_cons,List.countP_nil,pass]; grind
  | cons v l ih =>
    have hv := hl v (by simp)
    simp only [path,List.countP_cons,pass,ih v hv (fun u hu => hl u (by simp [hu]))]
    grind

def doubled (f : V → Label) (A B : Label) (t : Face V) :=
  decide ((sides t).countP (door f A B) = 2)

/-- Every room contributes one for a tricolour, two for a door on each
of two edges, and zero otherwise. -/
lemma room (f : V → Label) {A B : Label} (hne : A ≠ B) (t : Face V) :
    (sides t).countP (door f A B) =
      (if full f t then 1 else 0) + 2 * (if doubled f A B t then 1 else 0) := by
  simp only [doubled,full,sides,List.countP_cons,List.countP_nil,pass,decide_eq_true_eq]
  generalize f t.1 = x
  generalize f t.2.1 = y
  generalize f t.2.2 = z
  revert hne
  revert A B x y z
  decide +kernel

lemma total (f : V → Label) {A B : Label} (hne : A ≠ B) (l : List (Face V)) :
    (l.flatMap sides).countP (door f A B) =
    l.countP (full f) + 2 * l.countP (doubled f A B) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.flatMap_cons,List.countP_append,room f hne,ih,List.countP_cons,List.countP_cons]
    omega

theorem certificate (D : Division V) (f : V → Label) (h : Legal D f) :
    let d := door f (f D.a) (f D.b)
    Odd ((path D.a D.b D.ab).countP d) ∧
    (path D.b D.c D.bc).countP d = 0 ∧ (path D.c D.a D.ca).countP d = 0 ∧
    Odd (D.faces.countP (full f)) ∧ ∃ t ∈ D.faces, full f t = true := by
  intro d
  obtain ⟨ab,bc,ca⟩ := h.distinct
  have one : (path D.a D.b D.ab).countP d % 2 = 1 := by
    simpa [d] using walk f ab D.a D.b D.ab (.inl rfl) rfl h.ab
  have two : (path D.b D.c D.bc).countP d = 0 :=
    blocked f (.inl rfl) D.b D.c D.bc ab.symm ca fun v hv => by
      have := h.bc v hv
      grind
  have three : (path D.c D.a D.ca).countP d = 0 :=
    blocked f (.inr rfl) D.c D.a D.ca bc.symm ab fun v hv => by
      have := h.ca v hv
      grind
  have count := D.incidence.countP_eq d
  simp only [List.countP_append,two,three,add_zero] at count
  have eq := total f ab D.faces
  change (D.faces.flatMap sides).countP d = _ at eq
  have odd : D.faces.countP (full f) % 2 = 1 := by omega
  exact ⟨Nat.odd_iff.mpr one,two,three,Nat.odd_iff.mpr odd,List.countP_pos_iff.mp (by omega)⟩

end Arche.Lessons.Astra.ClaimsFixedPoints1.Sperner

