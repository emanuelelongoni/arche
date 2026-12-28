import Mathlib

namespace Arche.Lessons.Astra.ChemShapes3.Clamps

abbrev V := Fin 6

/-- The two single labels are ordered. For the interchangeable clamps put the
smaller endpoint first, then order the clamps by their smaller endpoints. -/
structure Form where
  a : V
  b : V
  c : V
  d : V
  e : V
  f : V
deriving DecidableEq

abbrev valid (F : Form) : Prop :=
  F.c < F.d ∧ F.c < F.e ∧ F.e < F.f ∧ [F.a,F.b,F.c,F.d,F.e,F.f].Nodup

abbrev pair (c d x y : V) := (c = x ∧ d = y) ∨ (c = y ∧ d = x)

abbrev takes (p : V → V) (F G : Form) :=
  p F.a = G.a ∧ p F.b = G.b ∧
  ((pair (p F.c) (p F.d) G.c G.d ∧ pair (p F.e) (p F.f) G.e G.f) ∨
   (pair (p F.c) (p F.d) G.e G.f ∧ pair (p F.e) (p F.f) G.c G.d))

/-- The octahedral vertices in order are +x,+y,+z,-x,-y,-z. -/
def opp (i : V) : V := ⟨(i.val+3)%6, by omega⟩

abbrev oct (F : Form) := valid F ∧ opp F.c ≠ F.d ∧ opp F.e ≠ F.f

/-- A signed coordinate permutation is determined by the three positive images. -/
abbrev frame (x y z : V) :=
  x.val%3 ≠ y.val%3 ∧ x.val%3 ≠ z.val%3 ∧ y.val%3 ≠ z.val%3

def act (x y z i : V) : V :=
  let t := if i.val%3 = 0 then x else if i.val%3 = 1 then y else z
  if i.val < 3 then t else opp t

/-- Determinant parity: even axis permutation (cyclic order) iff
there are an even number of minus signs. -/
abbrev proper (x y z : V) :=
  ((x.val + 1)%3 = y.val%3 ↔ (x.val/3 + y.val/3 + z.val/3)%2 = 0)

def axial : Form := ⟨2,5,0,1,3,4⟩
def left : Form := ⟨0,1,2,3,4,5⟩
def right : Form := ⟨0,1,2,4,3,5⟩

abbrev turn (F G : Form) :=
  ∃ x y z : V, frame x y z ∧ proper x y z ∧ takes (act x y z) F G

abbrev improper (F G : Form) :=
  ∃ x y z : V, frame x y z ∧ ¬ proper x y z ∧ takes (act x y z) F G

instance (F : Form) : Decidable (oct F) := by unfold oct; infer_instance
instance (p : V → V) (F G : Form) : Decidable (takes p F G) := by unfold takes; infer_instance
instance (F G : Form) : Decidable (turn F G) := by unfold turn; infer_instance
instance (F G : Form) : Decidable (improper F G) := by unfold improper; infer_instance

abbrev classify (F : Form) :=
  (turn F axial ↔ opp F.a = F.b) ∧ (improper F F ↔ opp F.a = F.b) ∧
  (if opp F.a = F.b then ¬ turn F left ∧ ¬ turn F right
   else (turn F left ↔ ¬ turn F right))

instance (F : Form) : Decidable (classify F) := by unfold classify; infer_instance

set_option maxHeartbeats 6000000 in
private theorem exhaustive : ∀ a b c d e f : V,
    oct ⟨a,b,c,d,e,f⟩ → classify ⟨a,b,c,d,e,f⟩ := by
  decide +kernel

theorem octahedron :
    oct axial ∧ oct left ∧ oct right ∧
    turn axial axial ∧ turn left left ∧ turn right right ∧
    improper left right ∧ improper right left ∧
    ∀ F, oct F → classify F := by
  refine ⟨by decide, by decide, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨a,b,c,d,e,f⟩
  exact exhaustive a b c d e f

/-- The reflection through the hexagon plane induces the identity permutation. -/
theorem planar (F : Form) : takes id F F :=
  ⟨rfl,rfl,Or.inl ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩⟩

/-- Use residues modulo six, with 0 standing for place 6. A prism clamp
is legal iff both ends are in one layer or they are vertically aligned. -/
abbrev legal (x y : V) := x.val%2 = y.val%2 ∨ opp x = y

abbrev prism (F : Form) := valid F ∧ legal F.c F.d ∧ legal F.e F.f

def exampleP : Form := ⟨1,2,0,4,3,5⟩

def move (k : V) (back : Bool) (x : V) := if back then k-x else k+x

abbrev prismHanded (F : Form) := ∀ k : V, ∀ b : Bool, takes (move k b) F F →
  (k.val%2 = 0 ↔ b = false)

theorem prism_witness :
    prism exampleP ∧ prismHanded exampleP ∧
    ∀ k : V, ∀ b : Bool, takes (move k b) exampleP exampleP → k = 0 ∧ b = false := by
  decide +kernel

/-- For a hexagon either sign on the perpendicular coordinate is possible.
A turn has equal signs on the plane and on its normal. -/
def hexHanded (F : Form) :=
  ∀ k : V, ∀ back flipNormal : Bool, takes (move k back) F F → back = flipNormal

theorem no_hex (F : Form) : ¬ hexHanded F := by
  intro h
  have hm : move 0 false = id := by funext i; simp [move]
  exact Bool.false_ne_true (h 0 false true (hm.symm ▸ planar F))

inductive Shape | octahedron | hexagon | prism

def possible : Shape → Prop
  | .octahedron => ∃ F, oct F ∧ ¬ improper F F
  | .hexagon => ∃ F, oct F ∧ hexHanded F
  | .prism => ∃ F, prism F ∧ prismHanded F

theorem ruled_out (s : Shape) : ¬ possible s ↔ s = .hexagon := by
  cases s with
  | octahedron =>
    have h : possible .octahedron := ⟨left, by decide, by decide +kernel⟩
    simp [h]
  | hexagon =>
    exact ⟨fun _ => rfl, fun _ ⟨F,_,h⟩ => no_hex F h⟩
  | prism =>
    have h : possible .prism := ⟨exampleP,prism_witness.1,prism_witness.2.1⟩
    simp [h]

/-- The three rotation classes, their mirror behaviour, and the exclusion test. -/
theorem solution :
    (oct axial ∧ oct left ∧ oct right ∧
      turn axial axial ∧ turn left left ∧ turn right right ∧
      improper left right ∧ improper right left ∧
      ∀ F, oct F → classify F) ∧
    (∀ F, ¬ hexHanded F) ∧
    (prism exampleP ∧ prismHanded exampleP ∧
      ∀ k : V, ∀ b : Bool, takes (move k b) exampleP exampleP → k = 0 ∧ b = false) ∧
    (∀ s, ¬ possible s ↔ s = .hexagon) :=
  ⟨octahedron,no_hex,prism_witness,ruled_out⟩

end Arche.Lessons.Astra.ChemShapes3.Clamps
