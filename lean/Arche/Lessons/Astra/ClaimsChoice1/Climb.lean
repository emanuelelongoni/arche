import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Climb

universe u
variable {X : Type u} {f : Set X → X}

/-- A climb. The relation lives on X but has both endpoints in the carrier,
so predecessor sets can be compared without transporting between subtypes. -/
structure Stage (f : Set X → X) where
  S : Set X
  r : X → X → Prop
  ends : ∀ {x y}, r x y → x ∈ S ∧ y ∈ S
  irr : ∀ x, ¬ r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  tri : ∀ {x y}, x ∈ S → y ∈ S → r x y ∨ x = y ∨ r y x
  first : ∀ P : X → Prop, (∃ x ∈ S, P x) → ∃ x ∈ S, P x ∧ ∀ y, r y x → ¬P y
  name : ∀ x ∈ S, f {y | r y x} = x

def agrees (A B : Stage f) (x : X) := x ∈ B.S ∧ ∀ y, A.r y x ↔ B.r y x

def initial (A B : Stage f) := ∀ x ∈ A.S, agrees A B x

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

/-- At the first discrepancy in A the earlier elements form an initial
segment of B. If B had a next element, the rule would give it the same name. -/
lemma compare (A B : Stage f) : initial A B ∨ initial B A := by
  rcases em (∃ x ∈ A.S, ¬agrees A B x) with diff|same
  · obtain ⟨a,ha,na,pre⟩ := A.first _ diff
    have old (x) (hx : A.r x a) : agrees A B x := by
      rcases em (agrees A B x) with h|h
      · exact h
      exact (pre x hx h).elim
    have exhausted (x) (hx : x ∈ B.S) : A.r x a := by
      rcases em (A.r x a) with h|h
      · exact h
      obtain ⟨b,hb,nb,before⟩ := B.first (fun y => ¬A.r y a) ⟨x,hx,h⟩
      have eq (y) : A.r y a ↔ B.r y b := by
        constructor
        · intro hy
          have hy' := old y hy
          rcases B.tri hy'.1 hb with r|e|r
          · exact r
          · exact (nb (e ▸ hy)).elim
          exact (nb (A.trans ((hy'.2 b).mpr r) hy)).elim
        intro hy
        rcases em (A.r y a) with hy'|hy'
        · exact hy'
        exact (before y hy hy').elim
      have ab := (A.name a ha).symm.trans
        ((congrArg f (Set.ext eq)).trans (B.name b hb))
      subst b
      exact (na ⟨hb,eq⟩).elim
    exact Or.inr fun x hx => ⟨(A.ends (exhausted x hx)).1,
      fun y => ((old x (exhausted x hx)).2 y).symm⟩
  · left
    intro x hx
    rcases em (agrees A B x) with h|h
    · exact h
    exact (same ⟨x,hx,h⟩).elim

def all (f : Set X → X) : Set X := {x | ∃ A : Stage f, x ∈ A.S}

def before (f : Set X → X) (x y : X) : Prop := ∃ A : Stage f, A.r x y

lemma inherited (A : Stage f) {x : X} (hx : x ∈ A.S) (y : X) :
    before f y x ↔ A.r y x := by
  refine ⟨?_,fun h => ⟨A,h⟩⟩
  rintro ⟨B,h⟩
  rcases compare em A B with c|c
  · exact ((c x hx).2 y).mpr h
  exact ((c x (B.ends h).2).2 y).mp h

/-- The union inherits the exact predecessor set at every old point. -/
def unionStage (em : ∀ p : Prop, p ∨ ¬p) (f : Set X → X) : Stage f where
  S := all f
  r := before f
  ends := by
    rintro x y ⟨A,h⟩
    exact ⟨⟨A,(A.ends h).1⟩,A,(A.ends h).2⟩
  irr := by
    rintro x ⟨A,h⟩
    exact A.irr x h
  trans := by
    rintro x y z h ⟨A,k⟩
    exact ⟨A,A.trans ((inherited em A (A.ends k).1 x).mp h) k⟩
  tri := by
    rintro x y ⟨A,hx⟩ ⟨B,hy⟩
    have both : ∃ C : Stage f, x ∈ C.S ∧ y ∈ C.S := by
      rcases compare em A B with h|h
      · exact ⟨B,(h _ hx).1,hy⟩
      exact ⟨A,hx,(h _ hy).1⟩
    obtain ⟨C,i,j⟩ := both
    exact (C.tri i j).imp (fun h => ⟨C,h⟩) (Or.imp_right fun h => ⟨C,h⟩)
  first := by
    rintro P ⟨x,⟨A,hx⟩,px⟩
    obtain ⟨z,hz,pz,minimal⟩ := A.first P ⟨x,hx,px⟩
    exact ⟨z,⟨A,hz⟩,pz,fun y hy => minimal y ((inherited em A hz y).mp hy)⟩
  name := by
    rintro x ⟨A,hx⟩
    exact (congrArg f (Set.ext (inherited em A hx))).trans (A.name x hx)

/-- Appending a fresh name would produce another climb. -/
def append (em : ∀ p : Prop, p ∨ ¬p) (A : Stage f) (z : X) (fresh : z ∉ A.S) (eq : f A.S = z) : Stage f where
  S := {x | x ∈ A.S ∨ x = z}
  r := fun x y => A.r x y ∨ (x ∈ A.S ∧ y = z)
  ends := by
    rintro x y (h|⟨h,e⟩)
    · exact ⟨Or.inl (A.ends h).1,Or.inl (A.ends h).2⟩
    exact ⟨Or.inl h,Or.inr e⟩
  irr := by
    rintro x (h|⟨h,rfl⟩)
    · exact A.irr x h
    exact fresh h
  trans := by
    rintro x y u (h|⟨h,rfl⟩) (k|⟨k,e⟩)
    · exact Or.inl (A.trans h k)
    · exact Or.inr ⟨(A.ends h).1,e⟩
    · exact (fresh (A.ends k).1).elim
    exact (fresh k).elim
  tri := by
    rintro x y (hx|rfl) (hy|rfl)
    · exact (A.tri hx hy).imp Or.inl (Or.imp_right Or.inl)
    · exact Or.inl (Or.inr ⟨hx,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hy,rfl⟩))
    exact Or.inr (Or.inl rfl)
  first := by
    rintro P ⟨x,hx,px⟩
    rcases em (∃ y ∈ A.S, P y) with h|h
    · obtain ⟨y,hy,py,minimal⟩ := A.first P h
      refine ⟨y,Or.inl hy,py,?_⟩
      rintro u (r|⟨_,e⟩)
      · exact minimal _ r
      exact (fresh (e ▸ hy)).elim
    refine ⟨x,hx,px,?_⟩
    rintro u (r|⟨hu,_⟩) pu
    · exact h ⟨u,(A.ends r).1,pu⟩
    exact h ⟨u,hu,pu⟩
  name := by
    rintro x (hx|rfl)
    · refine (congrArg f (Set.ext ?_)).trans (A.name x hx)
      intro y
      exact ⟨fun h => h.elim id (fun k => (fresh (k.2 ▸ hx)).elim),Or.inl⟩
    refine (congrArg f (Set.ext ?_)).trans eq
    intro y
    exact ⟨fun h => h.elim (fun r => (A.ends r).1) And.left,fun h => Or.inr ⟨h,rfl⟩⟩

lemma terminal (f : Set X → X) : ∃ A : Stage f, f A.S ∈ A.S := by
  let A := unionStage em f
  refine ⟨A,?_⟩
  rcases em (f A.S ∈ A.S) with h|h
  · exact h
  exact ⟨append em A (f A.S) h rfl, Or.inr rfl⟩

lemma well (A : Stage f) : IsWellOrder A.S (fun x y => A.r x.val y.val) := by
  refine @IsWellOrder.mk _ _ ?_ ?_
  · constructor
    intro x y h k
    rcases A.tri x.property y.property with p|p|p
    · exact (h p).elim
    · exact Subtype.ext p
    exact (k p).elim
  constructor
  let R : A.S → A.S → Prop := fun x y => A.r x.val y.val
  intro x
  rcases em (Acc R x) with acc|bad
  · exact acc
  obtain ⟨y,hy,⟨mem,notacc⟩,minimal⟩ :=
    A.first (fun z => ∃ hz : z ∈ A.S, ¬Acc R ⟨z,hz⟩) ⟨x.val,x.property,x.property,bad⟩
  apply False.elim
  apply notacc
  constructor
  intro z hz
  rcases em (Acc R z) with acc|no
  · exact acc
  exact (minimal z.val hz ⟨z.property,no⟩).elim

theorem climb (f : Set X → X) :
    ∃ (W : Set X) (r : W → W → Prop), IsWellOrder W r ∧
      (∀ x : W, f {y | ∃ hy : y ∈ W, r ⟨y,hy⟩ x} = x.val) ∧ f W ∈ W := by
  obtain ⟨A,stop⟩ := terminal em f
  refine ⟨A.S,fun x y => A.r x.val y.val,well em A,?_,stop⟩
  intro x
  refine (congrArg f (Set.ext ?_)).trans (A.name x.val x.property)
  intro y
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨(A.ends h).1,h⟩⟩

/-- The selector is supplied on nonempty sets only. Its value on the whole
space is the fallback when the current segment has no strict upper bound. -/
theorem always_upwards [PartialOrder X] (ne : Nonempty X)
    (pick : ∀ A : Set X, A.Nonempty → X) (chosen : ∀ A h, pick A h ∈ A)
    (bounded : ∀ A : Set X, IsChain (· ≤ ·) A → ∃ u, ∀ x ∈ A, x ≤ u) :
    ∃ u : X, IsMax u := by
  obtain ⟨w⟩ := ne
  let x₀ := pick Set.univ ⟨w,trivial⟩
  let U (A : Set X) := {z | ∀ x ∈ A, x < z}
  let D (A : Set X) := {z | z ∈ U A ∨ (¬(U A).Nonempty ∧ z = x₀)}
  have nonempty (A : Set X) : (D A).Nonempty := by
    rcases em (U A).Nonempty with ⟨z,hz⟩|h
    · exact ⟨z,Or.inl hz⟩
    exact ⟨x₀,Or.inr ⟨h,rfl⟩⟩
  let g (A : Set X) := pick (D A) (nonempty A)
  have sel (A : Set X) : g A ∈ U A ∨ (¬(U A).Nonempty ∧ g A = x₀) :=
    chosen (D A) (nonempty A)
  have base : g ∅ = x₀ := by
    have eq : D ∅ = Set.univ :=
      Set.ext fun _ => ⟨fun _ => trivial,fun _ => Or.inl (fun _ h => h.elim)⟩
    exact (show ∀ (A : Set X) (h : A.Nonempty), A = Set.univ → pick A h = x₀ by
      rintro _ h rfl
      rfl) _ _ eq
  obtain ⟨A,stop⟩ := terminal em g
  obtain ⟨b,hb,_,first⟩ := A.first (fun _ => True) ⟨_,stop,trivial⟩
  have start : b = x₀ := by
    have eq : {y | A.r y b} = ∅ :=
      Set.ext fun y => ⟨fun h => (first y h trivial).elim,fun h => h.elim⟩
    exact (A.name b hb).symm.trans ((congrArg g eq).trans base)
  have up {x y} (h : A.r x y) : x < y := by
    have eq := A.name y (A.ends h).2
    rcases sel {z | A.r z y} with strict|fallback
    · exact (strict x h).trans_eq eq
    have ey := eq.symm.trans (fallback.2.trans start.symm)
    exact (first x (ey ▸ h) trivial).elim
  have chain : IsChain (· ≤ ·) A.S := by
    intro x hx y hy n
    rcases A.tri hx hy with h|h|h
    · exact Or.inl (up h).le
    · exact (n h).elim
    exact Or.inr (up h).le
  obtain ⟨u,hu⟩ := bounded _ chain
  refine ⟨u,?_⟩
  intro z uz
  rcases em (z ≤ u) with h|h
  · exact h
  have strict : u < z := lt_of_le_of_ne uz (fun e => h (le_of_eq e.symm))
  rcases sel A.S with bigger|none
  · exact (lt_irrefl _ (bigger _ stop)).elim
  exact (none.1 ⟨z,fun y hy => lt_of_le_of_lt (hu y hy) strict⟩).elim

/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Climb.climb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms climb
/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Climb.always_upwards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms always_upwards

end Arche.Lessons.Astra.ClaimsChoice1.Climb
