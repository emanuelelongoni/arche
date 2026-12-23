import Mathlib
import Arche.Lessons.Knots.Trefoil

namespace Arche.Lessons.Knots.Unknotting
open Diagram Colouring Module
noncomputable section
variable {A B : Type} (p : ℕ) [Fact p.Prime]

/-- Passage times after choosing a base point. The flag says which
passage currently goes over. -/
structure Passage where
  first : ℕ
  last : ℕ
  order : first < last
  overFirst : Bool

def Descend (c : Passage) : Passage :=
  if c.overFirst then c else {c with overFirst := !c.overFirst}

/-- Index the crossing occurrences separately, even for equal patches.
Different crossings are first encountered at different times. -/
structure Traversal (D : Code A) where
  visit : Fin D.length → Passage
  distinct : Function.Injective (fun i => (visit i).first)

/-- top.knots.unknotting.proof (a), finite traversal only. Switch exactly
the under-first crossings. The last first-pass loop can meet only strands
whose first passage was earlier, and only from underneath. -/
theorem last_loop (D : Code A) (t : Traversal D) :
    (∀ i, (Descend (t.visit i)).overFirst = true) ∧
    (D = [] ∨ ∃ c, ∀ d,
      (t.visit d).first ≤ (t.visit c).first ∧
      ((t.visit c).first < (t.visit d).last → (t.visit d).last < (t.visit c).last →
        (t.visit d).first < (t.visit c).first ∧ (Descend (t.visit d)).overFirst = true)) := by
  have above (c) : (Descend (t.visit c)).overFirst = true := by
    unfold Descend
    split <;> simp_all
  refine ⟨above, ?_⟩
  by_cases h : D = []
  · exact Or.inl h
  have ne : (Finset.univ : Finset (Fin D.length)).Nonempty :=
    ⟨⟨0,List.length_pos_iff.mpr h⟩,Finset.mem_univ _⟩
  obtain ⟨c,_,m⟩ := Finset.exists_max_image _ (fun d => (t.visit d).first) ne
  refine Or.inr ⟨c,fun d => ⟨m d (Finset.mem_univ d),fun _ lt => ⟨?_,above d⟩⟩⟩
  exact lt_of_le_of_ne (m d (Finset.mem_univ d)) (fun e =>
    (ne_of_lt lt) (congrArg (fun i => (t.visit i).last) (t.distinct e)))

def dim (D : Code A) := finrank (ZMod p) (space p D)

theorem power [Finite A] (D : Code A) : count p D = p ^ dim p D := by
  let := Fintype.ofFinite A
  classical
  let := Fintype.ofFinite (space p D)
  change Nat.card (space p D) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  rfl

theorem same_dim [Finite A] [Finite B] {D : Code A} {E : Code B} (h : Chain D E) :
    dim p D = dim p E := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  dsimp only
  rw [← power,← power,invariant p h]

def block (s : Bool) (x b y z : Wire A) (D : Code A) : Code A :=
  .straight b x :: .cross s x y z :: D

theorem common (s : Bool) (x b y z : Wire A) (D : Code A)
    (f : space p (block s x b y z D)) (e : f.val x.label = f.val y.label) :
    f.val ∈ space p (block (!s) y z x b D) := by
  have h : Valid fox (block s x b y z D) f.val := f.property
  change Valid fox _ _
  simp only [block,cons_valid,holds,fox] at *
  obtain ⟨hb,hz,hd⟩ := h
  rw [e,two_mul,add_sub_cancel_right] at hz
  exact ⟨hz.symm, by rw [hb,e,two_mul,add_sub_cancel_right],hd⟩

theorem one_condition [Finite A] (s : Bool) (x b y z : Wire A) (D : Code A) :
    dim p (block s x b y z D) ≤ dim p (block (!s) y z x b D) + 1 := by
  let U := space p (block s x b y z D)
  let V := space p (block (!s) y z x b D)
  let ev (a : A) : (A → ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.proj a
  let L : U →ₗ[ZMod p] ZMod p :=
    ((ev x.label - ev y.label) : (A → ZMod p) →ₗ[ZMod p] ZMod p).comp U.subtype
  let j : LinearMap.ker L →ₗ[ZMod p] V :=
    { toFun := fun f => ⟨f.val.val,common p s x b y z D f.val (sub_eq_zero.mp f.property)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : V => t.val) h))
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have r := (LinearMap.range L).finrank_le
  rw [Module.finrank_self] at r
  change finrank (ZMod p) U ≤ finrank (ZMod p) V + 1
  rw [← L.finrank_range_add_finrank_ker]
  omega

/-- Distinct crossings of a fixed diagram are switched in one batch. -/
inductive Batch : Code A → Code A → ℕ → Prop
  | nil : Batch [] [] 0
  | keep {D E k} (q) : Batch D E k → Batch (q::D) (q::E) k
  | changeAt {D E k} (s x b y z) : Batch D E k →
    Batch (block s x b y z D) (block (!s) y z x b E) (k+1)

theorem rename_batch {D E : Code A} {k} (g : A → B) (h : Batch D E k) :
    Batch (D.map (Patch.rename g)) (E.map (Patch.rename g)) k := by
  induction h with
  | nil => exact .nil
  | keep q _ i => exact .keep (q.rename g) i
  | changeAt s x b y z _ i =>
    exact .changeAt s (x.rename g) (b.rename g) (y.rename g) (z.rename g) i

theorem batch_bound [Finite A] {D E : Code A} {k} (h : Batch D E k) (R : Code A) :
    dim p (D ++ R) ≤ dim p (E ++ R) + k := by
  have cycle (a b : Code A) : dim p (a ++ b) = dim p (b ++ a) :=
    same_dim p (.localMoves (.rel _ _ (.reorder List.perm_append_comm)))
  induction h generalizing R with
  | nil => simp
  | @keep D E k q _ i =>
    have t := i (R ++ [q])
    rw [← List.append_assoc,← List.append_assoc,cycle,cycle (E ++ R)] at t
    simpa using t
  | @changeAt D E k s x b y z _ i =>
    refine (one_condition p s x b y z (D ++ R)).trans ?_
    have t := i (R ++ block (!s) y z x b [])
    rw [← List.append_assoc,← List.append_assoc,cycle,cycle (E ++ R)] at t
    simp only [block,List.cons_append,List.nil_append] at *
    omega

def Possible (D : Code A) (k : ℕ) :=
  ∃ (B : Type) (_ : Finite B) (U V : Code B), Chain D U ∧ Batch U V k ∧ Chain V circle

/-- top.knots.unknotting.proof (b). Every successful batch pays at least the dimension loss. -/
theorem lower [Finite A] {D : Code A} {k} (h : Possible D k) : dim p D - 1 ≤ k := by
  obtain ⟨B,hB,U,V,u,t,v⟩ := h
  have one : dim p circle = 1 := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    dsimp only
    rw [← power,circle_count,pow_one]
  have r := batch_bound p t []
  simp only [List.append_nil,same_dim p v,one] at r
  rw [same_dim p u]
  omega

abbrev Four (A : Type) := Option (Option (Option (Option A)))
def old (x : A) : Four A := some (some (some (some x)))
def w : Four A := some (some (some none))
def y : Four A := some (some none)
def b : Four A := some none
def z : Four A := none

def line (a c : A) : Patch A := .straight (wire a) (wire c)
def tailCode (v : A) (D : Code A) : Code (Four A) :=
  crossing z b y :: crossing y z (old v) :: D.map (Patch.rename old)

def knot (v : A) (D : Code A) :=
  block true (wire w) (wire b) (wire y) (wire z) (tailCode v D)
def switched (v : A) (D : Code A) :=
  block false (wire y) (wire z) (wire w) (wire b) (tailCode v D)

theorem swap (a c : Patch A) (D : Code A) :
    Chain (a :: c :: D) (c :: a :: D) :=
  .localMoves (.rel _ _ (.reorder (.swap _ _ _)))

theorem contract (a : A) (D : Code (Option A)) :
    Chain (line none (some a) :: D) (D.map (Patch.rename (collapse a))) :=
  .split D (wire a)

theorem twice (g : A → B) {C : Type} (h : B → C) (D : Code A) :
    (D.map (Patch.rename g)).map (Patch.rename h) = D.map (Patch.rename (h ∘ g)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  cases p <;> rfl

theorem remove_pair (u a : A) (D : Code A) :
    Chain (.cross false (wire (some a)) (wire (some u)) (wire none) ::
      crossing (some a) none (some a) :: D.map (Patch.rename some))
      (line u a :: D) := by
  let d := Disc.two false (wire a) (wire u) (wire a)
  exact (Chain.expose d D).symm.trans (.localMoves (.rel _ _ (.disc (.two ..) D)))

theorem remove_curl (a c : A) (D : Code A) :
    Chain (crossing a a c :: D) (line a c :: D) :=
  (Chain.curl true (wire a) (wire c) D).trans (.localMoves (.rel _ _ (.disc (.one ..) D)))

theorem untie (x v : A) (D : Code A) :
    Chain (line (old x) w :: switched v D) (line x v :: D) := by
  unfold switched block tailCode
  refine (swap ..).trans ?_
  refine (contract (some none) _).trans ?_
  rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,twice]
  let R : Code (Option (Option A)) :=
    line (some (some x)) (some none) :: crossing none none (some (some v)) ::
      D.map (Patch.rename (some ∘ some))
  have eq : (collapse (some none) ∘ (old (A := A))) = some ∘ (some ∘ some) := rfl
  rw [eq,← twice]
  refine (swap ..).trans ?_
  refine (Chain.localMoves (.rel _ _ (.reorder (List.Perm.cons _ (.swap _ _ _))))).trans ?_
  refine (remove_pair (some none) none R).trans ?_
  unfold R
  refine (Chain.localMoves (.rel _ _ (.reorder (List.Perm.cons _ (.swap _ _ _))))).trans ?_
  refine (swap ..).trans ?_
  refine (remove_curl ..).trans ?_
  refine (contract (some v) _).trans ?_
  rw [List.map_cons,List.map_cons,twice]
  refine (contract v _).trans ?_
  rw [List.map_cons,twice]
  change Chain (line x v :: D.map (Patch.rename id)) _
  have hid : Patch.rename (id : A → A) = id := by funext a; cases a <;> rfl
  rw [hid,List.map_id]
  exact .localMoves (.refl _)

abbrev F := ZMod 3

theorem ends (x v : A) (D : Code A) (f : Four A → F) :
    Valid fox (line (old x) w :: knot v D) f ↔
      Valid fox (line x v :: D) (f ∘ old) ∧ f w = f (old x) ∧
        f b = f (old x) ∧ f z = -(f (old x) + f y) := by
  simp only [knot,block,tailCode,cons_valid,line,crossing,holds,wire,fox,
    rename_valid,Function.comp_apply,Trefoil.triple]
  constructor
  · rintro ⟨i,j,h,_,l,r⟩
    have same : f (old x) = f (old v) := by linear_combination i+h-l
    exact ⟨⟨same,r⟩,i.symm,j.trans i.symm,by linear_combination i+h⟩
  · rintro ⟨⟨i,r⟩,j,h,l⟩
    exact ⟨j.symm,h.trans j.symm,by linear_combination j+l,
      by linear_combination h+l,by linear_combination l-i,r⟩

def fill (x : A) (f : A → F) (t : F) : Four A → F
  | none => -(f x+t)
  | some none => f x
  | some (some none) => t
  | some (some (some none)) => f x
  | some (some (some (some a))) => f a

def free_choice (x v : A) (D : Code A) :
    Colors 3 (line (old x) w :: knot v D) ≃ Colors 3 (line x v :: D) × F where
  toFun f := (⟨f.val ∘ old, ((ends x v D _).mp f.property).1⟩,f.val y)
  invFun g := ⟨fill x g.1.val g.2,(ends ..).mpr ⟨g.1.property,rfl,rfl,rfl⟩⟩
  left_inv f := by
    obtain ⟨_,i,j,l⟩ := (ends x v D _).mp f.property
    apply Subtype.ext
    funext a
    rcases a with _|(_|(_|(_|a)))
    · exact l.symm
    · exact j.symm
    · rfl
    · exact i.symm
    · rfl
  right_inv _ := rfl

theorem dimension_step [Finite A] (x v : A) (D : Code A) :
    dim 3 (line (old x) w :: knot v D) = dim 3 (line x v :: D) + 1 := by
  apply Nat.pow_right_injective (by decide : 1 < 3)
  dsimp only
  rw [pow_succ,← power,← power]
  exact (Nat.card_congr (free_choice x v D)).trans (by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := F), ZMod.card]; rfl)

/-- Keep a marked wire at the cut for the next summand. -/
theorem row (k : ℕ) :
    ∃ (T : Type) (_ : Finite T) (x v : T) (D E : Code T),
      Batch D E k ∧ Chain (line x v :: E) circle ∧ dim 3 (line x v :: D) = k+1 := by
  induction k with
  | zero =>
    have j : Chain [line () ()] circle := .join (wire ()) []
    refine ⟨Unit,inferInstance,(),(),[],[],.nil,j,?_⟩
    rw [same_dim 3 j]
    apply Nat.pow_right_injective (by decide : 1 < 3)
    dsimp only
    rw [← power,circle_count]
  | succ k ih =>
    obtain ⟨T,ht,x,v,D,E,h,r,d⟩ := ih
    refine ⟨Four T,inferInstance,old x,w,knot v D,switched v E,?_,(untie x v E).trans r,?_⟩
    · exact .changeAt true (wire w) (wire b) (wire y) (wire z)
        (.keep _ (.keep _ (rename_batch old h)))
    · rw [dimension_step,d]

/-- top.knots.unknotting.proof (c). A row of k cut trefoils attains the lower bound. -/
theorem sharp (k : ℕ) :
    ∃ (T : Type) (_ : Finite T) (D : Code T),
      dim 3 D = k+1 ∧ IsLeast {m | Possible D m} k := by
  obtain ⟨T,ht,x,v,D,E,h,r,d⟩ := row k
  refine ⟨T,ht,line x v :: D,d,⟨T,ht,_,_,.localMoves (.refl _),.keep _ h,r⟩,?_⟩
  intro m hm
  have t := lower 3 (D := line x v :: D) (k := m) hm
  simpa [d] using t
/-- top.knots.unknotting.proof (b,c). The lower bound for successful batches
and its attainment for each prescribed number of summands. -/
theorem certificate (k : ℕ) :
    (∀ {T : Type} [Finite T] (D : Code T) (m : ℕ), Possible D m → dim p D - 1 ≤ m) ∧
    ∃ (T : Type) (_ : Finite T) (D : Code T),
      dim 3 D = k+1 ∧ IsLeast {m | Possible D m} k :=
  ⟨fun _ _ h => lower p h,sharp k⟩

end
end Arche.Lessons.Knots.Unknotting
