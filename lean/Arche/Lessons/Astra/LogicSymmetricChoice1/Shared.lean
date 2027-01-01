import Arche.Lessons.ModelsOfSetTheory.CohenOrder
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Support.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Symmetric extensions and the ingredients of finite choice

Ground sets are transitive ZF sets with the membership structure of
TauCeti. The first part applies to a coded group of automorphisms
of an arbitrary forcing order. The definition of hereditary symmetry,
definability of forcing and the resulting ZF model are proved here
before any specialization to Cohen forcing.
-/

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Shared

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}

/-! ## Ground sets, coded actions and finite supports -/

section

/-!
The ground model and the symmetric model will both be transitive
ZF sets. Use the actual first-order language of membership. In particular
a subset of a set in the model need not itself be in the model.
-/

def SmallIn (S : Set M) := ∃ a : M, ∀ x : M, x.1 ∈ a.1 ↔ x ∈ S

def Defined (S : Set M) := Dfb Set.univ fun v : Fin 1 → M => v 0 ∈ S

def setOfM (a : M) : Set M := {x | x.1 ∈ a.1}

variable {S T : Set M}

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma inside (a : M) : SmallIn (setOfM a) := ⟨a,fun _ => Iff.rfl⟩

def obj (h : SmallIn S) : M := h.choose

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma mem_obj {h : SmallIn S} {x : M} : x.1 ∈ (obj h).1 ↔ x ∈ S := h.choose_spec x

lemma val_obj {h : SmallIn S} {x : ZFSet.{u}} :
    x ∈ (obj h).1 ↔ ∃ z ∈ S, z.1 = x := by
  constructor
  · intro p; exact ⟨el p,mem_obj.mp p,rfl⟩
  · rintro ⟨z,m,rfl⟩; exact mem_obj.mpr m

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma SmallIn.definable (s : SmallIn S) : Defined S := by
  obtain ⟨a,w⟩ := s
  exact Dfb.congr (Dfb.mem (DfbF.proj 0) (DfbF.const (Set.mem_univ a))) fun v => (w _).symm

lemma dfb_mem {f : (α → M) → M} (h : SmallIn S) (d : DfbF Set.univ f) :
    Dfb Set.univ fun v => f v ∈ S := Dfb.comp₁ (p := fun x => x ∈ S) h.definable d

lemma cut (s : SmallIn S) (d : Defined T) (a : T ⊆ S) : SmallIn T := by
  obtain ⟨x,v⟩ := separate (p := fun y => y ∈ T) d (obj s)
  exact ⟨x,fun t => (v t).trans ((and_congr mem_obj Iff.rfl).trans (and_iff_right_of_imp (fun h => a h)))⟩

lemma SmallIn.filter (s : SmallIn S) {p : M → Prop}
    (d : Dfb Set.univ fun v : Fin 1 → M => p (v 0)) :
    SmallIn {x ∈ S | p x} := by
  obtain ⟨x,v⟩ := separate (p := p) d (obj s)
  exact ⟨x,fun t => (v t).trans (and_congr mem_obj Iff.rfl)⟩

lemma union (s : SmallIn S) : SmallIn {x : M | ∃ y ∈ S, x.1 ∈ y.1} := by
  refine ⟨⟨⋃₀ (obj s).1,tr.sUnion_mem (obj s).2⟩,fun x => ?_⟩
  change x.1 ∈ ⋃₀ (obj s).1 ↔ ∃ y ∈ S, x.1 ∈ y.1
  simp only [mem_sUnion,val_obj (h := s)]
  constructor
  · rintro ⟨_,⟨y,m,rfl⟩,h⟩; exact ⟨_,m,h⟩
  · rintro ⟨y,m,h⟩; exact ⟨_,⟨y,m,rfl⟩,h⟩

lemma prod (s : SmallIn S) (t : SmallIn T) :
    SmallIn {w : M | ∃ x ∈ S, ∃ y ∈ T, w = pr x y} := by
  refine ⟨⟨_,prod_mem (obj s).2 (obj t)⟩,fun x => ?_⟩
  change x.1 ∈ ZFSet.prod (obj s).1 (obj t).1 ↔ ∃ a ∈ S, ∃ b ∈ T, x = pr a b
  rw [mem_prod]
  constructor
  · rintro ⟨a,m,b,n,e⟩
    exact ⟨el m,mem_obj.mp m,el n,mem_obj.mp n,Subtype.ext e⟩
  · rintro ⟨a,m,b,n,rfl⟩
    exact ⟨a.1,mem_obj.mpr m,b.1,mem_obj.mpr n,rfl⟩

lemma of_finite (h : S.Finite) : SmallIn S := by
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨zero,fun x => by simp [zero_val]⟩
  | @insert a s _ _ p =>
    obtain ⟨y,v⟩ := p
    refine ⟨⟨insert a.1 y.1,tr.insert_mem a.2 y.2⟩,fun x => ?_⟩
    change x.1 ∈ insert a.1 y.1 ↔ x ∈ insert a s
    rw [mem_insert_iff,Set.mem_insert_iff,Subtype.ext_iff,v]

/-- The order, the group of automorphisms in the ground model and
its action on the indices of the balls. All coding fields are about
the ground data. No symmetric names or choice rules are assumed. -/
structure System (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf]
    (J H : Type) [Group H] where
  P : M
  L : M
  ground : Ground P L
  countable : (M : Set ZFSet.{u}).Countable
  wellOrder : M ⊨ wellOrdering
  idx : J → M
  inj : Function.Injective idx
  indices : SmallIn (Set.range idx)
  tag : H → M
  unique : Function.Injective tag
  group : SmallIn (Set.range tag)
  run : H →* Equiv.Perm J
  cp : H → M → M
  cp_one : ∀ p : M, p.1 ∈ P.1 → cp 1 p = p
  cp_mul : ∀ g h : H, ∀ p : M, p.1 ∈ P.1 → cp (g*h) p = cp g (cp h p)
  cp_in : ∀ g : H, ∀ p : M, p.1 ∈ P.1 → (cp g p).1 ∈ P.1
  cp_le : ∀ g : H, ∀ p q : M, Le P L p q → Le P L (cp g p) (cp g q)
  actionD : Dfb Set.univ fun v : Fin 3 → M =>
    ∃ g : H, tag g = v 0 ∧ ∃ i : J, idx i = v 1 ∧ idx (run g i) = v 2
  condD : Dfb Set.univ fun v : Fin 3 → M =>
    ∃ g : H, tag g = v 0 ∧ (v 1).1 ∈ P.1 ∧ cp g (v 1) = v 2

variable {J H : Type} [Group H] (B : System M J H)

abbrev Gen (G : ZFSet.{u}) := Generic B.P B.L G

def Tag (p : M) := p ∈ Set.range B.tag
def Ind (p : M) := p ∈ Set.range B.idx
def Cond (c x y : M) := ∃ g : H, B.tag g = c ∧ x.1 ∈ B.P.1 ∧ B.cp g x = y
def Moved (c x y : M) := ∃ g : H, B.tag g = c ∧ ∃ i, B.idx i = x ∧ B.idx (B.run g i) = y

lemma dfTag {x : (α → M) → M} (h : DfbF Set.univ x) :
    Dfb Set.univ fun v => Tag B (x v) := dfb_mem B.group h
lemma dfInd {x : (α → M) → M} (h : DfbF Set.univ x) :
    Dfb Set.univ fun v => Ind B (x v) := dfb_mem B.indices h
lemma dfCond {f g h : (α → M) → M} (a : DfbF Set.univ f) (b : DfbF Set.univ g)
    (c : DfbF Set.univ h) : Dfb Set.univ fun v => Cond B (f v) (g v) (h v) :=
  Dfb.comp₃ (p := Cond B) B.condD a b c
lemma dfMoved {f g h : (α → M) → M} (a : DfbF Set.univ f) (b : DfbF Set.univ g)
    (c : DfbF Set.univ h) : Dfb Set.univ fun v => Moved B (f v) (g v) (h v) :=
  Dfb.comp₃ (p := Moved B) B.actionD a b c

variable {B} {a b : M} {g : H} {i : J}

lemma cond_iff : Cond B (B.tag g) a b ↔ a.1 ∈ B.P.1 ∧ B.cp g a = b := by
  constructor
  · rintro ⟨k,w,v⟩; rwa [← B.unique w]
  · exact fun h => ⟨_,rfl,h⟩

lemma moved_iff : Moved B (B.tag g) (B.idx i) b ↔ B.idx (B.run g i) = b := by
  constructor
  · rintro ⟨k,w,j,u,v⟩; rwa [← B.unique w,← B.inj u]
  · exact fun h => ⟨_,rfl,_,rfl,h⟩

lemma cp_canc (g : H) (h : a.1 ∈ B.P.1) : B.cp g⁻¹ (B.cp g a) = a := by
  rw [← B.cp_mul _ _ a h,inv_mul_cancel,B.cp_one _ h]

lemma cp_unc (g : H) (h : a.1 ∈ B.P.1) : B.cp g (B.cp g⁻¹ a) = a := by
  rw [← B.cp_mul _ _ a h,mul_inv_cancel,B.cp_one _ h]

abbrev nm (B : System M J H) (a : M) := IsName B.P.1 a.1

lemma dom_info (h : nm B a) (e : Dom a b) :
    nm B b ∧ rank b.1 < rank a.1 := Dom.name (a := ⟨_,h⟩) e

lemma nm_pair {p : M} (h : nm B a) (v : (pr b p).1 ∈ a.1) : nm B b ∧ p.1 ∈ B.P.1 := by
  obtain ⟨_,u,f⟩ := h
  obtain ⟨c,q,m,d⟩ := u _ v
  exact ⟨f _ _ v,(pair_inj.mp d).2.symm ▸ m⟩

end

namespace Collection

variable {S T : Set M} {R : M → M → Prop}

/-- Bound a family of witnesses by taking the least possible rank in
each fibre, before applying replacement in the ground model. -/
lemma bound (s : SmallIn S)
    (d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1)) :
    ∃ B : M, ∀ x ∈ S, (∃ y, R x y) → ∃ y, rank y.1 < rank B.1 ∧ R x y := by
  let L : M → M → Prop := fun x o =>
    (∃ y, R x y ∧ o = rk y ∧ ∀ z, R x z → ¬rank z.1 < rank y.1) ∨
    (¬(∃ y, R x y)) ∧ o = zero
  have dl : Dfb Set.univ fun v : Fin 2 → M => L (v 0) (v 1) := by
    unfold L
    dfb [d.comp₂ ?_ ?_,dfb_rank ?_ ?_,DfbF.rk ?_,DfbF.const (Set.mem_univ zero)]
  have l (x : M) : ∃! o, L x o := by
    by_cases h : ∃ y, R x y
    · let A := {i : Ordinal.{u} | ∃ y, R x y ∧ rank y.1 = i}
      have t : A.Nonempty := by obtain ⟨y,v⟩ := h; exact ⟨_,y,v,rfl⟩
      obtain ⟨y,m,e⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) A t
      have u (z) (w : R x z) : ¬ rank z.1 < rank y.1 := by
        rw [e]; exact WellFounded.not_lt_min wellFounded_lt A ⟨z,w,rfl⟩
      refine ⟨rk y,.inl ⟨y,m,rfl,u⟩,?_⟩
      rintro o (⟨z,v,rfl,d⟩|⟨f,_⟩)
      · exact Subtype.ext (congrArg Ordinal.toZFSet (le_antisymm (not_lt.mp (d y m)) (not_lt.mp (u z v))))
      · exact (f h).elim
    · exact ⟨zero,.inr ⟨h,rfl⟩,fun o w => (w.resolve_left (by rintro ⟨y,m,_⟩; exact h ⟨y,m⟩)).2⟩
  obtain ⟨B,hB⟩ := replace (R := L) dl (obj s) (fun x _ => l x)
  refine ⟨B,fun x m e => ?_⟩
  obtain ⟨o,h,r⟩ := hB x (mem_obj.mpr m)
  obtain ⟨y,v,rfl,_⟩ := r.resolve_right fun w => w.1 e
  exact ⟨y,by simpa [rk] using rank_lt_of_mem h,v⟩

lemma image (s : SmallIn S)
    (d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1))
    (u : ∀ x ∈ S, ∀ y z, R x y → R x z → y = z) :
    SmallIn {y | ∃ x ∈ S, R x y} := by
  obtain ⟨B,hB⟩ := bound (R := R) s d
  apply collect (y := B) (p := fun y => ∃ x ∈ S, R x y)
  · dfb [dfb_mem s ?_,d.comp₂ ?_ ?_]
  · rintro y ⟨x,m,w⟩
    obtain ⟨z,l,v⟩ := hB x m ⟨y,w⟩
    rwa [u x m z y v w] at l

lemma unite (s : SmallIn S) (t : SmallIn T) : SmallIn (S ∪ T) := by
  have d : SmallIn ({obj s,obj t} : Set M) := of_finite (by simp)
  have w := Shared.union d
  refine Eq.mp (congrArg SmallIn ?_) w
  ext x
  simp [mem_obj]

lemma dom (a : M) : SmallIn {b | Dom a b} := by
  refine collect (p := Dom a) (by exact dfb_Dom a (DfbF.proj _)) a ?_
  rintro x ⟨s,w⟩
  exact (mem_of_pr w).1

omit [Fact M.IsTransitive] in
lemma subsets (s : SmallIn S) :
    SmallIn {z : M | ∀ w : M, w.1 ∈ z.1 → w ∈ S} := by
  obtain ⟨x,p⟩ := power (obj s)
  refine ⟨x,fun z => ?_⟩
  simp only [Set.mem_ofPred_eq,p,mem_obj]

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma rel4 {Q : M → M → M → M → Prop}
    (d : Dfb Set.univ fun v : Fin 4 → M => Q (v 0) (v 1) (v 2) (v 3))
    {a b c e : (α → M) → M} (h : DfbF Set.univ a) (j : DfbF Set.univ b)
    (k : DfbF Set.univ c) (l : DfbF Set.univ e) :
    Dfb Set.univ fun v => Q (a v) (b v) (c v) (e v) :=
  d.comp (fun v => ![a v,b v,c v,e v]) fun i => by fin_cases i <;> assumption

end Collection

namespace Graphs
open Collection

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

/-!
Graphs of the recursion πa = {(πb,πp) : (b,p) ∈ a}.
Both clauses are positive in the partial table, so compatible
partial tables can be joined in the ground model.
-/
def Step (B : System M J H) (t F a b : M) : Prop :=
  (∀ w : M, w.1 ∈ b.1 → ∃ x p y q : M, (pr x p).1 ∈ a.1 ∧
    Cond B t p q ∧ (pr x y).1 ∈ F.1 ∧ w = pr y q) ∧
  (∀ x p : M, (pr x p).1 ∈ a.1 → ∃ y q : M,
    Cond B t p q ∧ (pr x y).1 ∈ F.1 ∧ (pr y q).1 ∈ b.1)

def Good (B : System M J H) (t F : M) : Prop :=
  ∀ a b : M, (pr a b).1 ∈ F.1 → nm B a ∧ Step B t F a b

def Rel (B : System M J H) (t a b : M) : Prop :=
  ∃ F : M, Good B t F ∧ (pr a b).1 ∈ F.1

lemma dfGood (B : System M J H) {f y : (α → M) → M} (h : DfbF Set.univ f)
    (k : DfbF Set.univ y) : Dfb Set.univ fun v => Good B (f v) (y v) := by
  refine Dfb.comp₂ (p := Good B) ?_ h k
  unfold Good Step Shared.nm
  dfb [dfCond B ?_ ?_ ?_,dfb_IsName (Set.mem_univ B.P) ?_]

lemma dfRel (B : System M J H) {f x y : (α → M) → M} (h : DfbF Set.univ f)
    (j : DfbF Set.univ x) (k : DfbF Set.univ y) :
    Dfb Set.univ fun v => Rel B (f v) (x v) (y v) := by
  refine Dfb.comp₃ (p := Rel B) ?_ h j k
  unfold Rel
  dfb [dfGood B ?_ ?_]

lemma grow {t F U : M} (h : Step B t F a b) (w : ∀ z : M, z.1 ∈ F.1 → z.1 ∈ U.1) :
    Step B t U a b := by
  constructor
  · intro z m
    obtain ⟨x,p,y,q,u,v,s,d⟩ := h.1 z m
    exact ⟨_,_,_,_,u,v,w _ s,d⟩
  · intro x p m
    obtain ⟨y,q,v,s,d⟩ := h.2 x p m
    exact ⟨_,_,v,w _ s,d⟩

lemma collect_graphs (g : H)
    (ih : ∀ x, Dom a x → ∃ y, Rel B (B.tag g) x y) :
    ∃ F : M, Good B (B.tag g) F ∧ ∀ x, Dom a x → ∃ y : M, (pr x y).1 ∈ F.1 := by
  let R (x D : M) := Good B (B.tag g) D ∧ ∃ y : M, (pr x y).1 ∈ D.1
  obtain ⟨A,u⟩ := bound (R := R) (dom a) (by unfold R; dfb [dfGood B ?_ ?_,DfbF.const (Set.mem_univ _)])
  let D := {w : M | Good B (B.tag g) w ∧ rank w.1 < rank A.1}
  have d : SmallIn D := collect (p := fun w => Good B (B.tag g) w ∧ rank w.1 < rank A.1)
    (by dfb [dfGood B ?_ ?_,dfb_rank ?_ ?_,DfbF.const (Set.mem_univ _)]) A (fun _ m => m.2)
  let f := Shared.union d
  refine ⟨obj f,?_,?_⟩
  · intro x y m
    obtain ⟨w,t,r⟩ := mem_obj.mp m
    obtain ⟨k,s⟩ := t.1 x y r
    exact ⟨k,grow s (fun z hz => mem_obj.mpr ⟨w,t,hz⟩)⟩
  · intro x m
    obtain ⟨y,F,t,r⟩ := ih x m
    obtain ⟨w,v,e,z,l⟩ := u x m ⟨F,t,y,r⟩
    exact ⟨z,mem_obj.mpr ⟨w,⟨e,v⟩,l⟩⟩

lemma next_step {F : M} (h : nm B a)
    (u : ∀ x, Dom a x → ∃ y : M, (pr x y).1 ∈ F.1) (g : H) :
    ∃ b : M, Step B (B.tag g) F a b := by
  let Q (w : M) := ∃ x p y q : M, (pr x p).1 ∈ a.1 ∧ Cond B (B.tag g) p q ∧
    (pr x y).1 ∈ F.1 ∧ w = pr y q
  obtain ⟨b,v⟩ := collect (p := Q)
    (by unfold Q; dfb [dfCond B ?_ ?_ ?_,DfbF.const (Set.mem_univ _)])
    (pr (pr F B.P) F) (by
      rintro w ⟨x,p,y,q,m,e,l,rfl⟩
      obtain ⟨hp,rfl⟩ := cond_iff.mp e
      exact pr_rank (mem_of_pr l).2.le (rank_lt_of_mem (B.cp_in g _ hp)).le)
  refine ⟨b,fun w m => (v w).mp m,fun x p m => ?_⟩
  obtain ⟨y,l⟩ := u x ⟨p,m⟩
  have t : Cond B (B.tag g) p (B.cp g p) := cond_iff.mpr ⟨(nm_pair h m).2,rfl⟩
  exact ⟨_,_,t,l,(v _).mpr ⟨_,_,_,_,m,t,l,rfl⟩⟩

lemma existence (g : H) (h : nm B a) : ∃ b, Rel B (B.tag g) a b := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    obtain ⟨F,u,d⟩ := collect_graphs (B := B) (a := a) g (fun x m =>
      ih x (dom_info h m).2 (dom_info h m).1)
    obtain ⟨b,e⟩ := next_step h d g
    let T : M := ⟨insert (pr a b).1 F.1,tr.insert_mem (pr a b).2 F.2⟩
    have l (z : M) (m : z.1 ∈ F.1) : z.1 ∈ T.1 := mem_insert_of_mem _ m
    refine ⟨b,T,?_,mem_insert _ _⟩
    intro x y m
    rcases mem_insert_iff.mp m with r|r
    · obtain ⟨rfl,rfl⟩ := pr_inj.mp (Subtype.ext r)
      exact ⟨h,grow e l⟩
    · exact ⟨(u _ _ r).1,grow (u _ _ r).2 l⟩

lemma out (e : Rel B (B.tag g) a b) {w : M} (h : w.1 ∈ b.1) :
    ∃ x p y : M, (pr x p).1 ∈ a.1 ∧ Rel B (B.tag g) x y ∧ w = pr y (B.cp g p) := by
  obtain ⟨F,u,v⟩ := e
  obtain ⟨x,p,y,q,m,r,s,t⟩ := (u _ _ v).2.1 w h
  obtain ⟨_,rfl⟩ := cond_iff.mp r
  exact ⟨x,p,y,m,⟨F,u,s⟩,t⟩

lemma into (e : Rel B (B.tag g) a b) {x p : M} (m : (pr x p).1 ∈ a.1) :
    ∃ y : M, Rel B (B.tag g) x y ∧ (pr y (B.cp g p)).1 ∈ b.1 := by
  obtain ⟨F,u,v⟩ := e
  obtain ⟨y,q,r,s,t⟩ := (u _ _ v).2.2 x p m
  obtain ⟨_,rfl⟩ := cond_iff.mp r
  exact ⟨y,⟨F,u,s⟩,t⟩

lemma unique (e : Rel B (B.tag g) a b) (f : Rel B (B.tag g) a c) : b = c := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction generalizing b c with
  | h a ih =>
    have sub {b c} (j : Rel B (B.tag g) a b) (k : Rel B (B.tag g) a c) (z : M)
        (m : z.1 ∈ b.1) : z.1 ∈ c.1 := by
      obtain ⟨x,p,y,l,r,rfl⟩ := out j m
      obtain ⟨w,v,t⟩ := into k l
      rwa [ih x (mem_of_pr l).1 r v]
    exact ext_iff'.mpr fun z => ⟨sub e f z,sub f e z⟩

open Classical in
def ren (B : System M J H) (g : H) (a : M) : M :=
  if h : nm B a then (existence g h).choose else zero

lemma spec (g : H) (h : nm B a) : Rel B (B.tag g) a (ren B g a) := by
  rw [ren,dite_eq_left h]
  exact (existence g h).choose_spec

lemma lookup (h : nm B a) : Rel B (B.tag g) a b ↔ ren B g a = b :=
  ⟨unique (spec _ h),fun e => e ▸ spec _ h⟩

end Graphs

namespace Action
open Graphs

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

lemma ren_mem (h : nm B a) (g : H) (w : M) :
    w.1 ∈ (ren B g a).1 ↔ ∃ x p : M, (pr x p).1 ∈ a.1 ∧ w = pr (ren B g x) (B.cp g p) := by
  constructor
  · intro l
    obtain ⟨x,p,y,m,t,v⟩ := Graphs.out (spec g h) l
    exact ⟨x,p,m,by rw [(lookup (nm_pair h m).1).mp t]; exact v⟩
  · rintro ⟨x,p,m,rfl⟩
    obtain ⟨y,e,t⟩ := into (spec g h) m
    rwa [(lookup (nm_pair h m).1).mp e]

lemma name_of (h : nm B a) {w : M} (e : w.1 ∈ a.1) :
    ∃ x p : M, w = pr x p ∧ (pr x p).1 ∈ a.1 := by
  obtain ⟨_,v,_⟩ := h
  obtain ⟨x,p,m,t⟩ := v w.1 e
  have u := t ▸ e
  obtain ⟨l,r⟩ := comp_mem (show pair x p ∈ a.1 from u)
  exact ⟨⟨x,l⟩,⟨p,r⟩,Subtype.ext t,u⟩

lemma ren_name (h : nm B a) (g : H) : nm B (ren B g a) := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    constructor
    · intro w e
      obtain ⟨x,p,m,t⟩ := (ren_mem h g (el e)).mp e
      exact ⟨_,_,B.cp_in g _ (nm_pair h m).2,congrArg (fun z : M => z.1) t⟩
    · intro b p m
      obtain ⟨u,v⟩ := comp_mem m
      obtain ⟨x,q,t,k⟩ := (ren_mem h g (pr ⟨b,u⟩ ⟨p,v⟩)).mp m
      have l := congrArg (fun z : M => z.1) (pr_inj.mp k).1
      change b = _ at l
      rw [l]
      exact ih x (mem_of_pr t).1 (nm_pair h t).1

lemma ren_one (h : nm B a) : ren B 1 a = a := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ext_iff'.mpr
    intro w
    rw [ren_mem h]
    constructor
    · rintro ⟨x,p,m,rfl⟩
      rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_one _ (nm_pair h m).2]
      exact m
    · intro l
      obtain ⟨x,p,rfl,m⟩ := name_of h l
      exact ⟨x,p,m,by rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_one _ (nm_pair h m).2]⟩

lemma ren_mul (g k : H) (h : nm B a) : ren B (g*k) a = ren B g (ren B k a) := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ext_iff'.mpr
    intro w
    rw [ren_mem h,ren_mem (ren_name h k)]
    constructor
    · rintro ⟨x,p,m,rfl⟩
      refine ⟨_,_,(ren_mem h k _).mpr ⟨x,p,m,rfl⟩,?_⟩
      rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_mul _ _ _ (nm_pair h m).2]
    · rintro ⟨y,q,v,rfl⟩
      obtain ⟨x,p,m,e⟩ := (ren_mem h k _).mp v
      obtain ⟨rfl,rfl⟩ := pr_inj.mp e
      exact ⟨x,p,m,by rw [ih x (mem_of_pr m).1 (nm_pair h m).1,B.cp_mul _ _ _ (nm_pair h m).2]⟩

lemma cancel (g : H) (h : nm B a) : ren B g⁻¹ (ren B g a) = a := by
  rw [← ren_mul _ _ h,inv_mul_cancel,ren_one h]

lemma uncancel (g : H) (h : nm B a) : ren B g (ren B g⁻¹ a) = a := by
  rw [← ren_mul _ _ h,mul_inv_cancel,ren_one h]

lemma ren_pair (ha : nm B a) (g : H) (m : (pr b p).1 ∈ a.1) :
    (pr (ren B g b) (B.cp g p)).1 ∈ (ren B g a).1 :=
  (ren_mem ha g _).mpr ⟨b,p,m,rfl⟩

lemma ren_dom (ha : nm B a) (g : H) (w : Dom a b) : Dom (ren B g a) (ren B g b) :=
  by obtain ⟨p,m⟩ := w; exact ⟨_,ren_pair ha g m⟩

lemma ren_upn (g : H) (ha : nm B a) (hb : nm B b) :
    ren B g (upn B.P a b) = upn B.P (ren B g a) (ren B g b) := by
  apply ext_iff'.mpr
  intro w
  rw [ren_mem (B := B) (isName_upn ha hb),mem_upn]
  constructor
  · rintro ⟨x,p,m,rfl⟩
    obtain ⟨y,q,e,u,k⟩ := mem_upn.mp m
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    exact ⟨_,_,rfl,u.imp (congrArg (ren B g)) (congrArg (ren B g)),B.cp_in g _ k⟩
  · rintro ⟨x,p,rfl,u,k⟩
    rcases u with rfl|rfl
    · exact ⟨a,_,mem_upn.mpr ⟨_,_,rfl,Or.inl rfl,B.cp_in g⁻¹ _ k⟩,by rw [cp_unc _ k]⟩
    · exact ⟨b,_,mem_upn.mpr ⟨_,_,rfl,Or.inr rfl,B.cp_in g⁻¹ _ k⟩,by rw [cp_unc _ k]⟩

lemma ren_opn (g : H) (ha : nm B a) (hb : nm B b) :
    ren B g (opn B.P a b) = opn B.P (ren B g a) (ren B g b) := by
  rw [opn,opn,ren_upn g (B := B) (isName_upn ha ha) (isName_upn ha hb),
    ren_upn g ha ha,ren_upn g ha hb]

lemma check_name (B : System M J H) (a : M) : nm B (chk B.P a) := isName_check _ _

lemma chk_mem (B : System M J H) (a w : M) :
    w.1 ∈ (chk B.P a).1 ↔ ∃ x p : M, x.1 ∈ a.1 ∧ p.1 ∈ B.P.1 ∧ w = pr (chk B.P x) p := by
  change w.1 ∈ check B.P.1 a.1 ↔ _
  rw [mem_check]
  constructor
  · rintro ⟨x,m,p,k,e⟩; exact ⟨el m,el k,m,k,Subtype.ext e⟩
  · rintro ⟨x,p,m,k,rfl⟩
    exact ⟨_,m,_,k,rfl⟩

lemma ren_chk (B : System M J H) (g : H) (a : M) : ren B g (chk B.P a) = chk B.P a := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ext_iff'.mpr
    intro w
    rw [ren_mem (check_name B a),chk_mem]
    constructor
    · rintro ⟨b,p,v,rfl⟩
      obtain ⟨x,q,m,k,e⟩ := (chk_mem B a _).mp v
      obtain ⟨rfl,rfl⟩ := pr_inj.mp e
      exact ⟨x,_,m,B.cp_in g _ k,by rw [ih x (rank_lt_of_mem m)]⟩
    · rintro ⟨x,p,m,k,rfl⟩
      refine ⟨_,_,(chk_mem B a _).mpr ⟨x,_,m,B.cp_in g⁻¹ _ k,rfl⟩,?_⟩
      rw [ih x (rank_lt_of_mem m),cp_unc _ k]

end Action

namespace Support
open Graphs Action Collection

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

variable {E F : Set J}

def Fix (B : System M J H) (g : H) (E : Set J) := ∀ j ∈ E, B.run g j = j
def Supports (B : System M J H) (a : M) (E : Set J) :=
  ∀ g, Fix B g E → ren B g a = a
def Sym (B : System M J H) (a : M) := ∃ E : Set J, E.Finite ∧ Supports B a E

lemma one_fix (B : System M J H) (E : Set J) : Fix B 1 E := by intro j _; simp
lemma Fix.mono (h : Fix B g E) (i : F ⊆ E) : Fix B g F := fun j m => h j (i m)
lemma Fix.mul (p : Fix B g E) (q : Fix B h E) : Fix B (g*h) E := by
  intro j m
  rw [map_mul,Equiv.Perm.mul_apply,q j m,p j m]
lemma Fix.inv (p : Fix B g E) : Fix B g⁻¹ E := by
  intro j m
  rw [map_inv,Equiv.Perm.inv_eq_iff_eq, p j m]

lemma transported (k : nm B a) (s : Supports B a E) (g : H) :
    Supports B (ren B g a) (B.run g '' E) := by
  intro t w
  have v : Fix B (g⁻¹*t*g) E := by
    intro j m
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,w _ ⟨j,m,rfl⟩,
      map_inv,Equiv.Perm.inv_eq_iff_eq]
  rw [← ren_mul _ _ k,show t*g = g*(g⁻¹*t*g) by group,ren_mul _ _ k,s _ v]

lemma sym_ren (k : nm B a) (s : Sym B a) (g : H) : Sym B (ren B g a) := by
  obtain ⟨E,v,e⟩ := s
  exact ⟨_,v.image _,transported k e g⟩

def pts (B : System M J H) (x : M) : Set J := {i | (B.idx i).1 ∈ x.1}

def IndexSet (B : System M J H) (x : M) :=
  FinIn x ∧ ∀ z : M, z.1 ∈ x.1 → Ind B z

lemma dfIndex (B : System M J H) {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => IndexSet B (f v) := by
  refine Dfb.comp₁ (p := IndexSet B) ?_ h
  unfold IndexSet FinIn
  dfb [dfInd B ?_,dfb_SizeIn ?_ ?_,DfbF.const (Set.mem_univ _)]

lemma fin_pts (v : IndexSet B a) : (pts B a).Finite :=
  (finIn_iff.mp v.1).preimage (f := fun i => (B.idx i).1)
    (Subtype.val_injective.comp B.inj).injOn

lemma code (B : System M J H) (p : E.Finite) :
    ∃ x : M, IndexSet B x ∧ pts B x = E := by
  let k := of_finite (p.image B.idx)
  refine ⟨obj k,⟨finIn_iff.mpr ?_,?_⟩,?_⟩
  · apply (p.image (fun i => (B.idx i).1)).subset
    intro y m
    obtain ⟨_,⟨i,u,rfl⟩,rfl⟩ := (val_obj (h := k)).mp m
    exact ⟨_,u,rfl⟩
  · intro z m
    obtain ⟨i,_,rfl⟩ := mem_obj.mp m
    exact ⟨_,rfl⟩
  · ext i; change (B.idx i).1 ∈ (obj k).1 ↔ _
    rw [mem_obj]
    exact ⟨fun ⟨j,m,e⟩ => B.inj e ▸ m, fun h => ⟨_,h,rfl⟩⟩

def FixD (B : System M J H) (t e : M) :=
  ∀ z : M, z.1 ∈ e.1 → Ind B z → Moved B t z z

lemma fixing : FixD B (B.tag g) a ↔ Fix B g (pts B a) := by
  constructor
  · intro h j m; exact B.inj (moved_iff.mp (h _ m ⟨_,rfl⟩))
  · rintro h _ m ⟨j,rfl⟩; exact moved_iff.mpr (congrArg B.idx (h j m))

lemma dfFix (B : System M J H) {f y : (α → M) → M} (h : DfbF Set.univ f)
    (k : DfbF Set.univ y) : Dfb Set.univ fun v => FixD B (f v) (y v) := by
  refine Dfb.comp₂ (p := FixD B) ?_ h k
  unfold FixD
  dfb [dfInd B ?_,dfMoved B ?_ ?_ ?_]

def Supported (B : System M J H) (a : M) :=
  nm B a ∧ ∃ e : M, IndexSet B e ∧
    ∀ t : M, Tag B t → FixD B t e → Rel B t a a

lemma supported : Supported B a ↔ nm B a ∧ Sym B a := by
  constructor
  · rintro ⟨k,e,p,v⟩
    exact ⟨k,pts B e,fin_pts p,fun g m => (lookup k).mp (v _ ⟨g,rfl⟩ (fixing.mpr m))⟩
  · rintro ⟨k,E,m,v⟩
    obtain ⟨e,p,rfl⟩ := code B m
    refine ⟨k,e,p,?_⟩
    rintro _ ⟨g,rfl⟩ t
    exact (lookup k).mpr (v g (fixing.mp t))

lemma dfSup (B : System M J H) {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => Supported B (f v) := by
  refine Dfb.comp₁ (p := Supported B) ?_ h
  unfold Supported nm
  dfb [dfb_IsName (Set.mem_univ B.P) ?_,dfIndex B ?_,dfTag B ?_,dfFix B ?_ ?_,dfRel B ?_ ?_ ?_]

end Support

namespace Hereditary
open Graphs Action Support Collection

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

/-- A set of symmetric names, closed downwards under occurrences. -/
def Closed (B : System M J H) (A : M) := ∀ x : M, x.1 ∈ A.1 →
  Supported B x ∧ ∀ y : M, Dom x y → y.1 ∈ A.1

def HS (B : System M J H) (a : M) := ∃ A : M, Closed B A ∧ a.1 ∈ A.1

lemma dfHS (B : System M J H) {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => HS B (f v) := by
  refine Dfb.comp₁ (p := HS B) ?_ h
  unfold HS Closed Dom
  dfb [dfSup B ?_]

lemma HS.ok (h : HS B a) : nm B a ∧ Sym B a := by
  obtain ⟨_,u,v⟩ := h; exact supported.mp (u _ v).1
lemma HS.name (h : HS B a) : nm B a := h.ok.1
lemma HS.sym (h : HS B a) : Sym B a := h.ok.2

lemma HS.down (h : HS B a) (m : Dom a b) : HS B b := by
  obtain ⟨A,u,v⟩ := h; exact ⟨A,u,(u _ v).2 b m⟩

lemma introHS (k : nm B a) (s : Sym B a) (u : ∀ b, Dom a b → HS B b) : HS B a := by
  let R (x : M) := x = a ∨ HS B x ∧ rank x.1 < rank a.1
  obtain ⟨A,v⟩ := collect (p := R) (by unfold R; dfb [dfHS B ?_,dfb_rank ?_ ?_,DfbF.const (Set.mem_univ _)]) (pr a a) (by
      intro x m
      have l : rank x.1 ≤ rank a.1 := by rcases m with rfl|t; exact le_rfl; exact t.2.le
      rw [rank_pr]
      exact l.trans_lt ((le_max_left _ _).trans_lt ((Order.lt_succ _).trans (Order.lt_succ _))))
  refine ⟨A,?_,(v _).mpr (.inl rfl)⟩
  intro x m
  rcases (v x).mp m with rfl|⟨w,t⟩
  · exact ⟨supported.mpr ⟨k,s⟩,fun y d => (v _).mpr (.inr ⟨u y d,(dom_info k d).2⟩)⟩
  · exact ⟨supported.mpr w.ok,fun y d => (v _).mpr (.inr
      ⟨w.down d,((dom_info w.name d).2).trans t⟩)⟩

lemma HS.rename (h : HS B a) (g : H) : HS B (ren B g a) := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    refine introHS (ren_name h.name g) (sym_ren h.name h.sym g) ?_
    rintro b ⟨p,m⟩
    obtain ⟨x,q,t,e⟩ := (ren_mem h.name g _).mp m
    rw [(pr_inj.mp e).1]
    exact ih x (mem_of_pr t).1 (h.down ⟨q,t⟩)

lemma HS.up (ha : HS B a) (hb : HS B b) : HS B (upn B.P a b) := by
  obtain ⟨E,v,e⟩ := ha.sym
  obtain ⟨F,u,f⟩ := hb.sym
  refine introHS (isName_upn ha.name hb.name) ⟨E ∪ F,v.union u,fun g t => ?_⟩ ?_
  · rw [ren_upn _ ha.name hb.name,e g (t.mono Set.subset_union_left),
      f g (t.mono Set.subset_union_right)]
  · rintro x ⟨p,h⟩
    obtain ⟨y,q,w,d,_⟩ := mem_upn.mp h
    rw [(pr_inj.mp w).1]
    rcases d with rfl|rfl <;> assumption

lemma HS.ordered (ha : HS B a) (hb : HS B b) : HS B (opn B.P a b) :=
  (ha.up ha).up (ha.up hb)

lemma checked (B : System M J H) (a : M) : HS B (chk B.P a) := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    refine introHS (check_name B a) ⟨∅,Set.finite_empty,fun g _ => ren_chk _ _ _⟩ ?_
    rintro b ⟨p,m⟩
    obtain ⟨x,q,t,_,e⟩ := (chk_mem B a _).mp m
    rw [(pr_inj.mp e).1]; exact ih x (rank_lt_of_mem t)

/-- The symmetric model of actual sets, inside the ordinary extension. -/
def N (B : System M J H) (G : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : {x : M // HS B x} => val G a.1.1

lemma inN {x : ZFSet.{u}} : x ∈ N B G ↔ ∃ a : M, HS B a ∧ val G a.1 = x := by
  rw [N,mem_range]
  exact ⟨fun ⟨a,e⟩ => ⟨a.1,a.2,e⟩,fun ⟨a,h,e⟩ => ⟨⟨a,h⟩,e⟩⟩

lemma HS.atG (h : HS B a) (G : ZFSet.{u}) : val G a.1 ∈ N B G :=
  inN.mpr ⟨a,h,rfl⟩

lemma base_sub (h : Gen B G) : M ⊆ N B G :=
  fun x m => inN.mpr ⟨_,checked B ⟨x,m⟩,val_check (generic_meet h) x⟩

lemma occurs (h : HS B a) {x : ZFSet.{u}} (p : x ∈ val G a.1) :
    ∃ b : M, Dom a b ∧ HS B b ∧ val G b.1 = x := by
  obtain ⟨v,u,d⟩ := exists_dom (a := ⟨a,h.name⟩) p
  exact ⟨v.1,u,h.down u,d⟩

lemma transitive (B : System M J H) (G : ZFSet.{u}) : (N B G).IsTransitive := by
  intro x m y n
  obtain ⟨a,h,rfl⟩ := inN.mp m
  obtain ⟨b,_,t,e⟩ := occurs h n
  exact inN.mpr ⟨_,t,e⟩

end Hereditary

namespace Filters
open Graphs Action Support Hereditary Collection

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

def pull (B : System M J H) (g : H) (G : ZFSet.{u}) : ZFSet.{u} :=
  B.P.1.sep fun z => ∃ x : M, x.1 = z ∧ (B.cp g x).1 ∈ G

lemma mem_pull : p.1 ∈ pull B g G ↔ p.1 ∈ B.P.1 ∧ (B.cp g p).1 ∈ G := by
  rw [pull,mem_sep]
  exact and_congr_right fun _ => ⟨by rintro ⟨x,e,t⟩; rwa [← (Subtype.ext e : x = p)],
    fun m => ⟨_,rfl,m⟩⟩

lemma pulled (hg : Gen B G) (g : H) : Gen B (pull B g G) := by
  have back (x : M) (m : x.1 ∈ G) : (B.cp g⁻¹ x).1 ∈ pull B g G := by
    have v := hg.subset m
    exact mem_pull.mpr ⟨B.cp_in _ _ v,by rw [cp_unc _ v]; exact m⟩
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_,?_,?_⟩
  · obtain ⟨x,m⟩ := hg.nonempty
    exact ⟨_,back _ m⟩
  · intro p q m l
    exact mem_pull.mpr ⟨l.2.1,hg.up _ _ (mem_pull.mp m).2 (B.cp_le _ _ _ l)⟩
  · intro p q m n
    obtain ⟨a,u⟩ := mem_pull.mp m
    obtain ⟨b,v⟩ := mem_pull.mp n
    obtain ⟨r,t,l,d⟩ := hg.directed _ _ u v
    exact ⟨_,back _ t,by simpa only [cp_canc g a] using B.cp_le g⁻¹ _ _ l,
      by simpa only [cp_canc g b] using B.cp_le g⁻¹ _ _ d⟩
  · intro D m den
    let R (y : M) := ∃ x : M, x.1 ∈ D.1 ∧ Cond B (B.tag g) x y
    obtain ⟨A,u⟩ := separate (p := R) (by unfold R; dfb [dfCond B ?_ ?_ ?_,DfbF.const (Set.mem_univ _)]) B.P
    have s : A.1 ⊆ B.P.1 := fun _ h => ((u (el h)).mp h).1
    have d (p : M) (v : p.1 ∈ B.P.1) : ∃ q : M, q.1 ∈ A.1 ∧ Le B.P B.L q p := by
      obtain ⟨q,k,t⟩ := den _ (B.cp_in g⁻¹ p v)
      refine ⟨B.cp g q,(u _).mpr ⟨B.cp_in _ _ t.1,q,k,cond_iff.mpr ⟨t.1,rfl⟩⟩,?_⟩
      simpa only [cp_unc g v] using B.cp_le g _ _ t
    obtain ⟨p,v,z⟩ := hg.meets A s d
    obtain ⟨_,q,o,r⟩ := (u _).mp z
    obtain ⟨k,rfl⟩ := cond_iff.mp r
    exact ⟨_,mem_pull.mpr ⟨k,v⟩,o⟩

lemma mem_value {x : ZFSet.{u}} : x ∈ val G a.1 ↔
    ∃ b p : M, p.1 ∈ G ∧ (pr b p).1 ∈ a.1 ∧ val G b.1 = x := by
  rw [mem_val]
  constructor
  · rintro ⟨b,p,v,t,rfl⟩
    exact ⟨⟨b,(comp_mem t).1⟩,⟨p,(comp_mem t).2⟩,v,t,rfl⟩
  · rintro ⟨b,p,v,t,rfl⟩; exact ⟨_,_,v,t,rfl⟩

lemma val_pull (g : H) (h : nm B a) :
    val (pull B g G) a.1 = val G (ren B g a).1 := by
  induction a using (InvImage.wf (fun x : M => rank x.1) wellFounded_lt).induction with
  | h a ih =>
    apply ZFSet.ext
    intro x
    rw [mem_value,mem_value]
    constructor
    · rintro ⟨b,p,v,t,rfl⟩
      exact ⟨_,_,(mem_pull.mp v).2,ren_pair h g t,
        (ih b (rank_fst_lt t) (nm_pair h t).1).symm⟩
    · rintro ⟨b,p,v,t,rfl⟩
      obtain ⟨c,q,u,e⟩ := (ren_mem h g _).mp t
      obtain ⟨rfl,rfl⟩ := pr_inj.mp e
      exact ⟨c,q,mem_pull.mpr ⟨(nm_pair h u).2,v⟩,u,
        ih c (rank_fst_lt u) (nm_pair h u).1⟩

lemma sameN (B : System M J H) (g : H) (G : ZFSet.{u}) : N B (pull B g G) = N B G := by
  apply ZFSet.ext; intro x
  rw [inN,inN]
  constructor
  · rintro ⟨a,u,rfl⟩; exact ⟨_,u.rename g,(val_pull g u.name).symm⟩
  · rintro ⟨a,u,rfl⟩
    exact ⟨_,u.rename g⁻¹,by rw [val_pull g (u.rename g⁻¹).name,uncancel g u.name]⟩

lemma unpull (hg : Gen B G) (g : H) : pull B g⁻¹ (pull B g G) = G := by
  apply ZFSet.ext; intro x
  constructor
  · intro h
    let p : M := el (show x ∈ B.P.1 from (mem_sep.mp h).1)
    obtain ⟨m,v⟩ := mem_pull.mp (show p.1 ∈ pull B g⁻¹ (pull B g G) from h)
    change p.1 ∈ G
    simpa only [cp_unc g m] using (mem_pull.mp v).2
  · intro h
    let p : M := el (hg.subset h)
    have m : p.1 ∈ B.P.1 := hg.subset h
    exact (mem_pull (p := p)).mpr ⟨m,mem_pull.mpr ⟨B.cp_in _ _ m,by rw [cp_unc g m]; exact h⟩⟩

end Filters

/-! ## Forcing over the symmetric model -/

namespace Semantic
open Graphs Action Support Hereditary Collection Filters

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

/-! Forcing over the symmetric model. For countable M there is a generic
through each condition, so semantic forcing can be used. The definability
and truth arguments below are simultaneous for the logical operations. -/

def Sat (B : System M J H) (p : M) (A : ZFSet.{u} → Prop) :=
  ∀ G, Gen B G → p.1 ∈ G → A G

def Local (B : System M J H) (A : ZFSet.{u} → Prop) :=
  ∀ G, Gen B G → A G → ∃ p : M, p.1 ∈ G ∧ Sat B p A

variable {A C : ZFSet.{u} → Prop}

lemma Sat.mono (h : Sat B p A) (l : Le B.P B.L q p) : Sat B q A :=
  fun G hG m => h G hG (hG.up q p m l)

lemma Sat.move (h : Sat B p A) (g : H) (m : p.1 ∈ B.P.1) :
    Sat B (B.cp g p) fun G => A (pull B g G) :=
  fun _ hG v => h _ (pulled hG g) (mem_pull.mpr ⟨m,v⟩)

lemma sat_eq (ha : nm B a) (hb : nm B b) :
    Sat B p (fun G => val G a.1 = val G b.1) ↔ EqF B.P B.L a b p := by
  constructor
  · intro h
    apply eq_dense B.ground
    intro q l
    obtain ⟨G,u,v⟩ := exists_generic B.ground B.countable l.1
    obtain ⟨t,m,f⟩ := (truth_eq B.ground u _ a b rfl ha hb).mpr (h.mono l G u v)
    obtain ⟨r,_,k,w⟩ := u.directed _ _ v m
    exact ⟨r,k,eq_mono B.ground f w⟩
  · exact fun h G v m => (truth_eq B.ground v _ a b rfl ha hb).mp ⟨p,m,h⟩

lemma sat_mem (ha : nm B a) (hb : nm B b) :
    Sat B p (fun G => val G a.1 ∈ val G b.1) ↔ MemF B.P B.L a b p := by
  constructor
  · intro h
    apply mem_dense B.ground
    intro q l
    obtain ⟨G,u,v⟩ := exists_generic B.ground B.countable l.1
    obtain ⟨t,m,f⟩ := (truth_in B.ground u ⟨a,ha⟩ ⟨b,hb⟩).mpr (h.mono l G u v)
    obtain ⟨r,_,k,w⟩ := u.directed _ _ v m
    exact ⟨r,k,mem_mono B.ground f w⟩
  · exact fun h G v m => (truth_in B.ground v ⟨a,ha⟩ ⟨b,hb⟩).mp ⟨p,m,h⟩

lemma local_eq (ha : nm B a) (hb : nm B b) : Local B fun G => val G a.1 = val G b.1 := by
  intro G hG h
  obtain ⟨p,m,s⟩ := (truth_eq B.ground hG _ a b rfl ha hb).mpr h
  exact ⟨p,m,(sat_eq ha hb).mpr s⟩

lemma local_mem (ha : nm B a) (hb : nm B b) : Local B fun G => val G a.1 ∈ val G b.1 := by
  intro G hG h
  obtain ⟨p,m,s⟩ := (truth_in B.ground hG ⟨a,ha⟩ ⟨b,hb⟩).mpr h
  exact ⟨p,m,(sat_mem ha hb).mpr s⟩

lemma sat_imp (h : Local B A) :
    Sat B p (fun G => A G → C G) ↔ ∀ q, Le B.P B.L q p → Sat B q A → Sat B q C := by
  constructor
  · exact fun t q l u G hG v => t.mono l G hG v (u G hG v)
  · intro t G hG v y
    obtain ⟨q,m,u⟩ := h G hG y
    obtain ⟨r,k,l,w⟩ := hG.directed _ _ v m
    exact t r l (u.mono w) _ hG k

lemma sat_false : Sat B p (fun _ => False) ↔ p.1 ∉ B.P.1 := by
  constructor
  · intro h m
    obtain ⟨G,u,v⟩ := exists_generic B.ground B.countable m
    exact h G u v
  · exact fun h _ v m => h (v.subset m)

lemma sat_not (h : Local B A) :
    Sat B p (fun G => ¬ A G) ↔ ¬ ∃ q, Le B.P B.L q p ∧ Sat B q A := by
  rw [show (fun G => ¬ A G) = (fun G => A G → False) from rfl, sat_imp h]
  exact ⟨by rintro t ⟨q,l,x⟩; exact sat_false.mp (t q l x) l.1,
    fun t q l x => (t ⟨q,l,x⟩).elim⟩

lemma local_not (h : Local B A) (d : Dfb Set.univ fun v : Fin 1 → M => Sat B (v 0) A) :
    Local B fun G => ¬ A G := by
  intro G hG a
  obtain ⟨p,m,t|t⟩ := hG.decide B.ground (F := fun p => Sat B p A) d
  · exact (a (t G hG m)).elim
  · exact ⟨p,m,(sat_not h).mpr t⟩

lemma local_imp (h : Local B A) (k : Local B C)
    (d : Dfb Set.univ fun v : Fin 1 → M => Sat B (v 0) A) :
    Local B fun G => A G → C G := by
  intro G hG t
  by_cases u : A G
  · obtain ⟨p,m,l⟩ := k G hG (t u)
    exact ⟨p,m,fun K e i _ => l K e i⟩
  · obtain ⟨p,m,l⟩ := local_not h d G hG u
    exact ⟨p,m,fun K e i b => (l K e i b).elim⟩

lemma sat_all {F : M → ZFSet.{u} → Prop} :
    Sat B p (fun G => ∀ x : M, F x G) ↔ ∀ x, Sat B p (F x) :=
  ⟨fun h x G u v => h G u v x,fun h G u v x => h x G u v⟩

lemma local_all {F : M → ZFSet.{u} → Prop} (k : ∀ x, Local B (F x))
    (d : Dfb Set.univ fun v : Fin 2 → M => Sat B (v 0) (F (v 1))) :
    Local B fun G => ∀ x : M, F x G := by
  intro G hG t
  have df {α : Type} {f g : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g) :
      Dfb Set.univ fun w => Sat B (f w) (F (g w)) :=
    Dfb.comp₂ (p := fun p x => Sat B p (F x)) d hf hg
  have dn (x : M) : Local B (fun G => ¬ F x G) :=
    local_not (k x) (df (DfbF.proj 0) (DfbF.const (Set.mem_univ _)))
  let R (p : M) := ∃ x : M, Sat B p fun G => ¬ F x G
  have dr : Dfb Set.univ fun w : Fin 1 → M => R (w 0) := by
    refine Dfb.congr (p := fun w => ∃ x : M, ¬ ∃ q, Le B.P B.L q (w 0) ∧ Sat B q (F x)) ?_ ?_
    · dfb [dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_,df ?_ ?_]
    · exact fun w => exists_congr fun x => sat_not (k x)
  obtain ⟨p,m,f|f⟩ := hG.decide B.ground (F := R) dr
  · obtain ⟨x,h⟩ := f
    exact (h G hG m (t x)).elim
  · refine ⟨p,m,fun K hK v x => ?_⟩
    by_contra e
    obtain ⟨q,u,y⟩ := dn x K hK e
    obtain ⟨r,_,l,w⟩ := hK.directed _ _ v u
    exact f ⟨r,l,x,y.mono w⟩

end Semantic

namespace Realization
open Graphs Action Support Hereditary Collection Filters Semantic

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

open Classical in
def safe (B : System M J H) (a : M) := if HS B a then a else chk B.P zero

lemma safe_eq (h : HS B a) : safe B a = a := by simp [safe,h]
lemma safe_hs (B : System M J H) (a : M) : HS B (safe B a) := by
  by_cases h : HS B a
  · rwa [safe_eq h]
  · simpa only [safe,ite_eq_right h] using checked B zero

lemma df_safe (B : System M J H) {f : (α → M) → M} (h : DfbF Set.univ f) :
    DfbF Set.univ fun v => safe B (f v) := by
  have d : Dfb Set.univ fun v : Fin 2 → M => safe B (v 0) = v 1 := by
    refine Dfb.congr (p := fun v => (HS B (v 0) ∧ v 0 = v 1) ∨
      (¬ HS B (v 0) ∧ chk B.P zero = v 1)) ?_ ?_
    · dfb [dfHS B ?_,DfbF.const (Set.mem_univ _)]
    · intro v; by_cases y : HS B (v 0) <;> simp [safe,y]
  apply DfbF.of_graph
  exact Dfb.comp₂ (p := fun x y => safe B x = y) d
    (DfbF.of_graph (Set.Definable.preimage_comp (fun i : Option α => i.map some) h)) (.proj _)

def ev (B : System M J H) (G : ZFSet.{u}) (a : M) : N B G :=
  ⟨_,(safe_hs B a).atG G⟩

lemma ev_val (h : HS B a) (G : ZFSet.{u}) : (ev B G a).1 = val G a.1 := by
  change val _ (safe B a).1 = _
  rw [safe_eq h]

lemma representative {x : N B G} : ∃ a : M, HS B a ∧ ev B G a = x := by
  obtain ⟨a,u,r⟩ := inN.mp x.2
  exact ⟨a,u,Subtype.ext ((ev_val u _).trans r)⟩

variable {n : ℕ}

def Meaning (B : System M J H) (φ : Language.set.BoundedFormula α n) (v : α → M)
    (xs : Fin n → M) (G : ZFSet.{u}) := φ.Realize (fun i => ev B G (v i)) (fun i => ev B G (xs i))

def term (v : α → M) (xs : Fin n → M) (t : Language.set.Term (α ⊕ Fin n)) :=
  tv (Sum.elim v xs) t

lemma eval_term (v : α → M) (xs : Fin n → M) (t : Language.set.Term (α ⊕ Fin n)) :
    t.realize (Sum.elim (fun i => ev B G (v i)) (fun i => ev B G (xs i))) =
      ev B G (term v xs t) := by
  rcases t with (i | i) | F
  exacts [rfl,rfl,nomatch F]

lemma eq_meaning (s t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    Meaning B (.equal s t) v xs =
      fun G => val G (safe B (term v xs s)).1 = val G (safe B (term v xs t)).1 := by
  funext G
  simp only [Meaning,BoundedFormula.Realize,eval_term,Subtype.ext_iff]
  rfl

lemma mem_meaning (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    Meaning B (.rel .mem ts) v xs = fun G =>
      val G (safe B (term v xs (ts 0))).1 ∈ val G (safe B (term v xs (ts 1))).1 := by
  funext G
  change (((ts 0).realize (Sum.elim (fun i => ev B G (v i)) (fun i => ev B G (xs i)))).1 ∈
    ((ts 1).realize (Sum.elim (fun i => ev B G (v i)) (fun i => ev B G (xs i)))).1) = _
  rw [eval_term,eval_term]; rfl

lemma all_meaning (φ : Language.set.BoundedFormula α (n+1)) (v : α → M) (xs : Fin n → M) :
    Meaning B φ.all v xs = fun G => ∀ x : M, Meaning B φ v (Fin.snoc xs x) G := by
  funext G
  apply propext
  simp only [Meaning,BoundedFormula.Realize]
  have e (x : M) : (fun i => ev B G (Fin.snoc (α := fun _ => ↥M) xs x i)) =
      Fin.snoc (α := fun _ => ↥(N B G)) (fun i => ev B G (xs i)) (ev B G x) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [e]
  refine ⟨fun h x => h _,fun h x => ?_⟩
  obtain ⟨a,_,rfl⟩ := representative (x := x)
  exact h a

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma dfFinSnoc {γ : Type*} {X : Fin n → (γ → M) → M}
    (hX : ∀ i, DfbF Set.univ (X i)) {a : (γ → M) → M} (ha : DfbF Set.univ a) (i : Fin (n+1)) :
    DfbF Set.univ fun v => Fin.snoc (α := fun _ => ↥M) (fun i => X i v) (a v) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact ha
  · simp only [Fin.snoc_castSucc]; exact hX _

lemma regular (B : System M J H) (φ : Language.set.BoundedFormula α n) :
    (∀ v xs, Local B (Meaning B φ v xs)) ∧
    ∀ {γ : Type} (V : α → (γ → M) → M) (X : Fin n → (γ → M) → M) (p : (γ → M) → M),
      (∀ i, DfbF Set.univ (V i)) → (∀ i, DfbF Set.univ (X i)) → DfbF Set.univ p →
      Dfb Set.univ fun w => Sat B (p w) (Meaning B φ (fun i => V i w) (fun i => X i w)) := by
  have ht {n : ℕ} {γ : Type} {V : α → (γ → M) → M} {X : Fin n → (γ → M) → M}
      (hV : ∀ i, DfbF Set.univ (V i)) (hX : ∀ i, DfbF Set.univ (X i))
      (s : Language.set.Term (α ⊕ Fin n)) :
      DfbF Set.univ fun w => safe B (term (fun i => V i w) (fun i => X i w) s) := by
    apply df_safe
    rcases s with (i | i) | F
    exacts [hV i,hX i,nomatch F]
  induction φ with
  | falsum =>
    refine ⟨fun _ _ _ _ h => False.elim h,?_⟩
    intro γ V X p _ _ d
    exact Dfb.congr (Dfb.not (Dfb.mem d (DfbF.const (Set.mem_univ _)))) fun _ => sat_false
  | equal s t =>
    constructor
    · intro v xs
      rw [eq_meaning]
      exact local_eq (safe_hs _ _).name (safe_hs _ _).name
    · intro γ V X p hV hX hp
      refine Dfb.congr (dfb_EqF (P := B.P) (le := B.L) (Set.mem_univ _) (Set.mem_univ _)
        (ht hV hX s) (ht hV hX t) hp) fun w => ?_
      rw [eq_meaning]
      exact sat_eq (safe_hs _ _).name (safe_hs _ _).name
  | rel R ts =>
    cases R
    constructor
    · intro v xs
      rw [mem_meaning]
      exact local_mem (safe_hs _ _).name (safe_hs _ _).name
    · intro γ V X p hV hX hp
      refine Dfb.congr (dfb_MemF (P := B.P) (le := B.L) (Set.mem_univ _) (Set.mem_univ _)
        (ht hV hX (ts 0)) (ht hV hX (ts 1)) hp) fun w => ?_
      rw [mem_meaning]
      exact sat_mem (safe_hs _ _).name (safe_hs _ _).name
  | imp φ ψ i j =>
    constructor
    · intro v xs
      exact local_imp (i.1 v xs) (j.1 v xs) (i.2 (fun a _ => v a) (fun a _ => xs a) _
        (fun _ => .const (Set.mem_univ _)) (fun _ => .const (Set.mem_univ _)) (.proj 0))
    · intro γ V X p hV hX hp
      refine Dfb.congr (p := fun w => ∀ q : M, Le B.P B.L q (p w) →
        Sat B q (Meaning B φ (fun i => V i w) (fun i => X i w)) →
        Sat B q (Meaning B ψ (fun i => V i w) (fun i => X i w))) ?_ (fun _ => sat_imp (i.1 _ _))
      refine .all (.imp (dfb_Le (Set.mem_univ _) (Set.mem_univ _) (.proj _) (weaken hp)) (.imp ?_ ?_))
      · exact i.2 _ _ _ (fun a => weaken (hV a)) (fun a => weaken (hX a)) (.proj _)
      · exact j.2 _ _ _ (fun a => weaken (hV a)) (fun a => weaken (hX a)) (.proj _)
  | @all n φ i =>
    constructor
    · intro v xs
      rw [all_meaning]
      refine local_all (fun x => i.1 _ _) ?_
      exact i.2 (fun a _ => v a) (fun a w => Fin.snoc (α := fun _ => ↥M) xs (w 1) a)
        (fun w => w 0) (fun _ => .const (Set.mem_univ _))
        (dfFinSnoc (X := fun a _ => xs a) (fun _ => .const (Set.mem_univ _)) (.proj 1)) (.proj 0)
    · intro γ V X p hV hX hp
      refine Dfb.congr (p := fun w => ∀ x : M, Sat B (p w)
        (Meaning B φ (fun i => V i w) (Fin.snoc (fun i => X i w) x))) ?_ ?_
      · apply Dfb.all
        exact i.2 _ (fun a w => Fin.snoc (α := fun _ => ↥M)
          (fun i => X i (fun j => w (.inl j))) (w (.inr ())) a) _
          (fun a => weaken (hV a))
          (dfFinSnoc (γ := γ ⊕ Unit) (X := fun a w => X a (fun j => w (.inl j)))
            (fun a => weaken (hX a)) (.proj _)) (weaken hp)
      · intro w; rw [all_meaning]; exact sat_all

def Forced (B : System M J H) (φ : Language.set.Formula α) (v : α → M) (p : M) :=
  Sat B p fun G => φ.Realize (fun i => ev B G (v i))

lemma force_iff (φ : Language.set.Formula α) (v : α → M) :
    Forced B φ v p ↔ Sat B p (Meaning B φ v Fin.elim0) := by
  unfold Forced Meaning Formula.Realize
  apply iff_of_eq; apply congrArg (Sat B p); funext G
  rw [Subsingleton.elim (fun i : Fin 0 => ev B G (Fin.elim0 i)) (default : Fin 0 → N B G)]

lemma dfForced (B : System M J H) (φ : Language.set.Formula α) {γ : Type}
    (V : α → (γ → M) → M) (hV : ∀ i, DfbF Set.univ (V i))
    {p : (γ → M) → M} (hp : DfbF Set.univ p) :
    Dfb Set.univ fun w => Forced B φ (fun i => V i w) (p w) := by
  refine Dfb.congr ((regular B φ).2 V (fun i _ => i.elim0) p hV (fun i => i.elim0) hp) fun w => ?_
  exact force_iff φ _

lemma local_force (B : System M J H) (φ : Language.set.Formula α) (v : α → M) :
    Local B fun G => φ.Realize (fun i => ev B G (v i)) := by
  intro G hG h
  obtain ⟨p,m,u⟩ := (regular B φ).1 v Fin.elim0 G hG (by
    unfold Meaning; rw [Subsingleton.elim (fun i => ev B G (Fin.elim0 i)) (default : Fin 0 → N B G)]
    exact h)
  exact ⟨p,m,(force_iff φ v).mpr u⟩

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma congr_realize (φ : Language.set.Formula α) {D E : ZFSet.{u}} (w : D = E)
    {f : α → D} {t : α → E} (h : ∀ i, (f i).1 = (t i).1) : φ.Realize f ↔ φ.Realize t := by
  subst E
  rw [show f = t from funext fun i => Subtype.ext (h i)]

lemma move_force (φ : Language.set.Formula α) {v : α → M}
    (d : ∀ i, HS B (v i)) (m : p.1 ∈ B.P.1) (u : Forced B φ v p) (g : H) :
    Forced B φ (fun i => ren B g (v i)) (B.cp g p) := by
  intro G hG r
  apply (congr_realize φ (sameN B g G) (f := fun i => ev B (pull B g G) (v i)) ?_).mp
  · exact u _ (pulled hG g) (mem_pull.mpr ⟨m,r⟩)
  · intro i
    rw [ev_val (d i),ev_val ((d i).rename g),val_pull g (d i).name]

end Realization

/-! ## Closing the model under the ZF operations -/

namespace Build
open Graphs Action Support Hereditary Collection Filters

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

variable {S T : Set M} {E : Set J}

/-- Form the name in the ground model and check both hereditary
symmetry and the exact membership rule for its value. -/
lemma buildHS {Q : M → M → Prop}
    (d : Dfb Set.univ fun v : Fin 2 → M => Q (v 0) (v 1))
    (y : M) (w : ∀ b p, Q b p → rank b.1 < rank y.1 ∧ HS B b ∧ p.1 ∈ B.P.1)
    (f : E.Finite) (k : ∀ g, Fix B g E → ∀ b p, Q b p → Q (ren B g b) (B.cp g p)) :
    ∃ a : M, HS B a ∧ Supports B a E ∧
      (∀ z : M, z.1 ∈ a.1 ↔ ∃ b p, z = pr b p ∧ Q b p) ∧
      ∀ G x, x ∈ val G a.1 ↔ ∃ b p : M, p.1 ∈ G ∧ Q b p ∧ val G b.1 = x := by
  obtain ⟨a,u,v⟩ := mkName (P := B.P) d y fun b p h =>
    ⟨(w b p h).1,(w b p h).2.1.name,(w b p h).2.2⟩
  have t {b p : M} (h : (pr b p).1 ∈ a.1.1) : Q b p := by
    obtain ⟨x,q,e,r⟩ := (u _).mp h
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e; exact r
  have s : Supports B a.1 E := by
    intro g l
    apply ext_iff'.mpr; intro z
    rw [ren_mem (B := B) a.2, u]
    constructor
    · rintro ⟨b,p,h,rfl⟩
      exact ⟨_,_,rfl,k g l b p (t h)⟩
    · rintro ⟨b,p,rfl,h⟩
      obtain ⟨_,m,o⟩ := w b p h
      exact ⟨_,_,(u _).mpr ⟨_,_,rfl,k g⁻¹ l.inv b p h⟩,by rw [uncancel g m.name,cp_unc g o]⟩
  exact ⟨_,introHS a.2 ⟨E,f,s⟩ (by rintro b ⟨p,h⟩; exact (w _ _ (t h)).2.1),s,u,v⟩

lemma image₂ {R : M → M → M → Prop} (s : SmallIn S) (t : SmallIn T)
    (d : Dfb Set.univ fun v : Fin 3 → M => R (v 0) (v 1) (v 2))
    (u : ∀ x ∈ S, ∀ y ∈ T, ∀ a b, R x y a → R x y b → a = b) :
    SmallIn {a | ∃ x ∈ S, ∃ y ∈ T, R x y a} := by
  let Q (z a : M) := ∃ x y, z = pr x y ∧ R x y a
  have h := Collection.image (R := Q) (Shared.prod s t) (by unfold Q; dfb [d.comp₃ ?_ ?_ ?_]) (by
    rintro _ ⟨x,m,y,n,rfl⟩ a b ⟨o,p,e,i⟩ ⟨r,l,v,j⟩
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    obtain ⟨rfl,rfl⟩ := pr_inj.mp v
    exact u _ m _ n a b i j)
  refine Eq.mp (congrArg SmallIn ?_) h
  ext a
  constructor
  · rintro ⟨_,⟨x,m,y,n,rfl⟩,o,p,e,i⟩
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    exact ⟨_,m,_,n,i⟩
  · rintro ⟨x,m,y,n,i⟩; exact ⟨_,⟨x,m,y,n,rfl⟩,x,y,rfl,i⟩

def spread (B : System M J H) (S : Set M) : Set M := {a | ∃ g : H, ∃ b ∈ S, ren B g b = a}

lemma small_spread (s : SmallIn S) (h : ∀ a ∈ S, HS B a) : SmallIn (spread B S) := by
  have t := image₂ (R := Graphs.Rel B) B.group s
    (by exact dfRel B (.proj _) (.proj _) (.proj _)) (by
      rintro _ ⟨g,rfl⟩ _ _ _ _ j k; exact Graphs.unique j k)
  refine Eq.mp (congrArg SmallIn ?_) t
  ext a
  constructor
  · rintro ⟨_,⟨g,rfl⟩,b,m,r⟩; exact ⟨g,b,m,(lookup (h b m).name).mp r⟩
  · rintro ⟨g,b,m,r⟩; exact ⟨_,⟨g,rfl⟩,b,m,(lookup (h b m).name).mpr r⟩

lemma spread_hs (h : ∀ a ∈ S, HS B a) : ∀ a ∈ spread B S, HS B a := by
  rintro _ ⟨g,b,m,rfl⟩; exact (h b m).rename g

lemma spread_closed (h : ∀ a ∈ S, HS B a) (g : H) (t : a ∈ spread B S) :
    ren B g a ∈ spread B S := by
  obtain ⟨k,b,m,rfl⟩ := t
  exact ⟨g*k,b,m,ren_mul g k (h b m).name⟩

lemma within (h : HS B a) (m : a ∈ S) : a ∈ spread B S := ⟨1,a,m,ren_one h.name⟩

/-- A ground set of HS names need not be invariant. Its translates
together give an invariant name covering all the original values. -/
lemma envelope (hG : Gen B G) (s : SmallIn S) (h : ∀ a ∈ S, HS B a) :
    ∃ y : N B G, ∀ a ∈ S, val G a.1 ∈ y.1 := by
  have v := small_spread s h
  obtain ⟨a,u,_,_,e⟩ := buildHS (B := B) (Q := fun b p => b ∈ spread B S ∧ p.1 ∈ B.P.1)
    (by dfb [dfb_mem v ?_,DfbF.const (Set.mem_univ _)]) (obj v)
    (fun b p m => ⟨rank_lt_of_mem (mem_obj.mpr m.1),spread_hs h b m.1,m.2⟩)
    Set.finite_empty (fun g _ b p m => ⟨spread_closed h g m.1,B.cp_in _ _ m.2⟩)
  obtain ⟨p,m⟩ := hG.nonempty
  exact ⟨⟨_,u.atG G⟩,fun b k => (e _ _).mpr ⟨b,p,m,⟨within (h b k) k,hG.subset m⟩,rfl⟩⟩

lemma bounded_hs (B : System M J H) (y : M) :
    SmallIn {b : M | HS B b ∧ rank b.1 < rank y.1} := by
  exact collect (p := fun b => HS B b ∧ rank b.1 < rank y.1)
    (by dfb [dfHS B ?_,dfb_rank ?_ ?_,DfbF.const (Set.mem_univ _)]) y (fun _ m => m.2)

end Build

namespace ZF
open Graphs Action Support Hereditary Collection Filters Semantic Realization Build

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

open Order
variable {n : ℕ}

lemma joint [Finite α] {v : α → M} (h : ∀ i, HS B (v i)) :
    ∃ E : Set J, E.Finite ∧ ∀ i, Supports B (v i) E := by
  choose e f s using fun i => (h i).sym
  exact ⟨⋃ i, e i,Set.finite_iUnion f,fun i g m => s i g (m.mono (Set.subset_iUnion e i))⟩

lemma mem_move (ha : nm B a) (hb : nm B b) (g : H) (m : p.1 ∈ B.P.1)
    (u : MemF B.P B.L a b p) : MemF B.P B.L (ren B g a) (ren B g b) (B.cp g p) := by
  apply (sat_mem (ren_name ha g) (ren_name hb g)).mp
  intro G hG v
  have t : val (pull B g G) a.1 ∈ val (pull B g G) b.1 := ((sat_mem ha hb).mpr u).move g m G hG v
  rwa [val_pull g ha,val_pull g hb] at t

lemma pairing (hG : Gen B G) (x y : N B G) : ∃ z : N B G, x.1 ∈ z.1 ∧ y.1 ∈ z.1 := by
  obtain ⟨a,u,e⟩ := inN.mp x.2
  obtain ⟨b,v,t⟩ := inN.mp y.2
  refine ⟨⟨_,(u.up v).atG G⟩,?_⟩
  change x.1 ∈ val G (upn _ _ _).1 ∧ y.1 ∈ val G (upn _ _ _).1
  simp [val_upn hG,e,t]

lemma unions (hG : Gen B G) (x : N B G) :
    ∃ z : N B G, ∀ w y : N B G, y.1 ∈ w.1 → w.1 ∈ x.1 → y.1 ∈ z.1 := by
  obtain ⟨a,u,e⟩ := inN.mp x.2
  obtain ⟨z,t⟩ := envelope hG (bounded_hs B a) (fun _ m => m.1)
  refine ⟨z,fun w y i j => ?_⟩
  rw [← e] at j
  obtain ⟨b,m,v,o⟩ := occurs u j
  rw [← o] at i
  obtain ⟨c,k,d,r⟩ := occurs v i
  rw [← r]
  exact t c ⟨d,(dom_info v.name k).2.trans (dom_info u.name m).2⟩

lemma powers (hG : Gen B G) (x : N B G) :
    ∃ y : N B G, ∀ z : N B G, z.1 ⊆ x.1 → z.1 ∈ y.1 := by
  obtain ⟨a,u,e⟩ := inN.mp x.2
  have s := subsets (Shared.prod (dom a) (inside B.P))
  have k := s.filter (p := HS B) (dfHS B (.proj _))
  obtain ⟨y,h⟩ := envelope hG k (fun _ t => t.2)
  refine ⟨y,fun z sub => ?_⟩
  obtain ⟨c,v,t⟩ := inN.mp z.2
  obtain ⟨E,i,j⟩ := u.sym
  obtain ⟨F,l,r⟩ := v.sym
  obtain ⟨d,w,_,o,b⟩ := buildHS (B := B) (Q := fun b p => Dom a b ∧ p.1 ∈ B.P.1 ∧
    MemF B.P B.L b c p)
    (by dfb [dfb_Dom a ?_, DfbF.const (Set.mem_univ _), dfb_MemF (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_])
    a (fun b p m => ⟨(dom_info u.name m.1).2,u.down m.1,m.2.1⟩) (i.union l) (by
      rintro g m b p ⟨f,n,q⟩
      have g₁ := ren_dom u.name g f
      have g₂ := mem_move (u.down f).name v.name g n q
      rw [j g (m.mono Set.subset_union_left)] at g₁
      rw [r g (m.mono Set.subset_union_right)] at g₂
      exact ⟨g₁,B.cp_in _ _ n,g₂⟩)
  have he : val G d.1 = z.1 := by
    apply ZFSet.ext; intro z'
    rw [b,← t]
    constructor
    · rintro ⟨b,p,m,⟨f,_,q⟩,rfl⟩
      exact (sat_mem (u.down f).name v.name).mpr q G hG m
    · intro m
      have f := sub (t ▸ m)
      rw [← e] at f
      obtain ⟨b,y',j',rfl⟩ := occurs u f
      obtain ⟨p,hp,q⟩ := local_mem j'.name v.name G hG m
      exact ⟨b,p,hp,⟨y',hG.subset hp,(sat_mem j'.name v.name).mp q⟩,rfl⟩
  rw [← he]
  refine h d ⟨?_,w⟩
  intro a' ha'
  obtain ⟨b,p,o',m,n,_⟩ := (o _).mp ha'
  exact ⟨b,m,p,n,o'⟩

lemma sep (hG : Gen B G) (φ : Language.set.Formula (Fin n ⊕ Fin 1)) (v : Fin n → N B G)
    (z : N B G) : ∃ y : N B G, ∀ x : N B G, x.1 ∈ y.1 ↔ x.1 ∈ z.1 ∧ φ.Realize (Sum.elim v ![x]) := by
  obtain ⟨a,u,e⟩ := inN.mp z.2
  choose t c r using fun i => representative (x := v i)
  let V (b : M) := Sum.elim t ![b]
  have hv (b : M) (h : HS B b) : ∀ i, HS B (V b i) := by
    rintro (i|i); exact c i; fin_cases i; exact h
  have ht (b : M) : (fun i => ev B G (V b i)) = Sum.elim v ![ev B G b] := by
    funext i; rcases i with i|i
    · exact r i
    · fin_cases i; rfl
  obtain ⟨E,i,j⟩ := u.sym
  obtain ⟨F,l,k⟩ := joint c
  obtain ⟨d,w,_,_,o⟩ := buildHS (B := B) (Q := fun b p => Dom a b ∧ p.1 ∈ B.P.1 ∧
    MemF B.P B.L b a p ∧ Forced B φ (V b) p) (by
      refine .and (dfb_Dom _ (.proj _)) (.and (.mem (.proj _) (.const (Set.mem_univ _))) (.and
        (dfb_MemF (Set.mem_univ _) (Set.mem_univ _) (.proj _) (.const (Set.mem_univ _)) (.proj _))
        (dfForced B φ (fun i w => V (w 0) i) (fun i => ?_) (.proj _))))
      rcases i with i|i
      · exact .const (Set.mem_univ _)
      · fin_cases i; exact .proj 0)
    a (fun b p m => ⟨(dom_info u.name m.1).2,u.down m.1,m.2.1⟩) (i.union l) (by
      rintro g m b p ⟨f,n,q,o⟩
      have g₁ := ren_dom u.name g f
      have g₂ := mem_move (u.down f).name u.name g n q
      rw [j g (m.mono Set.subset_union_left)] at g₁ g₂
      refine ⟨g₁,B.cp_in _ _ n,g₂,?_⟩
      have ev' : (fun i => ren B g (V b i)) = V (ren B g b) := by
        funext x; rcases x with x|x
        · exact k x g (m.mono Set.subset_union_right)
        · fin_cases x; rfl
      have h := move_force φ (hv b (u.down f)) n o g
      rwa [ev'] at h)
  refine ⟨⟨_,w.atG G⟩,fun x => (o G x.1).trans ?_⟩
  rw [← e]
  constructor
  · rintro ⟨b,p,m,⟨f,_,q,h⟩,v'⟩
    have eq : ev B G b = x := Subtype.ext ((ev_val (u.down f) _).trans v')
    have df : φ.Realize (fun i => ev B G (V b i)) := h G hG m
    rw [ht,eq] at df
    exact ⟨v' ▸ (sat_mem (u.down f).name u.name).mpr q G hG m,df⟩
  · rintro ⟨m,h⟩
    obtain ⟨b,f,k',v'⟩ := occurs u m
    have eq : ev B G b = x := Subtype.ext ((ev_val k' _).trans v')
    obtain ⟨p,hp,q⟩ := local_mem k'.name u.name G hG (by dsimp only; rwa [v'])
    obtain ⟨p',hp',q'⟩ := local_force B φ (V b) G hG (by dsimp only; rwa [ht,eq])
    obtain ⟨s,m',a₁,a₂⟩ := hG.directed _ _ hp hp'
    exact ⟨b,s,m',⟨f,a₁.1,(sat_mem k'.name u.name).mp (q.mono a₁),q'.mono a₂⟩,v'⟩

lemma repl (hG : Gen B G) (φ : Language.set.Formula (Fin n ⊕ Fin 2)) (v : Fin n → N B G)
    (z : N B G) (h : ∀ x : N B G, x.1 ∈ z.1 → ∃ y, φ.Realize (Sum.elim v ![x,y])) :
    ∃ s : N B G, ∀ x : N B G, x.1 ∈ z.1 → ∃ y : N B G, y.1 ∈ s.1 ∧ φ.Realize (Sum.elim v ![x,y]) := by
  obtain ⟨a,u,e⟩ := inN.mp z.2
  choose t _ r using fun i => representative (x := v i)
  let V (b c : M) := Sum.elim t ![b,c]
  have ht (b c : M) : (fun i => ev B G (V b c i)) = Sum.elim v ![ev B G b,ev B G c] := by
    funext i; rcases i with i|i
    · exact r i
    · fin_cases i <;> rfl
  let W (b p c : M) := HS B c ∧ Forced B φ (V b c) p
  have d : Dfb Set.univ fun w : Fin 3 → M => W (w 0) (w 1) (w 2) := by
    refine .and (dfHS B (.proj _)) (dfForced B φ (fun i w => V (w 0) (w 2) i) (fun i => ?_) (.proj _))
    rcases i with i|i
    · exact .const (Set.mem_univ _)
    · fin_cases i; exact .proj 0; exact .proj 2
  let R (l c : M) := ∃ b p, l = pr b p ∧ W b p c
  obtain ⟨D,s⟩ := Collection.bound (R := R) (Shared.prod (dom a) (inside B.P)) (by
    unfold R; dfb [d.comp₃ ?_ ?_ ?_])
  obtain ⟨y,k⟩ := envelope hG (bounded_hs B D) (fun _ m => m.1)
  refine ⟨y,fun x m => ?_⟩
  obtain ⟨w,o⟩ := h x m
  rw [← e] at m
  obtain ⟨b,f,k',v'⟩ := occurs u m
  have eq : ev B G b = x := Subtype.ext ((ev_val k' _).trans v')
  obtain ⟨c,j,l⟩ := representative (x := w)
  obtain ⟨p,hp,q⟩ := local_force B φ (V b c) G hG (by dsimp only; rwa [ht,eq,l])
  obtain ⟨c',i,b',p',u',j',k''⟩ := s (pr b p) ⟨b,f,p,hG.subset hp,rfl⟩ ⟨c,b,p,rfl,j,q⟩
  obtain ⟨rfl,rfl⟩ := pr_inj.mp u'
  refine ⟨ev B G c',by rw [ev_val j']; exact k c' ⟨j',i⟩,?_⟩
  have w' : φ.Realize (fun i => ev B G (V b c' i)) := k'' G hG hp
  rwa [ht,eq] at w'

/-- The symmetric extension satisfies the full theory, including both
schemes, with the original first-order interpretations of the axioms. -/
theorem models_zf (hG : Gen B G) : N B G ⊨ Theory.zf := by
  have htr := transitive B G
  have hsub := base_sub hG
  simp only [Theory.zf_model_iff, set.realize_pairing, set.realize_union, set.realize_powerSet,
    set.realize_infinity, set.realize_separation, set.realize_replacement, relMap_mem_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨htr.realize_extensionality, htr.realize_emptySet_iff.2 ?_, pairing hG, unions hG,
    fun x => ?_, ?_, realize_foundation_coe _, fun _ φ v z => sep hG φ v z,
    fun _ φ v z h => repl hG φ v z fun x hx => (h x hx).exists⟩
  · exact hsub (by rw [← zero_val (M := M)]; exact zero.2)
  · obtain ⟨y,hy⟩ := powers hG x
    exact ⟨y,fun z hz => hy z fun w hw => hz ⟨w,htr.mem_trans hw z.2⟩ hw⟩
  · refine ⟨⟨(om : M).1,hsub om.2⟩,⟨⟨(zero : M).1,hsub zero.2⟩,
      (mem_om (x := (zero : M))).2 ⟨0,rfl⟩,fun z hz => ?_⟩,fun y hy => ?_⟩
    · exact notMem_empty z.1 (zero_val (M := M) ▸ hz)
    · obtain ⟨n,hn⟩ := mem_om.1 (show (el (y := (om : M)) hy).1 ∈ _ from hy)
      refine ⟨⟨(num (n + 1) : M).1,hsub (num (n + 1)).2⟩,
        (mem_om (x := (num (n + 1) : M))).2 ⟨n+1,rfl⟩,fun z => ?_⟩
      have e : y.1 = (num n : M).1 := congrArg Subtype.val hn
      show z.1 ∈ insert (num n : M).1 (num n : M).1 ↔ _
      rw [mem_insert_iff,← e,Subtype.ext_iff,or_comm]

end ZF

/-! ## Names for graphs and their translates -/

namespace Packages
open Graphs Action Support Hereditary Collection Filters Build

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

variable {S T : Set M} {Q R : M → M → Prop} {E : Set J}

def Built (Q : M → M → Prop) (a : M) := ∀ w : M, w.1 ∈ a.1 ↔ ∃ b p, w = pr b p ∧ Q b p
def Full (B : System M J H) (S : Set M) (b p : M) := b ∈ S ∧ p.1 ∈ B.P.1

lemma Built.unique (h : Built Q a) (k : Built Q b) : a = b :=
  ext_iff'.mpr fun w => (h w).trans (k w).symm

lemma Built.atPair (h : Built Q a) : (pr b p).1 ∈ a.1 ↔ Q b p := by
  rw [h]
  exact ⟨by rintro ⟨y,q,e,k⟩; obtain ⟨rfl,rfl⟩ := pr_inj.mp e; exact k,fun k => ⟨_,_,rfl,k⟩⟩

lemma Built.mem (h : Built Q a) {x : ZFSet.{u}} :
    x ∈ val G a.1 ↔ ∃ b p : M, p.1 ∈ G ∧ Q b p ∧ val G b.1 = x := by
  simp only [mem_value,h.atPair]

lemma Built.full (h : Built (Full B S) a) (hG : Gen B G) {x : ZFSet.{u}} :
    x ∈ val G a.1 ↔ ∃ b ∈ S, val G b.1 = x := by
  obtain ⟨p,m⟩ := hG.nonempty
  rw [h.mem]
  exact ⟨by rintro ⟨b,_,_,⟨k,_⟩,rfl⟩; exact ⟨b,k,rfl⟩,
    by rintro ⟨b,k,rfl⟩; exact ⟨b,p,m,⟨k,hG.subset m⟩,rfl⟩⟩

lemma ren_built (n : nm B a) (t : Built Q a) (u : Built R b)
    (v : ∀ x p, Q x p → R (ren B g x) (B.cp g p))
    (w : ∀ x p, R x p → Q (ren B g⁻¹ x) (B.cp g⁻¹ p)) (m : nm B b) : ren B g a = b := by
  apply ext_iff'.mpr; intro z
  rw [ren_mem n,u]
  constructor
  · rintro ⟨x,p,r,rfl⟩; exact ⟨_,_,rfl,v x p (t.atPair.mp r)⟩
  · rintro ⟨x,p,rfl,r⟩
    obtain ⟨o,k⟩ := nm_pair m (u.atPair.mpr r)
    exact ⟨_,_,t.atPair.mpr (w x p r),by rw [uncancel g o,cp_unc g k]⟩

lemma ren_full (n : HS B a) (t : Built (Full B S) a) (m : HS B b) (u : Built (Full B T) b)
    (v : ∀ x ∈ S, ren B g x ∈ T) (w : ∀ x ∈ T, ren B g⁻¹ x ∈ S) : ren B g a = b :=
  ren_built n.name t u (fun _ _ h => ⟨v _ h.1,B.cp_in _ _ h.2⟩)
    (fun _ _ h => ⟨w _ h.1,B.cp_in _ _ h.2⟩) m.name

lemma full_exists (s : SmallIn S) (h : ∀ x ∈ S, HS B x) (f : E.Finite)
    (k : ∀ g, Fix B g E → ∀ x ∈ S, ren B g x ∈ S) :
    ∃ a : M, HS B a ∧ Built (Full B S) a := by
  obtain ⟨a,u,_,v,_⟩ := buildHS (B := B) (Q := Full B S)
    (by unfold Full; dfb [dfb_mem s ?_,DfbF.const (Set.mem_univ _)]) (obj s)
    (fun x p m => ⟨rank_lt_of_mem (mem_obj.mpr m.1),h x m.1,m.2⟩) f
    (fun g l x p m => ⟨k g l x m.1,B.cp_in _ _ m.2⟩)
  exact ⟨a,u,v⟩

lemma dfOp (P : M) {x y : (α → M) → M} (i : DfbF Set.univ x) (j : DfbF Set.univ y) :
    DfbF Set.univ fun w => opn P (x w) (y w) :=
  Extension.DfbF.upn P (Extension.DfbF.upn P i i) (Extension.DfbF.upn P i j)

lemma dfBuilt (Q : M → M → M → Prop)
    (d : Dfb Set.univ fun v : Fin 3 → M => Q (v 0) (v 1) (v 2))
    {x y : (α → M) → M} (i : DfbF Set.univ x) (j : DfbF Set.univ y) :
    Dfb Set.univ fun w => Built (Q (x w)) (y w) := by
  refine Dfb.comp₂ (p := fun x y => Built (Q x) y) ?_ i j
  unfold Built; dfb [d.comp₃ ?_ ?_ ?_]

lemma dfFull (B : System M J H) (S : M → Set M)
    (d : Dfb Set.univ fun v : Fin 2 → M => v 1 ∈ S (v 0))
    {x y : (α → M) → M} (i : DfbF Set.univ x) (j : DfbF Set.univ y) :
    Dfb Set.univ fun w => Built (Full B (S (x w))) (y w) := by
  refine dfBuilt (fun a => Full B (S a)) ?_ i j
  exact .and (Dfb.comp₂ (p := fun x y => y ∈ S x) d (.proj _) (.proj _))
    (.mem (.proj _) (.const (Set.mem_univ _)))

end Packages

namespace Sweep
open Graphs Action Support Hereditary Collection Filters Build Packages

variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}

variable {S T : Set M} {Q : M → M → Prop}

def checks (P : M) (S : Set M) := {y | ∃ x ∈ S, y = chk P x}
def ops (P : M) (S T : Set M) := {y | ∃ x ∈ S, ∃ z ∈ T, y = opn P x z}

lemma small_checks (P : M) (s : SmallIn S) : SmallIn (checks P S) :=
  Collection.image (R := fun x y => y = chk P x) s (by dfb [DfbF.chk P ?_])
    (fun _ _ _ _ i j => i.trans j.symm)

lemma small_ops (P : M) (s : SmallIn S) (t : SmallIn T) : SmallIn (ops P S T) :=
  image₂ (R := fun x y z => z = opn P x y) s t (by dfb [dfOp P ?_ ?_])
    (fun _ _ _ _ _ _ i j => i.trans j.symm)

lemma checked_mem (P : M) (s : a ∈ S) : chk P a ∈ checks P S := ⟨_,s,rfl⟩
lemma op_mem (P : M) (s : a ∈ S) (t : b ∈ T) : opn P a b ∈ ops P S T := ⟨_,s,_,t,rfl⟩

/-- A set of local graph entries and all their translates, each
with its translated condition. -/
lemma sweep (B : System M J H)
    (d : Dfb Set.univ fun w : Fin 2 → M => Q (w 0) (w 1)) (v : SmallIn S)
    (t : ∀ a p, Q a p → a ∈ S ∧ HS B a ∧ p.1 ∈ B.P.1) :
    ∃ b : M, HS B b ∧ Supports B b ∅ ∧ ∀ G x, x ∈ val G b.1 ↔
      ∃ a p : M, Q a p ∧ ∃ g : H, (B.cp g p).1 ∈ G ∧ val G (ren B g a).1 = x := by
  let R (x y : M) := ∃ a p h : M, Q a p ∧ Tag B h ∧ Graphs.Rel B h a x ∧ Cond B h p y
  have u {x y} : R x y ↔
      ∃ a p : M, Q a p ∧ ∃ g : H, ren B g a = x ∧ B.cp g p = y := by
    constructor
    · rintro ⟨a,p,_,j,⟨g,rfl⟩,i,k⟩
      exact ⟨a,p,j,g,(lookup (t a p j).2.1.name).mp i,(cond_iff.mp k).2⟩
    · rintro ⟨a,p,j,g,rfl,rfl⟩
      exact ⟨a,p,_,j,⟨g,rfl⟩,spec g (t a p j).2.1.name,cond_iff.mpr ⟨(t a p j).2.2,rfl⟩⟩
  have f := small_spread (v.filter (p := HS B) (dfHS B (.proj _))) (B := B) (fun _ h => h.2)
  obtain ⟨b,h,s,_,k⟩ := buildHS (Q := R) (B := B) (by
    unfold R
    dfb [d.comp₂ ?_ ?_,dfTag B ?_,dfRel B ?_ ?_ ?_,dfCond B ?_ ?_ ?_])
    (obj f) (by
      intro a p m
      obtain ⟨y,q,j,g,rfl,rfl⟩ := u.mp m
      obtain ⟨l,i,k⟩ := t y q j
      exact ⟨rank_lt_of_mem ((mem_obj (h := f)).mpr ⟨g,y,⟨l,i⟩,rfl⟩),i.rename g,B.cp_in _ _ k⟩)
    Set.finite_empty (by
      intro g _ x p w
      obtain ⟨a,q,j,h,rfl,rfl⟩ := u.mp w
      obtain ⟨_,i,k⟩ := t a q j
      exact u.mpr ⟨a,q,j,g*h,ren_mul _ _ i.name,B.cp_mul _ _ _ k⟩)
  refine ⟨b,h,s,fun G x => (k G x).trans ?_⟩
  constructor
  · rintro ⟨y,p,m,l,rfl⟩
    obtain ⟨a,q,j,g,rfl,rfl⟩ := u.mp l
    exact ⟨a,q,j,g,m,rfl⟩
  · rintro ⟨a,p,j,g,m,rfl⟩
    exact ⟨_,_,m,u.mpr ⟨a,p,j,g,rfl,rfl⟩,rfl⟩

end Sweep

/-! ## Finite sets, indexed families and padding -/

namespace Choice
open Collection

/-! Graphs on arbitrary index sets. The functions used to present them
externally may take arbitrary values off the domain. Both the given
graph and the choice graph must be sets of the model. -/

abbrev Family (I : M) (f : M → M) := SmallIn {v : M | ∃ x : M, x.1 ∈ I.1 ∧ v = pr x (f x)}

def Selector (I : M) (f : M → M) := ∃ g : M → M, Family I g ∧
  ∀ x : M, x.1 ∈ I.1 → (g x).1 ∈ (f x).1

def ChoiceIn (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (m : ℕ) :=
  ∀ (I : M) (f : M → M), Family I f →
    (∀ x : M, x.1 ∈ I.1 → SizeIn (f x) (num m)) → Selector I f

variable {I x y z : M} {f : M → M} {m : ℕ}

lemma Family.application (s : Family I f) :
    (pr x y).1 ∈ (obj s).1 ↔ x.1 ∈ I.1 ∧ f x = y := by
  rw [mem_obj]
  exact ⟨by rintro ⟨w,h,e⟩; obtain ⟨rfl,rfl⟩ := pr_inj.mp e; exact ⟨h,rfl⟩,
    by rintro ⟨h,rfl⟩; exact ⟨_,h,rfl⟩⟩

lemma Family.defined (s : Family I f) {a b : (α → M) → M} (h : DfbF Set.univ a)
    (k : DfbF Set.univ b) :
    Dfb Set.univ fun w => (a w).1 ∈ I.1 ∧ f (a w) = b w := by
  refine Dfb.comp₂ (p := fun x y => x.1 ∈ I.1 ∧ f x = y) ?_ h k
  refine Dfb.congr (p := fun w => (pr (w 0) (w 1)).1 ∈ (obj s).1) ?_ (fun _ => s.application.symm)
  dfb [DfbF.const (Set.mem_univ _)]

lemma family_of_defined
    (d : Dfb Set.univ fun w : Fin 2 → M => (w 0).1 ∈ I.1 ∧ f (w 0) = w 1) : Family I f := by
  let R (x v : M) := ∃ y : M, (pr x y = v) ∧ (x.1 ∈ I.1 ∧ f x = y)
  have e {x v} (h : R x v) : v = pr x (f x) := by
    obtain ⟨_,rfl,_,rfl⟩ := h; rfl
  have t := Collection.image (R := R) (inside I) (by
    unfold R
    refine .ex (.and ?_ (Dfb.comp₂ (p := fun x y => x.1 ∈ I.1 ∧ f x = y) d (.proj _) (.proj _)))
    dfb) (fun _ _ _ _ h k => (e h).trans (e k).symm)
  refine Eq.mp (congrArg SmallIn ?_) t
  ext v
  exact ⟨by rintro ⟨x,m,r⟩; exact ⟨x,m,e r⟩,by rintro ⟨x,m,rfl⟩; exact ⟨x,m,_,rfl,m,rfl⟩⟩

lemma Family.values (s : Family I f) : SmallIn {y | ∃ x : M, x.1 ∈ I.1 ∧ f x = y} := by
  have v := Collection.image (R := fun x y => x.1 ∈ I.1 ∧ f x = y) (inside I)
    (s.defined (.proj _) (.proj _)) (fun _ _ _ _ h k => h.2.symm.trans k.2)
  refine Eq.mp (congrArg SmallIn ?_) v
  ext y
  exact ⟨by rintro ⟨x,m,_,e⟩; exact ⟨x,m,e⟩,by rintro ⟨x,m,e⟩; exact ⟨x,m,m,e⟩⟩

lemma choose_defined {R : M → M → Prop}
    (d : Dfb Set.univ fun w : Fin 2 → M => R (w 0) (w 1))
    (h : ∀ x : M, x.1 ∈ I.1 → ∃! y, R x y) :
    ∃ g : M → M, Family I g ∧ ∀ x : M, x.1 ∈ I.1 → R x (g x) := by
  classical
  let g (x : M) := if m : x.1 ∈ I.1 then (h x m).choose else zero
  have a (x : M) (m : x.1 ∈ I.1) : R x (g x) := by
    unfold g; rw [dite_eq_left m]; exact (h x m).choose_spec.1
  refine ⟨g,family_of_defined ?_,a⟩
  refine Dfb.congr (.and (Dfb.mem (.proj 0) (.const (Set.mem_univ I))) d) fun w =>
    and_congr_right (fun m => ?_)
  exact ⟨fun e => e ▸ a _ m,fun r => (h _ m).unique (a _ m) r⟩

def box (y k : M) : M := ⟨_,prod_mem y.2 k⟩

lemma df_box (k : M) {a b : (α → M) → M} (h : DfbF Set.univ a)
    (t : DfbF Set.univ b) : Dfb Set.univ fun v => box (a v) k = b v := by
  refine Dfb.comp₂ (p := fun x y => box x k = y) ?_ h t
  refine Dfb.congr (p := fun v => ∀ z : M, z.1 ∈ (v 1).1 ↔
    ∃ x y : M, x.1 ∈ (v 0).1 ∧ y.1 ∈ k.1 ∧ z = pr x y) ?_ ?_
  · dfb [DfbF.const (Set.mem_univ _)]
  · intro v
    rw [eq_comm,ext_iff']
    refine forall_congr' fun z => iff_congr Iff.rfl ?_
    change z.1 ∈ ZFSet.prod _ _ ↔ _
    rw [mem_prod]
    exact ⟨by rintro ⟨_,m,_,n,e⟩; exact ⟨el m,el n,m,n,Subtype.ext e⟩,
      by rintro ⟨x,y,m,n,rfl⟩; exact ⟨_,m,_,n,rfl⟩⟩

lemma card_num (n : ℕ) : SizeIn (num n : M) (num n) := by
  let v (i : Fin n) := (num i.val : M).1
  have t : Function.Injective v := fun _ _ e => Fin.ext (num_inj (M := M) (Subtype.ext e))
  have e : ((num n : M).1 : Set ZFSet.{u}) = Set.range v := by
    ext x; constructor
    · intro p
      obtain ⟨l,h,u⟩ := (mem_num (m := el (y := (num n : M)) p)).mp p
      exact ⟨⟨l,h⟩,congrArg Subtype.val u.symm⟩
    · rintro ⟨i,rfl⟩
      exact (mem_num (m := num i.val) (M := M)).mpr ⟨_,i.2,rfl⟩
  rw [sizeIn_iff,e]
  exact ⟨Set.finite_range _,by rw [Set.ncard_range_of_injective t,Nat.card_fin]⟩

lemma size_box {n : ℕ} (a : SizeIn x (num m)) (b : SizeIn y (num n)) :
    SizeIn (box x y) (num (m*n)) := by
  let k : ZFSet.{u} × ZFSet.{u} → ZFSet.{u} := fun a => pair a.1 a.2
  have h : Function.Injective k := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e; rfl
  have e : ((box x y).1 : Set ZFSet.{u}) = k '' ((x.1 : Set ZFSet.{u}) ×ˢ (y.1 : Set ZFSet.{u})) := by
    ext t
    change t ∈ ZFSet.prod x.1 y.1 ↔ _
    rw [mem_prod]
    exact ⟨by rintro ⟨a,w,b,v,rfl⟩; exact ⟨(a,b),⟨w,v⟩,rfl⟩,
      by rintro ⟨⟨a,b⟩,⟨w,v⟩,rfl⟩; exact ⟨a,w,b,v,rfl⟩⟩
  obtain ⟨i,u⟩ := sizeIn_iff.mp a
  obtain ⟨j,v⟩ := sizeIn_iff.mp b
  rw [sizeIn_iff,e,Set.ncard_image_of_injective _ h,Set.ncard_prod,u,v]
  exact ⟨(i.prod j).image _,rfl⟩

/-- Padding a family with a fixed set of l labels and projecting
a choice back to the original sets, all inside the model. -/
lemma project {l : ℕ} (h : ChoiceIn M (m*l)) : ChoiceIn M m := by
  intro I f t u
  let F (x : M) := box (f x) (num l)
  have k : Family I F := by
    apply family_of_defined
    refine Dfb.congr (p := fun v => ∃ a : M, ((v 0).1 ∈ I.1 ∧ f (v 0) = a) ∧ box a (num l) = v 1)
      ?_ ?_
    · exact .ex (.and (t.defined (.proj _) (.proj _)) (df_box _ (.proj _) (.proj _)))
    · intro v
      exact ⟨fun ⟨p,e⟩ => ⟨_,⟨p,rfl⟩,e⟩,by rintro ⟨_,⟨p,rfl⟩,e⟩; exact ⟨p,e⟩⟩
  obtain ⟨g,b,c⟩ := h I F k (fun x p => size_box (u x p) (card_num l))
  let R (x y : M) := ∃ z : M, (pr x (pr y z)).1 ∈ (obj b).1
  have d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1) := by
    unfold R; dfb [DfbF.const (Set.mem_univ _)]
  have unique (x : M) (p : x.1 ∈ I.1) : ∃! y, R x y := by
    obtain ⟨_,w,_,v,e⟩ := mem_prod.mp (show (g x).1 ∈ ZFSet.prod _ _ from c x p)
    have m : g x = pr (el w) (el v) := Subtype.ext e
    refine ⟨_,⟨_,b.application.mpr ⟨p,m⟩⟩,?_⟩
    rintro y ⟨z,l⟩
    exact (pr_inj.mp ((b.application.mp l).2.symm.trans m)).1
  obtain ⟨G,j,r⟩ := choose_defined d unique
  refine ⟨G,j,fun x p => ?_⟩
  obtain ⟨z,v⟩ := r x p
  have w : (g x).1 ∈ ZFSet.prod (f x).1 (num l : M).1 := c x p
  rw [(b.application.mp v).2] at w
  exact (pair_mem_prod.mp w).1

end Choice

namespace Families
open Choice

/-! Graphs with the actual domain as their index type. This formulation
makes no reference to a coding of finite cardinalities in the model. -/

def graph {I : ZFSet.{u}} (f : I → ZFSet.{u}) := ZFSet.range fun i : I => pair i.1 (f i)

def Choices (D : ZFSet.{u}) (m : ℕ) :=
  ∀ (I : ZFSet.{u}), I ∈ D → ∀ f : I → ZFSet.{u}, graph f ∈ D →
    (∀ i, (f i : Set ZFSet.{u}).Finite ∧ (f i : Set ZFSet.{u}).ncard = m) →
      ∃ g : I → ZFSet.{u}, graph g ∈ D ∧ ∀ i, g i ∈ f i

variable {I : M} {f : I.1 → ZFSet.{u}}

def withinIndex {I : M} (i : I.1) : M := el i.property

lemma present (h : graph f ∈ M) : ∃ F : M → M, Family I F ∧
    ∀ i : I.1, (F (withinIndex (I := I) i)).1 = f i := by
  let G : M := ⟨_,h⟩
  let R (x y : M) := (pr x y).1 ∈ G.1
  have E (i : I.1) {y : ZFSet.{u}} : pair i.1 y ∈ graph f ↔ f i = y := by
    rw [graph,mem_range]
    exact ⟨by
      rintro ⟨j,h⟩
      obtain ⟨k,s⟩ := pair_inj.mp h
      rwa [← (Subtype.ext k : j = i)],by rintro rfl; exact ⟨i,rfl⟩⟩
  have V (i : I.1) : f i ∈ M := (comp_mem (z := G) ((E i).mpr rfl)).2
  obtain ⟨F,u,v⟩ := choose_defined (I := I) (R := R)
    (by unfold R; dfb [DfbF.const (Set.mem_univ _)]) (by
      intro x m
      let i : I.1 := ⟨x.1,m⟩
      exact ⟨⟨_,V i⟩,(E i).mpr rfl,fun _ e => Subtype.ext ((E i).mp e).symm⟩)
  exact ⟨F,u,fun i => ((E i).mp (v (withinIndex (I := I) i) i.property)).symm⟩

lemma as_graph {F : M → M} (t : Family I F) :
    graph (fun i : I.1 => (F (withinIndex (I := I) i)).1) ∈ M := by
  have h : graph (fun i : I.1 => (F (withinIndex (I := I) i)).1) = (obj t).1 := by
    apply ZFSet.ext; intro z
    rw [graph,mem_range,val_obj]
    exact ⟨by
      rintro ⟨i,rfl⟩
      exact ⟨_,⟨withinIndex (I := I) i,i.property,rfl⟩,rfl⟩,by
      rintro ⟨_,⟨x,m,rfl⟩,rfl⟩; exact ⟨⟨x.1,m⟩,rfl⟩⟩
  rw [h]; exact (obj t).2

theorem choices_iff (m : ℕ) : Choices M m ↔ ChoiceIn M m := by
  constructor
  · intro j I F h v
    obtain ⟨g,i,t⟩ := j _ I.2 _ (as_graph h) (fun i =>
      sizeIn_iff.mp (v (withinIndex (I := I) i) i.2))
    obtain ⟨G,u,o⟩ := present (I := I) i
    refine ⟨G,u,fun x k => ?_⟩
    exact (o ⟨x.1,k⟩).symm ▸ t ⟨x.1,k⟩
  · intro j I v f h t
    let A : M := ⟨I,v⟩
    obtain ⟨F,i,w⟩ := present (I := A) h
    obtain ⟨G,u,o⟩ := j A F i (by
      intro x s
      let y : A.1 := ⟨x.1,s⟩
      apply sizeIn_iff.mpr
      have e : (F x).1 = f y := w y
      rw [e]; exact t y)
    exact ⟨_,as_graph u,fun y => (w y) ▸ o (withinIndex (I := A) y) y.2⟩

end Families

/-! ## Affine coordinates and finite first-order formulas -/

namespace Coordinates

/-- Affine coordinates after choosing a temporary origin. A displacement
can have many ordinal labels, each label gives only one displacement. -/
structure Frame (r : ℕ) (O : α → Prop) (D : α → α → β → Prop) (W : Type) [AddCommGroup W] where
  finite : Finite W
  exponent : ∀ v : W, r • v = 0
  atPoint : W → α
  inj : Function.Injective atPoint
  covers : ∀ a, O a ↔ ∃ v, atPoint v = a
  code : W → β → Prop
  allCodes : ∀ v, ∃ l, code v l
  single : ∀ v w l, code v l → code w l → v = w
  step : ∀ v w l, D (atPoint v) (atPoint w) l ↔ code (w-v) l

def Affine (r : ℕ) (O : α → Prop) (D : α → α → β → Prop) :=
  ∃ (W : Type) (_ : AddCommGroup W), Nonempty (Frame r O D W)

variable {r : ℕ} {O : α → Prop} {D : α → α → β → Prop} {V : Type} [AddCommGroup V]

/-- Divide out the turns with no effect. Equality of two outputs is
unchanged when one adds the same vector to both inputs. -/
lemma quotient_space (f : V → α) (c : V → β → Prop)
    (ex : ∀ v : V, r • v = 0)
    (finite : Set.Finite {a | O a}) (cover : ∀ a, O a ↔ ∃ v, f v = a)
    (stable : ∀ v w t, f v = f w → f (v+t) = f (w+t))
    (all : ∀ v, ∃ l, c v l) (single : ∀ v w l, c v l → c w l → v = w)
    (step : ∀ v w l, D (f v) (f w) l ↔ ∃ t, c t l ∧ f (v+t) = f w) :
    Affine r O D := by
  let U : AddSubgroup V :=
    { carrier := {t | f t = f 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b h k
        exact (stable _ _ b h).trans (by rw [zero_add]; exact k)
      neg_mem' := by
        intro a h
        have t := stable _ _ (-a) h
        rw [add_neg_cancel,zero_add] at t
        exact t.symm }
  let P := QuotientAddGroup.mk' U
  have E {a b} : P a = P b ↔ f a = f b := by
    refine QuotientAddGroup.eq_iff_sub_mem.trans ?_
    change f (a-b) = f 0 ↔ _
    exact ⟨fun h => by simpa only [sub_add_cancel,zero_add] using stable _ _ b h,
      fun h => by simpa only [sub_eq_add_neg,add_neg_cancel] using stable _ _ (-b) h⟩
  choose s hs using (show Function.Surjective P from QuotientAddGroup.mk'_surjective U)
  let F (v : V ⧸ U) := f (s v)
  have J : Function.Injective F := by
    intro x y h
    exact (hs x).symm.trans ((E.mpr h).trans (hs y))
  have C (a) : O a ↔ ∃ v, F v = a := by
    rw [cover]
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨P t,E.mp (hs _)⟩,by rintro ⟨v,rfl⟩; exact ⟨s v,rfl⟩⟩
  have fi : Finite (V ⧸ U) := by
    let _ := Set.finite_coe_iff.mpr finite
    exact Finite.of_injective (fun v => (⟨F v,(C _).mpr ⟨v,rfl⟩⟩ : {a | O a}))
      (fun _ _ h => J (congrArg Subtype.val h))
  refine ⟨V ⧸ U,inferInstance,⟨⟨fi,?_,F,J,C,(fun w l => ∃ t, c t l ∧ P t = w),?_,?_,?_⟩⟩⟩
  · intro w
    calc
      r • w = P (r • s w) := by rw [map_nsmul,hs]
      _ = 0 := by rw [ex,map_zero]
  · intro v; obtain ⟨l,m⟩ := all (s v); exact ⟨l,s v,m,hs _⟩
  · rintro _ _ l ⟨t,h,rfl⟩ ⟨u,k,rfl⟩; rw [single t u l h k]
  · intro v w l
    unfold F; rw [step]
    refine exists_congr fun t => and_congr_right (fun _ => ?_)
    rw [← E,map_add,hs,hs]
    exact ⟨fun h => by rw [← h,add_sub_cancel_left],fun h => by rw [h,add_sub_cancel]⟩

end Coordinates

namespace Earlier

structure Strict (P : α → Prop) (lt : α → α → Prop) : Prop where
  irrefl : ∀ a, P a → ¬ lt a a
  trans : ∀ {a b c}, P a → P b → P c → lt a b → lt b c → lt a c
  total : ∀ {a b}, P a → P b → ¬lt a b → ¬lt b a → a = b

variable {P : α → Prop} {lt : α → α → Prop}

lemma Strict.minimal (k : Strict P lt) {s : Set α} (f : s.Finite) (w : s.Nonempty)
    (u : ∀ a ∈ s, P a) : ∃ a ∈ s, ∀ b ∈ s, ¬ lt b a := by
  induction s,f using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty w).elim
  | @insert a s _ _ ih =>
    have i := u a (.inl rfl)
    by_cases v : s.Nonempty
    · have h : ∀ b ∈ s, P b := fun _ m => u _ (.inr m)
      obtain ⟨b,t,m⟩ := ih v h
      by_cases z : lt a b
      · refine ⟨a,.inl rfl,?_⟩
        rintro c (rfl|l)
        · exact k.irrefl _ i
        · exact fun d => m c l (k.trans (h _ l) i (h _ t) d z)
      · refine ⟨b,.inr t,?_⟩
        rintro c (rfl|l)
        · exact z
        · exact m _ l
    · refine ⟨a,.inl rfl,?_⟩
      rintro c (rfl|l)
      · exact k.irrefl _ i
      · exact (v ⟨c,l⟩).elim

/-- At the first position of disagreement, membership takes priority. -/
def Before (lt : α → α → Prop) (s t : α → Prop) :=
  ∃ i, s i ∧ ¬ t i ∧ ∀ j, lt j i → (s j ↔ t j)

def Disagrees (s t : α → Prop) := {i | ¬ (s i ↔ t i)}

variable {s t v : α → Prop}

lemma before_irrefl (lt : α → α → Prop) (s : α → Prop) : ¬ Before lt s s := by
  rintro ⟨_,i,j,_⟩; exact j i

lemma before_trans (k : Strict P lt) (x : ∀ i, s i → P i) (y : ∀ i, t i → P i)
    (z : ∀ i, v i → P i) (a : Before lt s t) (b : Before lt t v) : Before lt s v := by
  obtain ⟨i,u,m,l⟩ := a
  obtain ⟨j,w,n,h⟩ := b
  have p := x _ u
  have q := y _ w
  by_cases e : lt i j
  · refine ⟨i,u,fun r => m ((h i e).mpr r),fun c d => (l c d).trans ?_⟩
    exact ⟨fun g => (h _ (k.trans (y _ g) p q d e)).mp g,
      fun g => (h _ (k.trans (z _ g) p q d e)).mpr g⟩
  have f : lt j i := by
    by_contra v; exact m ((k.total p q e v).symm ▸ w)
  refine ⟨j,(l _ f).mpr w,n,fun c d => Iff.trans ?_ (h c d)⟩
  exact ⟨fun g => (l _ (k.trans (x _ g) q p d f)).mp g,
    fun g => (l _ (k.trans (y _ g) q p d f)).mpr g⟩

lemma before_total (m : ¬Before lt s t) (n : ¬ Before lt t s)
    (k : (Disagrees s t).Nonempty → ∃ a ∈ Disagrees s t, ∀ b ∈ Disagrees s t, ¬ lt b a) :
    ∀ a, s a ↔ t a := by
  intro a
  by_contra h
  obtain ⟨b,v,w⟩ := k ⟨a,h⟩
  have j : ∀ c, lt c b → (s c ↔ t c) :=
    fun c e => by by_contra f; exact w c f e
  exact v ⟨fun t => by by_contra d; exact m ⟨b,t,d,j⟩,
    fun s => by by_contra d; exact n ⟨b,s,d,fun c h => (j c h).symm⟩⟩

/-- Strict lexicographic combination, allowing equal primary keys. -/
lemma combine {Q : β → Prop} {u : β → β → Prop} (k : Strict P lt) (l : Strict Q u) :
    Strict (fun a : α × β => P a.1 ∧ Q a.2) (fun a b =>
      lt a.1 b.1 ∨ (a.1 = b.1 ∧ u a.2 b.2)) where
  irrefl a i := by rintro (h|⟨_,h⟩); exact k.irrefl _ i.1 h; exact l.irrefl _ i.2 h
  trans := by
    intro a b c i j t
    rintro (h|⟨e,h⟩) (w|⟨v,w⟩)
    · exact .inl (k.trans i.1 j.1 t.1 h w)
    · exact .inl (v ▸ h)
    · exact .inl (e.symm ▸ w)
    · exact .inr ⟨e.trans v,l.trans i.2 j.2 t.2 h w⟩
  total := by
    intro a b i j h w
    have e := k.total i.1 j.1 (fun t => h (.inl t)) (fun t => w (.inl t))
    exact Prod.ext e (l.total i.2 j.2 (fun t => h (.inr ⟨e,t⟩)) (fun t => w (.inr ⟨e.symm,t⟩)))

end Earlier

namespace Quantifiers

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma finiteEx [Finite β] {P : (α → M) → β → Prop}
    (d : ∀ i, Dfb Set.univ fun v => P v i) : Dfb Set.univ fun v => ∃ i, P v i := by
  refine Dfb.congr (p := fun v => v ∈ ⋃ i, {w | P w i})
    (Set.definable_iUnion_of_finite d) fun v => ?_
  simp

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma finiteAll [Finite β] {P : (α → M) → β → Prop}
    (d : ∀ i, Dfb Set.univ fun v => P v i) : Dfb Set.univ fun v => ∀ i, P v i := by
  refine Dfb.congr (p := fun v => v ∈ ⋂ i, {w | P w i})
    (Set.definable_iInter_of_finite d) fun v => ?_
  simp

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma tupleEx [Finite β] {P : (α → M) → (β → M) → Prop}
    (d : Dfb Set.univ fun v : α ⊕ β → M =>
      P (fun i => v (.inl i)) (fun j => v (.inr j))) :
    Dfb Set.univ fun v => ∃ a : β → M, P v a :=
  Set.Definable.exists_of_finite d

lemma dfSize {x : (α → M) → M} (h : DfbF Set.univ x) (n : ℕ) :
    Dfb Set.univ fun w => SizeIn (x w) (num n) :=
  dfb_SizeIn h (.const (Set.mem_univ _))

def Eligible (r m : ℕ) (Q : M) := ∃ i : Fin (m+1), (¬ r ∣ i.val) ∧ SizeIn Q (num i.val)

lemma dfElig (r m : ℕ) {x : (α → M) → M} (h : DfbF Set.univ x) :
    Dfb Set.univ fun w => Eligible r m (x w) := by
  unfold Eligible; apply finiteEx
  exact fun _ => .and (.const _) (dfSize h _)

lemma eligible {r m : ℕ} {Q : M} : Eligible r m Q ↔
    (Q.1 : Set ZFSet.{u}).Finite ∧ (Q.1 : Set ZFSet.{u}).ncard ≤ m ∧ ¬ r ∣ (Q.1 : Set ZFSet.{u}).ncard := by
  constructor
  · rintro ⟨i,u,v⟩
    obtain ⟨f,e⟩ := sizeIn_iff.mp v
    exact ⟨f,e.symm ▸ Nat.le_of_lt_succ i.2,e.symm ▸ u⟩
  · rintro ⟨f,u,v⟩
    exact ⟨⟨_,Nat.lt_succ_of_le u⟩,v,sizeIn_iff.mpr ⟨f,rfl⟩⟩

omit [M ⊨ Theory.zf] in
lemma finite_inside {x : M} (h : (x.1 : Set ZFSet.{u}).Finite) :
    (setOfM x).Finite ∧ (setOfM x).ncard = (x.1 : Set ZFSet.{u}).ncard := by
  have e : Subtype.val '' setOfM x = (x.1 : Set ZFSet.{u}) := by
    ext z
    constructor
    · rintro ⟨a,m,rfl⟩; exact m
    · intro m; exact ⟨el m,m,rfl⟩
  exact ⟨h.preimage Subtype.val_injective.injOn,
    (Set.ncard_image_of_injective (setOfM x) Subtype.val_injective).symm.trans (congrArg Set.ncard e)⟩

end Quantifiers

end Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
