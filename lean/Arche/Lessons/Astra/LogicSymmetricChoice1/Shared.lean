import Arche.Lessons.ModelsOfSetTheory.CohenOrder
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Support.Basic
import Mathlib.Data.Finset.Card

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Cardinals Extension CohenOrder

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}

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

end Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
