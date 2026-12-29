import Arche.Lessons.Astra.LogicSymmetricChoice1.Action

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Support
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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

end Arche.Lessons.Astra.LogicSymmetricChoice1.Support
