import Arche.Lessons.Astra.LogicSymmetricChoice1.Collection

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Graphs
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Cardinals Extension CohenOrder
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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
  rw [ren,dif_pos h]
  exact (existence g h).choose_spec

lemma lookup (h : nm B a) : Rel B (B.tag g) a b ↔ ren B g a = b :=
  ⟨unique (spec _ h),fun e => e ▸ spec _ h⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Graphs
