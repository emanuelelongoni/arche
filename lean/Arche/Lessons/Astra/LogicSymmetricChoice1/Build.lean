import Arche.Lessons.Astra.LogicSymmetricChoice1.Filters

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Build
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Hereditary Collection Filters

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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

end Arche.Lessons.Astra.LogicSymmetricChoice1.Build
