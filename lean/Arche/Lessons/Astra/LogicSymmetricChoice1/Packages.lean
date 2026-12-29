import Arche.Lessons.Astra.LogicSymmetricChoice1.Build

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Packages
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Hereditary Collection Filters Build

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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

end Arche.Lessons.Astra.LogicSymmetricChoice1.Packages
