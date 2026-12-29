import Arche.Lessons.Astra.LogicSymmetricChoice1.Filters

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Semantic
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Hereditary Collection Filters

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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

end Arche.Lessons.Astra.LogicSymmetricChoice1.Semantic
