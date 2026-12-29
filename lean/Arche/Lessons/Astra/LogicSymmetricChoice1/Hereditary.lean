import Arche.Lessons.Astra.LogicSymmetricChoice1.Support

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Hereditary
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Collection

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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

end Arche.Lessons.Astra.LogicSymmetricChoice1.Hereditary
