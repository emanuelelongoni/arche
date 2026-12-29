import Arche.Lessons.Astra.LogicSymmetricChoice1.Build
import Arche.Lessons.Astra.LogicSymmetricChoice1.Realization

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.ZF
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Hereditary Collection Filters Semantic Realization Build

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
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

end Arche.Lessons.Astra.LogicSymmetricChoice1.ZF
