import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Sound

/-! Completeness by induction on the actual first-order formula. The
    bound variables travel in Fin.snoc order, with the newest on top. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Complete
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

variable {A E U R X : ZFSet.{u}} (s : Selectors A E U) {α : Type*}

def assign (v : α → U) (e : E) (i : α) := s.read (v i) e

lemma liftVars (v : α → U) : ∃ w : α → U, ∀ (x : A) (e : E),
    assign s w (s.push x e) = assign s v e := by
  choose g hg sh using fun i => s.2.2.2.2.2.1 _ (v i).property
  exact ⟨fun i => ⟨g i,hg i⟩,fun x e => funext fun i =>
    s.tail (f := v i) (g := ⟨g i,hg i⟩) (sh i) x e⟩

lemma headVar : ∃ h : U, ∀ (x : A) (e : E), s.read h (s.push x e) = x := by
  obtain ⟨h,hh,k⟩ := s.2.2.2.1
  exact ⟨⟨h,hh⟩,s.top k⟩

lemma constVar (x : A) : ∃ f : U, ∀ e : E, s.read f e = x := by
  obtain ⟨f,hf,k⟩ := s.2.2.2.2.1 _ x.property
  exact ⟨⟨f,hf⟩,fun e => ((s.spec _ e x).mp (k _ e.property)).symm⟩

lemma term {n : ℕ} (a : Language.set.Term (α ⊕ Fin n)) (v : α → U) (w : Fin n → U) (e : E) :
    a.realize (Sum.elim (assign s v e) (assign s w e)) =
      s.read (a.realize (Sum.elim v w)) e := by
  cases a with
  | var i => cases i <;> rfl
  | func f => cases f

lemma rows (c : Closed A E U R) {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → U) (w : Fin n → U) :
    ∃ r ∈ R, ∀ e : E, e.val ∈ r ↔ φ.Realize (assign s v e) (assign s w e) := by
  induction φ generalizing v with
  | falsum =>
    obtain ⟨r,hr,b⟩ := c.1
    exact ⟨r,hr,fun e => iff_false_intro (b _ e.property)⟩
  | equal a b =>
    let f := a.realize (Sum.elim v w)
    let g := b.realize (Sum.elim v w)
    obtain ⟨r,hr,k⟩ := c.2.1 _ f.property _ g.property
    refine ⟨r,hr,fun e => ?_⟩
    rw [BoundedFormula.Realize, term s, term s, Subtype.ext_iff]
    exact k _ e.property _ (s.read f e).property _ (s.read g e).property
      (s.value f e) (s.value g e)
  | rel rel ts =>
    cases rel
    let f := (ts 0).realize (Sum.elim v w)
    let g := (ts 1).realize (Sum.elim v w)
    obtain ⟨r,hr,k⟩ := c.2.2.1 _ f.property _ g.property
    refine ⟨r,hr,fun e => ?_⟩
    change e.val ∈ r ↔ ((ts 0).realize (Sum.elim (assign s v e) (assign s w e))).val ∈
      ((ts 1).realize (Sum.elim (assign s v e) (assign s w e))).val
    rw [term s, term s]
    exact k _ e.property _ (s.read f e).property _ (s.read g e).property
      (s.value f e) (s.value g e)
  | imp φ ψ ih jh =>
    obtain ⟨p,hp,a⟩ := ih v w
    obtain ⟨q,hq,b⟩ := jh v w
    obtain ⟨r,hr,k⟩ := c.2.2.2.1 _ hp _ hq
    refine ⟨r,hr,fun e => ?_⟩
    rw [k _ e.property, a, b]
    rfl
  | @all n φ ih =>
    obtain ⟨v',hv⟩ := liftVars s v
    obtain ⟨w',hw⟩ := liftVars s w
    obtain ⟨f,hf⟩ := headVar s
    obtain ⟨p,hp,a⟩ := ih v' (Fin.snoc w' f)
    obtain ⟨r,hr,k⟩ := c.2.2.2.2 _ hp
    refine ⟨r,hr,fun e => ?_⟩
    rw [s.all_rule k, BoundedFormula.realize_all]
    refine forall_congr' fun x => ?_
    have eq : assign s (Fin.snoc w' f) (s.push x e) =
        Fin.snoc (assign s w e) x := by
      have h := Fin.comp_snoc (fun g => s.read g (s.push x e)) w' f
      change assign s _ _ = Fin.snoc (assign s w' (s.push x e)) (s.read f _) at h
      rwa [hw,hf] at h
    rw [a, hv, eq]

include s in
lemma allDefs (c : Closed A E U R) (y : Levels.Def A) (e : E) :
    ∃ r ∈ R, Section A e.val r y.val := by
  obtain ⟨n,φ,p,hp⟩ := Levels.realizes A y
  choose v hv using fun i => constVar s (p i)
  obtain ⟨f,hf⟩ := headVar s
  let V := Sum.elim v (fun _ : Fin 1 => f)
  obtain ⟨r,hr,k⟩ := rows s c φ V Fin.elim0
  refine ⟨r,hr,(Levels.mem_Def.mp y.property).1,fun x hx => ?_⟩
  let a : A := ⟨x,hx⟩
  change a.val ∈ y.val ↔ (s.push a e).val ∈ r
  have eq : assign s V (s.push a e) = Sum.elim p (fun _ => a) := by
    funext j
    rcases j with i|i
    · exact hv i _
    · exact hf a e
  rw [← hp, Levels.eval_mem,k,eq, Formula.boundedFormula_realize_eq_realize]

theorem correct {B : ZFSet.{u}} (h : Table X A B) : B = Levels.Def A := by
  rcases h with ⟨z,k,h⟩|⟨E,_,U,_,R,_,H,_,Q,_,s,c,t,b⟩
  · have all (y : ZFSet.{u}) (d : y ∈ Levels.Def A) : y = A :=
      ZFSet.ext fun x => ⟨fun m => (Levels.mem_Def.mp d).1 m, fun m => (z x m rfl).elim⟩
    have d : A ∈ Levels.Def A := by
      rw [← defs_eq, Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.mem_defs]
      exact Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.whole _
    exact ZFSet.ext fun y => ⟨fun m => (h _ m).symm ▸ d,fun m => (all _ m).symm ▸ k⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨e,he,r,hr,sec⟩ := b.2 _ hy
      exact Sound.section_def s t (e := ⟨e,he⟩) hr sec
    · intro hy
      obtain ⟨e,he,_⟩ := s.1
      obtain ⟨r,hr,d⟩ := allDefs s c ⟨y,hy⟩ ⟨e,he⟩
      obtain ⟨z,hz,k⟩ := b.1 _ he _ hr
      have eq : z = y := ZFSet.ext fun a =>
        ⟨fun m => (d.2 _ (k.1 _ m)).mpr ((k.2 _ (k.1 _ m)).mp m),
         fun m => (k.2 _ (d.1 _ m)).mpr ((d.2 _ (d.1 _ m)).mp m)⟩
      exact eq ▸ hz

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Complete

