import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Complete
import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Stacks

/-! Construction of an actual table in the ambient set universe.
Only the existence argument uses the inductive predicate Derivation.
Inspection inside an arbitrary transitive set uses Grounded instead. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Rows
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
universe u

variable (A E U : ZFSet.{u})

def heights : ZFSet.{u} := Ordinal.omega0.toZFSet

lemma zero : ∅ ∈ heights.{u} := by
  simpa [heights] using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.{u})

lemma larger {i j : ZFSet.{u}} (hi : i ∈ heights) (hj : j ∈ heights) :
    ∃ t ∈ heights, i ∈ t ∧ j ∈ t := by
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  have k := Ordinal.isSuccLimit_omega0.succ_lt (max_lt ha hb)
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr k,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left a b).trans_lt (Order.lt_succ _)),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right a b).trans_lt (Order.lt_succ _))⟩

/-- A truth set has a finite derivation. Each edge points to a smaller tag. -/
inductive Derivation : ZFSet.{u} → ZFSet.{u} → Prop
  | bot {r} : BotRow E r → Derivation ∅ r
  | atomic {r f g} : f ∈ U → g ∈ U → (EqRow A E f g r ∨ MemRow A E f g r) →
      Derivation ∅ r
  | imp {r p q i j t} : i ∈ heights → j ∈ heights → i ∈ t → j ∈ t →
      p ⊆ E → q ⊆ E → Derivation i p → Derivation j q → ImpRow E p q r →
      Derivation t r
  | all {r p i t} : i ∈ heights → i ∈ t → p ⊆ E → Derivation i p →
      AllRow A E p r → Derivation t r

def rows := E.powerset.sep (fun r => ∃ t ∈ heights, Derivation A E U t r)
def tags := pairSep (Derivation A E U) heights (rows A E U)

variable {A E U} {p q r t i j : ZFSet.{u}}

lemma row : r ∈ rows A E U ↔ r ⊆ E ∧ ∃ t ∈ heights, Derivation A E U t r := by
  rw [rows,mem_sep,mem_powerset]

lemma tag : pair t r ∈ tags A E U ↔
    t ∈ heights ∧ r ∈ rows A E U ∧ Derivation A E U t r := by
  simp [tags,mem_pairSep,pair_inj,and_assoc]

lemma child (hi : i ∈ heights) (lt : i ∈ t) (sp : p ⊆ E) (d : Derivation A E U i p) :
    p ∈ rows A E U ∧ Earlier heights (tags A E U) t p := by
  have k : p ∈ rows A E U := row.mpr ⟨sp,i,hi,d⟩
  exact ⟨k,i,hi,lt,tag.mpr ⟨hi,k,d⟩⟩

theorem grounded : Grounded A E U (rows A E U) heights (tags A E U) := by
  constructor
  · intro r hr
    obtain ⟨t,ht,d⟩ := (row.mp hr).2
    exact ⟨_,ht,tag.mpr ⟨ht,hr,d⟩⟩
  · intro r _ t _ k
    cases (tag.mp k).2.2 with
    | bot b => exact .inl b
    | atomic f g a => exact .inr (.inl ⟨_,f,_,g,a⟩)
    | imp hi hj a b sp sq dp dq imp =>
      obtain ⟨p,hp⟩ := child hi a sp dp
      obtain ⟨q,hq⟩ := child hj b sq dq
      exact .inr (.inr (.inl ⟨_,p,_,q,hp,hq,imp⟩))
    | all hi a sp dp all =>
      obtain ⟨p,hp⟩ := child hi a sp dp
      exact .inr (.inr (.inr ⟨_,p,hp,all⟩))

lemma filter (E : ZFSet.{u}) (P : E → Prop) :
    ∃ r : ZFSet.{u}, r ⊆ E ∧ ∀ e : E, e.val ∈ r ↔ P e := by
  refine ⟨E.sep (fun x => ∃ h : x ∈ E, P ⟨x,h⟩), fun _ h => (mem_sep.mp h).1,
    fun e => ?_⟩
  rw [mem_sep]
  exact ⟨fun ⟨_,_,p⟩ => p, fun p => ⟨e.property,e.property,p⟩⟩

theorem closed (s : Selectors A E U) : Closed A E U (rows A E U) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have b : BotRow E ∅ := fun e _ => notMem_empty e
    exact ⟨_,row.mpr ⟨fun _ h => (notMem_empty _ h).elim,_,zero,.bot b⟩,b⟩
  · intro f hf g hg
    let F : U := ⟨f,hf⟩
    let G : U := ⟨g,hg⟩
    obtain ⟨r,sr,k⟩ := filter E (fun e => s.read F e = s.read G e)
    have h : EqRow A E f g r := by
      intro e he a ha b hb u v
      let z : E := ⟨e,he⟩
      have l := (s.spec F z ⟨a,ha⟩).mp u
      have m := (s.spec G z ⟨b,hb⟩).mp v
      simpa only [← l,← m, Subtype.ext_iff] using k z
    exact ⟨r,row.mpr ⟨sr,_,zero,.atomic hf hg (.inl h)⟩,h⟩
  · intro f hf g hg
    let F : U := ⟨f,hf⟩
    let G : U := ⟨g,hg⟩
    obtain ⟨r,sr,k⟩ := filter E (fun e => (s.read F e).val ∈ (s.read G e).val)
    have h : MemRow A E f g r := by
      intro e he a ha b hb u v
      let z : E := ⟨e,he⟩
      have l := (s.spec F z ⟨a,ha⟩).mp u
      have m := (s.spec G z ⟨b,hb⟩).mp v
      simpa only [← l,← m] using k z
    exact ⟨r,row.mpr ⟨sr,_,zero,.atomic hf hg (.inr h)⟩,h⟩
  · intro p hp q hq
    obtain ⟨sp,i,hi,dp⟩ := row.mp hp
    obtain ⟨sq,j,hj,dq⟩ := row.mp hq
    obtain ⟨t,ht,a,b⟩ := larger hi hj
    obtain ⟨r,sr,k⟩ := filter E (fun e => e.val ∈ p → e.val ∈ q)
    have h : ImpRow E p q r := fun e he => k ⟨e,he⟩
    exact ⟨r,row.mpr ⟨sr,t,ht,.imp hi hj a b sp sq dp dq h⟩,h⟩
  · intro p hp
    obtain ⟨sp,i,hi,dp⟩ := row.mp hp
    obtain ⟨t,ht,a,_⟩ := larger hi hi
    obtain ⟨r,sr,k⟩ := filter E (fun e => ∀ x ∈ A, pair x e.val ∈ p)
    have h : AllRow A E p r := fun e he => k ⟨e,he⟩
    exact ⟨r,row.mpr ⟨sr,t,ht,.all hi a sp dp h⟩,h⟩

lemma sections (s : Selectors A E U) : Sections A E (rows A E U) (Levels.Def A) := by
  constructor
  · intro e he r hr
    let y := A.sep (fun x => pair x e ∈ r)
    have h : Section A e r y := by
      exact ⟨fun _ m => (mem_sep.mp m).1,fun x hx =>
        mem_sep.trans (and_iff_right hx)⟩
    exact ⟨y,Sound.section_def s grounded (e := ⟨e,he⟩) hr h,h⟩
  · intro y hy
    obtain ⟨e,he,_⟩ := s.1
    exact ⟨e,he,Complete.allDefs s (closed s) ⟨y,hy⟩ ⟨e,he⟩⟩

theorem exists_table (A : ZFSet.{u}) : ∃ X, Table X A (Levels.Def A) := by
  by_cases k : ∃ x, x ∈ A
  · obtain ⟨a,ha⟩ := k
    let E := Stacks.envs A
    let U := Stacks.vars (⟨a,ha⟩ : A)
    let R := rows A E U
    let Q := tags A E U
    have s : Selectors A E U := Stacks.selectors ⟨a,ha⟩
    refine ⟨{E,U,R,heights,Q},.inr ⟨E,?_,U,?_,R,?_,heights,?_,Q,?_,
      s,closed s,grounded,sections s⟩⟩ <;> simp
  · refine ⟨∅,.inl ⟨fun x hx => (k ⟨x,hx⟩).elim,?_,fun y hy => ?_⟩⟩
    · rw [← defs_eq,Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.mem_defs]
      exact Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.whole _
    · exact ZFSet.ext fun x => ⟨fun h => (Levels.mem_Def.mp hy).1 h,
        fun h => (k ⟨x,h⟩).elim⟩

lemma enlarge {X Y B : ZFSet.{u}} (h : Table X A B) (sub : X ⊆ Y) : Table Y A B := by
  rcases h with z|⟨E,e,U,f,R,r,H,i,Q,q,k⟩
  · exact .inl z
  exact .inr ⟨E,sub e,U,sub f,R,sub r,H,sub i,Q,sub q,k⟩

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Rows


