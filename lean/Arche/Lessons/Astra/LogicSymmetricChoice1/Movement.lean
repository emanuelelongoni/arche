import Arche.Lessons.Astra.LogicSymmetricChoice1.Extend
import Arche.Lessons.Astra.LogicSymmetricChoice1.Build
import Arche.Lessons.Astra.LogicSymmetricChoice1.Semantic

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Movement
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition Extend Graphs Action Support Hereditary Collection Filters Semantic Build 

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]


abbrev InG (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r]
    (G : ZFSet.{u}) := Generic (P M r) (L M r) G

def Seen (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (G : ZFSet.{u})
    (i : Ball r) (n : ℕ) (d : Bit) := ∃ p : M, p.1 ∈ G ∧ At p i n d

def Fits (G : ZFSet.{u}) (p : M) (E : Set (Ball r)) :=
  ∀ i ∈ E, ∀ n d, At p i n d → Seen M G i n d

omit [GroundAC M] in
lemma fits (h : p.1 ∈ G) (E : Set (Ball r)) : Fits G p E :=
  fun _ _ _ _ u => ⟨p,h,u⟩

omit [GroundAC M] in
lemma visible (hG : InG M r G) (i : Seen M G j n d) (k : Seen M G j n e) : d = e := by
  obtain ⟨p,s,u⟩ := i
  obtain ⟨q,t,v⟩ := k
  obtain ⟨w,m,a,b⟩ := hG.directed _ _ s t
  exact single (r := r) (p := w) (hG.subset m) j n d e ((below.mp a).2.2 u) ((below.mp b).2.2 v)

omit [GroundAC M] in
lemma gather (hG : InG M r G) {s : Set (Cell r)} (t : s.Finite)
    (h : ∀ z ∈ s, Seen M G z.1 z.2.1 z.2.2) : ∃ q : M, q.1 ∈ G ∧ s ⊆ entries r q := by
  induction s,t using Set.Finite.induction_on with
  | empty => obtain ⟨p,m⟩ := hG.nonempty; exact ⟨p,m,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨x,m,v⟩ := h a (.inl rfl)
    obtain ⟨y,n,f⟩ := ih (fun z k => h z (.inr k))
    obtain ⟨q,i,u,w⟩ := hG.directed _ _ m n
    exact ⟨q,i,Set.insert_subset ((below.mp u).2.2 v) (f.trans (below.mp w).2.2)⟩

omit [GroundAC M] in
lemma in_filter (hG : InG M r G) (m : Good r p) :
    p.1 ∈ G ↔ Fits G p (Set.univ : Set (Ball r)) := by
  refine ⟨fun h => fits h _,fun h => ?_⟩
  obtain ⟨q,t,v⟩ := gather hG (fin_entries m) (fun z u => h z.1 trivial _ _ u)
  exact hG.up _ _ t (below.mpr ⟨hG.subset t,m,v⟩)

omit [GroundAC M] in
lemma merge (s : Good r p) (t : Good r q)
    (h : ∀ i : Ball r, ∀ n d e, At p i n d → At q i n e → d = e) :
    ∃ a : M, Below r a p ∧ Below r a q := by
  obtain ⟨a,m,v⟩ := of_cells (M := M) ((fin_entries s).union (fin_entries t)) (by
    rintro i n d e (u|u) (v|v)
    · exact single s _ _ _ _ u v
    · exact h i n d e u v
    · exact (h i n _ _ v u).symm
    · exact single t _ _ _ _ u v)
  exact ⟨a,below.mpr ⟨m,s,by rw [v]; exact Set.subset_union_left⟩,
    below.mpr ⟨m,t,by rw [v]; exact Set.subset_union_right⟩⟩

lemma df_move_set (m : Good r p) (f : E.Finite) :
    Dfb Set.univ fun v : Fin 1 → M => ∃ g : Gr M r, Pure g ∧
      Fix (sys M r) g E ∧ Below r (v 0) (push g p) := by
  obtain ⟨x,_,e⟩ := code (sys M r) f
  refine Dfb.congr (p := fun v => ∃ t q : M, t ∈ Set.range (tag (M := M) (r := r)) ∧
    PureD r t ∧ FixD (sys M r) t x ∧ Carries r t p q ∧ Below r (v 0) q) ?_ ?_
  · unfold Below
    dfb [dfb_mem (small_group M r) ?_,dfPure r ?_,dfFix (sys M r) ?_ ?_,dfCarries r ?_ ?_ ?_,dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_,DfbF.const (Set.mem_univ _)]
  · intro v
    constructor
    · rintro ⟨g,b,c,d⟩
      exact ⟨_,_,⟨g,rfl⟩,pureD.mpr b,fixing.mpr (by rw [e]; exact c),(carried g).mpr ⟨m,rfl⟩,d⟩
    · rintro ⟨_,_,⟨g,rfl⟩,b,c,d,t⟩
      obtain ⟨_,rfl⟩ := (carried g).mp d
      have h := (fixing (B := sys M r) (g := g)).mp c
      rw [e] at h
      exact ⟨g,pureD.mp b,h,t⟩

/-- If the visible cells of p on E are right, move all other
coordinates within their bags until all cells are right. -/
lemma move (hG : InG M r G) (m : Good r p) (f : E.Finite) (t : Fits G p E) :
    ∃ g : Gr M r, Pure g ∧ Fix (sys M r) g E ∧ (push g p).1 ∈ G := by
  obtain ⟨q,v,w⟩ := gather hG ((fin_entries m).subset (Set.sep_subset (entries r p)
    (fun z => z.1 ∈ E))) (fun z u => t z.1 u.2 _ _ u.1)
  let R (s : M) := ∃ g : Gr M r, Pure g ∧ Fix (sys M r) g E ∧ Below r s (push g p)
  have D : DenseBelow (P M r) (L M r) R q := by
    intro b l
    obtain ⟨u,_,j⟩ := below.mp l
    obtain ⟨g,i,o,k⟩ := fresh (M := M) f (active_fin u) _ (active_fin m)
    have h : ∀ a : Ball r, ∀ n d e, At (push g p) a n d → At b a n e → d = e := by
      intro a n d e y z
      obtain ⟨a,rfl⟩ := (act g).surjective a
      have r' := (push_at g m).mp y
      have va : a ∈ E := by
        by_contra l'
        exact k a (active r') l' (active z)
      rw [o a va] at z
      exact single u _ _ _ _ (j (w (show (a,n,d) ∈ _ from ⟨r',va⟩))) z
    obtain ⟨s,w',l'⟩ := merge (push_good g m) u h
    exact ⟨s,l',g,i,o,w'⟩
  obtain ⟨s,j,g,t,k,l⟩ := hG.meets_below (CohenOrder.ground (base M r).2)
    (F := R) (df_move_set m f) v D
  exact ⟨g,t,k,hG.up _ _ j l⟩

lemma move_after (hG : InG M r G) (m : Good r p) (f : E.Finite) (g : Gr M r)
    (t : ∀ i ∈ E, ∀ n d, At p i n d → Seen M G (act g i) n d) :
    ∃ h : Gr M r, turn h = turn g ∧ (∀ i ∈ E, act h i = act g i) ∧ (push h p).1 ∈ G := by
  obtain ⟨k,b,c,d⟩ := move hG (push_good g m) (f.image (act g)) (by
    rintro _ ⟨i,u,rfl⟩ n d v
    exact t i u _ _ ((push_at g m).mp v))
  exact ⟨k*g,by rw [turn_mul,show turn k = 0 from b,zero_add],
    fun i u => c _ ⟨i,u,rfl⟩,by rwa [push_mul k g m]⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Movement
