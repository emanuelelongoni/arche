import Arche.Lessons.Astra.LogicSymmetricChoice1.Movement

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Rows
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition Extend Graphs Action Support Hereditary Collection Filters Semantic Build Movement

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]


omit [GroundAC M] in
lemma add_entry (m : Good r p) (i : Ball r) (n : ℕ) (d : Bit)
    (u : ∀ b, ¬ At p i n b) :
    ∃ q : M, Below r q p ∧ entries r q = insert (i,n,d) (entries r p) := by
  obtain ⟨q,t,v⟩ := of_cells (M := M) ((fin_entries m).insert (i,n,d)) (by
    rintro j k a b (h|h) (l|l)
    · exact congrArg (fun z : Cell r => z.2.2) (h.trans l.symm)
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      exact (u b l).elim
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj l |>.imp_right Prod.mk.inj
      exact (u a h).elim
    · exact single m _ _ _ _ h l)
  exact ⟨q,below.mpr ⟨t,m,by rw [v]; exact Set.subset_insert _ _⟩,v⟩

omit [GroundAC M] in
lemma total (hG : InG M r G) (i : Ball r) (n : ℕ) : ∃ d, Seen M G i n d := by
  obtain ⟨a,m⟩ := hG.nonempty
  let R (p : M) := At p i n 0 ∨ At p i n 1
  have d : Dfb Set.univ fun v : Fin 1 → M => R (v 0) := by
    exact .or (.mem (.const (Set.mem_univ _)) (.proj _)) (.mem (.const (Set.mem_univ _)) (.proj _))
  have hg := CohenOrder.ground (base M r).2
  obtain ⟨p,hp,u|u⟩ := hG.meets_below hg (F := R) d m (by
    intro p l
    by_cases v : ∃ b, At p i n b
    · obtain ⟨b,t⟩ := v
      refine ⟨p,hg.le_refl l.1,?_⟩
      fin_cases b; exact .inl t; exact .inr t
    · obtain ⟨q,o,k⟩ := add_entry (r := r) (p := p) l.1 i n 0 (not_exists.mp v)
      exact ⟨q,o,.inl (by unfold At; rw [k]; exact .inl rfl)⟩)
  · exact ⟨0,p,hp,u⟩
  · exact ⟨1,p,hp,u⟩

omit [GroundAC M] in
lemma apart (hG : InG M r G) (v : i ≠ j) :
    ∃ p : M, p.1 ∈ G ∧ ∃ n, At p i n 0 ∧ At p j n 1 := by
  obtain ⟨a,m⟩ := hG.nonempty
  let R (p : M) := ∃ n : ℕ, At p i n 0 ∧ At p j n 1
  have d : Dfb Set.univ fun w : Fin 1 → M => R (w 0) := by
    refine Dfb.congr (p := fun w => ∃ k : M, k.1 ∈ (om : M).1 ∧
      (pr (pr (ix i : M) k) (num 0)).1 ∈ (w 0).1 ∧ (pr (pr (ix j : M) k) (num 1)).1 ∈ (w 0).1) ?_ ?_
    · dfb [DfbF.const (Set.mem_univ _)]
    · intro w
      exact ⟨by rintro ⟨n,t⟩; exact ⟨_,mem_om.mpr ⟨n,rfl⟩,t⟩,by
        rintro ⟨k,s,t⟩; obtain ⟨n,rfl⟩ := mem_om.mp s; exact ⟨n,t⟩⟩
  refine hG.meets_below (CohenOrder.ground (base M r).2) (F := R) d m ?_
  intro p l
  have w : Good r p := l.1
  obtain ⟨N,t⟩ := ((fin_entries w).image (fun z => z.2.1)).bddAbove
  have free (k : Ball r) (b : Bit) : ¬At p k (N+1) b :=
    fun h => (Nat.not_succ_le_self N) (t ⟨(k,N+1,b),h,rfl⟩)
  obtain ⟨q,u,f⟩ := add_entry w i (N+1) 0 (free _)
  obtain ⟨s,o,k⟩ := add_entry (p := q) u.1 j (N+1) 1 (by
    intro b; unfold At; rw [f]; rintro (e|e)
    · exact v (congrArg Prod.fst e.symm)
    · exact free _ _ e)
  exact ⟨s,(CohenOrder.ground (base M r).2).le_trans o u,N+1,
    by unfold At; rw [k,f]; exact .inr (.inl rfl),by unfold At; rw [k]; exact .inl rfl⟩

open Classical in
def digits (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (G : ZFSet.{u})
    (i : Ball r) (n : ℕ) : Bit := if Seen M G i n 1 then 1 else 0

omit [GroundAC M] in
lemma seen_iff (hG : InG M r G) : Seen M G i n d ↔ digits M G i n = d := by
  have t : Seen M G i n (digits M G i n) := by
    unfold digits
    split
    · assumption
    · rename_i h
      obtain ⟨b,v⟩ := total hG i n
      fin_cases b; exact v; exact (h v).elim
  exact ⟨visible hG t,fun e => e ▸ t⟩

omit [GroundAC M] in
lemma digits_inj (hG : InG M r G) :
    Function.Injective (digits (r := r) M G) := by
  intro i j e
  by_contra v
  obtain ⟨p,m,n,u,f⟩ := apart hG v
  have e₁ : digits M G i n = 0 := (seen_iff hG).mp ⟨p,m,u⟩
  have e₂ : digits M G j n = 1 := (seen_iff hG).mp ⟨p,m,f⟩
  rw [e,e₂] at e₁; contradiction

def Separated (p : M) (E : Set (Ball r)) :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∃ n, At p i n 0 ∧ At p j n 1

omit [GroundAC M] in
lemma refine_finite (hG : InG M r G) {s : Set α} (f : s.Finite) {R : α → M → Prop}
    (t : ∀ i ∈ s, ∃ p : M, p.1 ∈ G ∧ R i p)
    (u : ∀ i ∈ s, ∀ p q, Below r q p → R i p → R i q) (m : p.1 ∈ G) :
    ∃ q : M, q.1 ∈ G ∧ Below r q p ∧ ∀ i ∈ s, R i q := by
  have hg := CohenOrder.ground (base M r).2
  induction s,f using Set.Finite.induction_on with
  | empty => exact ⟨p,m,hg.le_refl (hG.subset m),by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,v,w⟩ := t a (.inl rfl)
    obtain ⟨c,z,o,l⟩ := ih (fun i e => t i (.inr e)) (fun i e => u i (.inr e))
    obtain ⟨q,y,d,e⟩ := hG.directed _ _ v z
    refine ⟨q,y,hg.le_trans e o,?_⟩
    rintro a' (rfl|k)
    · exact u _ (.inl rfl) _ _ d w
    · exact u _ (.inr k) _ _ e (l _ k)

omit [GroundAC M] in
lemma separate_balls (hG : InG M r G) (f : E.Finite) (m : p.1 ∈ G) :
    ∃ q : M, q.1 ∈ G ∧ Below r q p ∧ Separated q E := by
  let R (a : Ball r × Ball r) (p : M) := a.1 ≠ a.2 → ∃ n, At p a.1 n 0 ∧ At p a.2 n 1
  obtain ⟨q,v,w,t⟩ := refine_finite hG (f.prod f) (R := R) (by
    rintro ⟨i,j⟩ _
    by_cases h : i = j
    · exact ⟨p,m,fun l => (l h).elim⟩
    · obtain ⟨x,b,c⟩ := apart hG h; exact ⟨x,b,fun _ => c⟩)
    (by rintro i _ x y l k d; obtain ⟨n,a,b⟩ := k d; exact ⟨n,(below.mp l).2.2 a,(below.mp l).2.2 b⟩) m
  exact ⟨q,v,w,fun i a j b => t (i,j) ⟨a,b⟩⟩

omit [GroundAC M] in
lemma separated (hG : InG M r G) (m : p.1 ∈ G) (s : Separated p E)
    (v : (push g p).1 ∈ G) (u : i ∈ E) (w : act g i ∈ E) : act g i = i := by
  by_contra t
  obtain ⟨n,f,k⟩ := s i u _ w (Ne.symm t)
  exact zero_ne_one (visible hG (d := 0) (e := 1) (j := act g i) (n := n)
    ⟨_,v,(push_at g (p := p) (hG.subset m)).mpr f⟩ ⟨_,m,k⟩)

end Arche.Lessons.Astra.LogicSymmetricChoice1.Rows
