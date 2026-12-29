import Arche.Lessons.Astra.LogicSymmetricChoice1.Shared

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Collection
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Cardinals Extension CohenOrder
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}

variable {S T : Set M} {R : M → M → Prop}

/-- Bound a family of witnesses by taking the least possible rank in
each fibre, before applying replacement in the ground model. -/
lemma bound (s : SmallIn S)
    (d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1)) :
    ∃ B : M, ∀ x ∈ S, (∃ y, R x y) → ∃ y, rank y.1 < rank B.1 ∧ R x y := by
  let L : M → M → Prop := fun x o =>
    (∃ y, R x y ∧ o = rk y ∧ ∀ z, R x z → ¬rank z.1 < rank y.1) ∨
    (¬(∃ y, R x y)) ∧ o = zero
  have dl : Dfb Set.univ fun v : Fin 2 → M => L (v 0) (v 1) := by
    unfold L
    dfb [d.comp₂ ?_ ?_,dfb_rank ?_ ?_,DfbF.rk ?_,DfbF.const (Set.mem_univ zero)]
  have l (x : M) : ∃! o, L x o := by
    by_cases h : ∃ y, R x y
    · let A := {i : Ordinal.{u} | ∃ y, R x y ∧ rank y.1 = i}
      have t : A.Nonempty := by obtain ⟨y,v⟩ := h; exact ⟨_,y,v,rfl⟩
      obtain ⟨y,m,e⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) A t
      have u (z) (w : R x z) : ¬ rank z.1 < rank y.1 := by
        rw [e]; exact WellFounded.not_lt_min wellFounded_lt A ⟨z,w,rfl⟩
      refine ⟨rk y,.inl ⟨y,m,rfl,u⟩,?_⟩
      rintro o (⟨z,v,rfl,d⟩|⟨f,_⟩)
      · exact Subtype.ext (congrArg Ordinal.toZFSet (le_antisymm (not_lt.mp (d y m)) (not_lt.mp (u z v))))
      · exact (f h).elim
    · exact ⟨zero,.inr ⟨h,rfl⟩,fun o w => (w.resolve_left (by rintro ⟨y,m,_⟩; exact h ⟨y,m⟩)).2⟩
  obtain ⟨B,hB⟩ := replace (R := L) dl (obj s) (fun x _ => l x)
  refine ⟨B,fun x m e => ?_⟩
  obtain ⟨o,h,r⟩ := hB x (mem_obj.mpr m)
  obtain ⟨y,v,rfl,_⟩ := r.resolve_right fun w => w.1 e
  exact ⟨y,by simpa [rk] using rank_lt_of_mem h,v⟩

lemma image (s : SmallIn S)
    (d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1))
    (u : ∀ x ∈ S, ∀ y z, R x y → R x z → y = z) :
    SmallIn {y | ∃ x ∈ S, R x y} := by
  obtain ⟨B,hB⟩ := bound (R := R) s d
  apply collect (y := B) (p := fun y => ∃ x ∈ S, R x y)
  · dfb [dfb_mem s ?_,d.comp₂ ?_ ?_]
  · rintro y ⟨x,m,w⟩
    obtain ⟨z,l,v⟩ := hB x m ⟨y,w⟩
    rwa [u x m z y v w] at l

lemma unite (s : SmallIn S) (t : SmallIn T) : SmallIn (S ∪ T) := by
  have d : SmallIn ({obj s,obj t} : Set M) := of_finite (by simp)
  have w := Shared.union d
  refine Eq.mp (congrArg SmallIn ?_) w
  ext x
  simp [mem_obj]

lemma dom (a : M) : SmallIn {b | Dom a b} := by
  refine collect (p := Dom a) (by exact dfb_Dom a (DfbF.proj _)) a ?_
  rintro x ⟨s,w⟩
  exact (mem_of_pr w).1

omit [Fact M.IsTransitive] in
lemma subsets (s : SmallIn S) :
    SmallIn {z : M | ∀ w : M, w.1 ∈ z.1 → w ∈ S} := by
  obtain ⟨x,p⟩ := power (obj s)
  refine ⟨x,fun z => ?_⟩
  simp only [Set.mem_setOf_eq,p,mem_obj]

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma rel4 {Q : M → M → M → M → Prop}
    (d : Dfb Set.univ fun v : Fin 4 → M => Q (v 0) (v 1) (v 2) (v 3))
    {a b c e : (α → M) → M} (h : DfbF Set.univ a) (j : DfbF Set.univ b)
    (k : DfbF Set.univ c) (l : DfbF Set.univ e) :
    Dfb Set.univ fun v => Q (a v) (b v) (c v) (e v) :=
  d.comp (fun v => ![a v,b v,c v,e v]) fun i => by fin_cases i <;> assumption

end Arche.Lessons.Astra.LogicSymmetricChoice1.Collection
