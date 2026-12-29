import Arche.Lessons.Astra.LogicSymmetricChoice1.Cells

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Condition
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}


def moveCell (g : Gr M r) (z : Cell r) : Cell r := (act g z.1,z.2)

lemma act_exists (g : Gr M r) (m : Good r p) :
    ∃ q : M, Good r q ∧ entries r q = moveCell g '' entries r p := by
  apply of_cells ((fin_entries m).image _)
  rintro i n b d ⟨⟨j,l,c⟩,s,e⟩ ⟨⟨k,t,o⟩,v,w⟩
  change (act g j,l,c) = (i,n,b) at e
  change (act g k,t,o) = (i,n,d) at w
  simp only [Prod.mk.injEq] at e w
  obtain ⟨rfl,rfl,rfl⟩ := e
  obtain ⟨y,rfl,rfl⟩ := w
  obtain rfl := (act g).injective y
  exact single m _ _ _ _ s v

open Classical in
def push (g : Gr M r) (p : M) : M :=
  if h : Good r p then (act_exists g h).choose else zero

lemma push_info (g : Gr M r) (h : Good r p) :
    Good r (push g p) ∧ entries r (push g p) = moveCell g '' entries r p := by
  rw [push,dif_pos h]
  exact (act_exists g h).choose_spec
lemma push_good (g : Gr M r) (h : Good r p) : Good r (push g p) := (push_info g h).1

lemma push_at (g : Gr M r) (h : Good r p) :
    At (push g p) (act g i) n d ↔ At p i n d := by
  unfold At
  rw [(push_info g h).2]
  constructor
  · rintro ⟨⟨j,l,c⟩,s,e⟩
    change (act g j,l,c) = (act g i,n,d) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨v,rfl,rfl⟩ := e
    rwa [← (act g).injective v]
  · exact fun m => ⟨(i,n,d),m,rfl⟩

lemma push_one (m : Good r p) : push (1 : Gr M r) p = p := by
  refine by_cells (push_good _ m) m ?_
  ext ⟨i,n,b⟩
  exact push_at 1 m

lemma push_mul (g h : Gr M r) (m : Good r p) : push (g*h) p = push g (push h p) := by
  refine by_cells (push_good _ m) (push_good _ (push_good _ m)) ?_
  rw [(push_info _ m).2,(push_info _ (push_good _ m)).2,(push_info _ m).2,Set.image_image]
  rfl

lemma push_le (g : Gr M r) (l : Below r p q) : Below r (push g p) (push g q) := by
  obtain ⟨m,n,e⟩ := below.mp l
  exact below.mpr ⟨push_good _ m,push_good _ n,by
    rw [(push_info _ m).2,(push_info _ n).2]; exact Set.image_mono e⟩

def Carries (r : ℕ) [NeZero r] (t p q : M) :=
  Good r p ∧ Good r q ∧ ∀ x y n b : M, (pr x y).1 ∈ t.1 →
    ((pr (pr x n) b).1 ∈ p.1 ↔ (pr (pr y n) b).1 ∈ q.1)

lemma carried (g : Gr M r) : Carries r (tag g) p q ↔ Good r p ∧ push g p = q := by
  constructor
  · rintro ⟨m,t,u⟩
    refine ⟨m,by_cells (push_good g m) t ?_⟩
    ext ⟨i,n,b⟩
    obtain ⟨j,rfl⟩ := (act g).surjective i
    exact (push_at g m).trans (u (ix j) (ix (act g j)) (num n) (num b.val) (step_iff.mpr rfl))
  · rintro ⟨m,rfl⟩
    refine ⟨m,push_good _ m,fun x y n b e => ?_⟩
    obtain ⟨i,rfl,rfl⟩ := (tag_move g x y).mp e
    have split_cell {p : M} (h : Good r p) {i : Ball r}
        (u : (pr (pr (ix i : M) n) b).1 ∈ p.1) : ∃ k : ℕ, ∃ d : Bit, num k = n ∧ num d.val = b := by
      obtain ⟨⟨_,k,d⟩,_,e⟩ := from_good h u
      obtain ⟨v,w⟩ := pr_inj.mp (Subtype.ext e)
      exact ⟨k,d,(pr_inj.mp v).2,w⟩
    constructor
    · intro u; obtain ⟨k,d,rfl,rfl⟩ := split_cell m u
      exact (push_at g m (i := i) (n := k) (d := d)).mpr u
    · intro u; obtain ⟨k,d,rfl,rfl⟩ := split_cell (push_good g m) u
      exact (push_at g m (i := i) (n := k) (d := d)).mp u

lemma dfCarries (r : ℕ) [NeZero r] {x y z : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) :
    Dfb Set.univ fun w => Carries r (x w) (y w) (z w) := by
  refine Dfb.comp₃ (p := Carries r) ?_ i j k
  unfold Carries Good; dfb [DfbF.const (Set.mem_univ _)]

class GroundAC (M : ZFSet.{u}) : Prop where
  countable : (M : Set ZFSet.{u}).Countable
  choice : M ⊨ wellOrdering

/-- All coded permutations as specified in the construction. -/
def sys (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : System M (Ball r) (Gr M r) where
  P := P M r
  L := L M r
  ground := CohenOrder.ground (base M r).2
  countable := GroundAC.countable
  wellOrder := GroundAC.choice
  idx := ix
  inj := ix_inj
  indices := indices M r
  tag := tag
  unique := tag_inj
  group := small_group M r
  run := (groupOf M r).subtype
  cp := push
  cp_one := fun _ h => push_one h
  cp_mul := fun g h _ m => push_mul g h m
  cp_in := fun g _ m => push_good g m
  cp_le := fun g _ _ m => push_le g m
  actionD := by
    refine Dfb.congr (p := fun v => v 0 ∈ Set.range (tag (M := M) (r := r)) ∧
      (pr (v 1) (v 2)).1 ∈ (v 0).1) ?_ ?_
    · dfb [dfb_mem (small_group M r) ?_]
    · intro v
      constructor
      · rintro ⟨g,e,t⟩; exact ⟨⟨g,e⟩,by rw [← e]; exact (tag_move g _ _).mpr t⟩
      · rintro ⟨⟨g,e⟩,t⟩; rw [← e] at t; exact ⟨g,e,(tag_move g _ _).mp t⟩
  condD := by
    refine Dfb.congr (p := fun v => v 0 ∈ Set.range (tag (M := M) (r := r)) ∧
      Carries r (v 0) (v 1) (v 2)) ?_ ?_
    · dfb [dfb_mem (small_group M r) ?_,dfCarries r ?_ ?_ ?_]
    · intro v
      constructor
      · rintro ⟨g,e,t⟩; exact ⟨⟨g,e⟩,by rw [← e]; exact (carried g).mpr t⟩
      · rintro ⟨⟨g,e⟩,t⟩; rw [← e] at t; exact ⟨g,e,(carried g).mp t⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Condition
