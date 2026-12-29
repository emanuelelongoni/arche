import Arche.Lessons.Astra.LogicSymmetricChoice1.Rings
import Arche.Lessons.Astra.LogicSymmetricChoice1.Choice
import Arche.Lessons.Astra.LogicSymmetricChoice1.ZF

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Negative
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition Extend Graphs Action Support Hereditary Collection Filters Semantic Build Movement Rows Packages Balls Bags Rings Choice

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]


/-- The sequence as a graph, with exact finite sizes and no selector.
Stating this with raw sets also makes the conclusion independent of
the particular definition of indexed family used below. -/
def SequenceObstruction (D : ZFSet.{u}) (r : ℕ) (T : ℕ → ZFSet.{u}) :=
  (∃ t ∈ D, ∀ z, z ∈ t ↔ ∃ n : ℕ, pair (n : Ordinal.{u}).toZFSet (T n) = z) ∧
  (∀ n, (T n : Set ZFSet.{u}).Finite ∧ (T n : Set ZFSet.{u}).ncard = r) ∧
  ¬ ∃ t ∈ D, ∀ n : ℕ, ∃! b, pair (n : Ordinal.{u}).toZFSet b ∈ t ∧ b ∈ T n

lemma turn_bag (hG : InG M r G) (hr : 1 < r) {t : ZFSet.{u}} (w : t ∈ N (sys M r) G)
    (sel : ∀ n : ℕ, ∃! b, pair (num n : M).1 b ∈ t ∧ b ∈ T M r G n) : False := by
  let : Fact (1 < r) := ⟨hr⟩
  obtain ⟨a,u,rfl⟩ := inN.mp w
  obtain ⟨E,f,b⟩ := u.sym
  obtain ⟨n,l⟩ := (f.image Prod.fst).exists_notMem
  obtain ⟨y,⟨v,j⟩,k⟩ := sel n
  obtain ⟨c,rfl⟩ := (T_mem hG).mp j
  let name (c : ZMod r) := opn (P M r) (chk (P M r) (num n)) (bagName M n c)
  have hn (c : ZMod r) : HS (sys M r) (name c) := (checked _ _).ordered (bag_hs _ _)
  have ev (c : ZMod r) : val G (name c).1 = pair (num n : M).1 (Bag M G n c) := by
    unfold name; rw [val_opn hG]
    exact congrArg (fun x => pair x (Bag M G n c)) (val_check (generic_meet hG) _)
  obtain ⟨p,hp,q⟩ := local_mem (hn c).name u.name G hG (by dsimp only; rwa [ev])
  obtain ⟨g,i,d⟩ := spin (M := M) n (1 : ZMod r)
  have st (j : Ball r) (m : j ∈ E) : act g j = j := by
    have e : j.1 ≠ n := fun z => l ⟨j,m,z⟩
    rw [i]; simp [rotation,e]
  obtain ⟨h,s,o,m⟩ := move_after hG (p := p) (hG.subset hp) f g (by
    intro i y a d t
    rw [st i y]; exact ⟨p,hp,t⟩)
  have moved : ren (sys M r) h (name c) = name (c+1) := by
    have z := ren_opn h (check_name (sys M r) (num n)) (bag_hs n c).name
    simp only [ren_chk,bag_ren,s,d,↓reduceIte] at z
    exact z
  have fixed : ren (sys M r) h a = a := b h (fun i y => (o i y).trans (st i y))
  have v' : val (pull (sys M r) h G) (name c).1 ∈ val (pull (sys M r) h G) a.1 :=
    q.move h (hG.subset hp) G hG m
  rw [val_pull h (hn c).name,val_pull h u.name,moved,fixed,ev] at v'
  have r' := k _ ⟨v',(T_mem hG).mpr ⟨c+1,rfl⟩⟩
  exact one_ne_zero (add_left_cancel ((bag_eq hG r').2.trans (add_zero c).symm))

theorem obstruction (hG : InG M r G) (hr : 1 < r) :
    SequenceObstruction (N (sys M r) G) r (T M r G) := by
  refine ⟨?_,T_card hG,?_⟩
  · simpa only [num_val] using sequence hG
  · rintro ⟨t,m,v⟩
    exact turn_bag hG hr m (by simpa only [num_val] using v)

omit [GroundAC M] [NeZero r] in
lemma no_choice {U : ℕ → ZFSet.{u}} (w : SequenceObstruction M r U) : ¬ ChoiceIn M r := by
  intro h
  obtain ⟨⟨t,m,v⟩,s,d⟩ := w
  let a : M := ⟨t,m⟩
  let R (x y : M) := (pr x y).1 ∈ a.1
  have E {n : ℕ} {y : ZFSet.{u}} : pair (num n : M).1 y ∈ t ↔ U n = y := by
    rw [v]
    constructor
    · rintro ⟨k,w⟩
      rw [← num_val (M := M)] at w
      obtain ⟨e,b⟩ := pair_inj.mp w
      obtain rfl : k = n := num_inj (M := M) (Subtype.ext e)
      exact b
    · rintro rfl; exact ⟨n,by rw [num_val]⟩
  have u (n : ℕ) : U n ∈ M := (comp_mem (z := a) (E (n := n) |>.mpr rfl)).2
  obtain ⟨f,k,b⟩ := choose_defined (I := om) (R := R)
    (by unfold R; dfb [DfbF.const (Set.mem_univ _)]) (by
      intro x i; obtain ⟨n,rfl⟩ := mem_om.mp i
      exact ⟨⟨_,u n⟩,E.mpr rfl,fun _ l => Subtype.ext (E.mp l).symm⟩)
  have f_n (n : ℕ) : U n = (f (num n)).1 := E.mp (b _ (mem_om.mpr ⟨n,rfl⟩))
  obtain ⟨g,i,l⟩ := h om f k (by
    intro x j; obtain ⟨n,rfl⟩ := mem_om.mp j
    rw [sizeIn_iff,← f_n n]; exact s n)
  apply d
  refine ⟨_,(obj i).2,fun n => ?_⟩
  rw [← num_val (M := M)]
  have p : (num n : M).1 ∈ (om : M).1 := mem_om.mpr ⟨n,rfl⟩
  refine ⟨(g (num n)).1,⟨i.application.mpr ⟨p,rfl⟩,by rw [f_n]; exact l _ p⟩,?_⟩
  rintro y ⟨j,_⟩
  have l' : y ∈ M := (comp_mem (z := obj i) j).2
  exact congrArg Subtype.val ((i.application (x := num n) (y := ⟨y,l'⟩)).mp j).2.symm

theorem multiples (hG : InG M r G) (hr : 1 < r) {m : ℕ} (u : r ∣ m) :
    let : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
    letI := ZF.models_zf (B := sys M r) hG
    ¬ ChoiceIn (N (sys M r) G) m := by
  obtain ⟨l,rfl⟩ := u
  letI : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
  letI := ZF.models_zf (B := sys M r) hG
  exact fun h => no_choice (obstruction hG hr) (project h)

end Arche.Lessons.Astra.LogicSymmetricChoice1.Negative
