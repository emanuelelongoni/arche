import Arche.Lessons.Astra.LogicSymmetricChoice1.Rows
import Arche.Lessons.Astra.LogicSymmetricChoice1.Packages

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Balls
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition Extend Graphs Action Support Hereditary Collection Filters Semantic Build Movement Rows Packages 

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]


def bits (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] : Set M :=
  Set.range fun b : Bit => (num b.val : M)

lemma small_bits (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] :
    SmallIn (bits M) := of_finite (Set.finite_range _)

def rowQ (r : ℕ) [NeZero r] (t b p : M) := Good r p ∧ ∃ n d : M, n.1 ∈ (om : M).1 ∧
  d ∈ bits M ∧ (pr (pr t n) d).1 ∈ p.1 ∧ b = opn (P M r) (chk (P M r) n) (chk (P M r) d)

def point (r : ℕ) [NeZero r] (n : ℕ) (d : Bit) : M :=
  opn (P M r) (chk (P M r) (num n)) (chk (P M r) (num d.val))

omit [GroundAC M] in
lemma drowQ (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    Dfb Set.univ fun v : Fin 3 → M => rowQ r (v 0) (v 1) (v 2) := by
  unfold rowQ Cells.Good
  dfb [dfb_mem (small_bits M) ?_,dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_,DfbF.const (Set.mem_univ _)]

omit [GroundAC M] in
lemma row_iff : rowQ r (ix i) b p ↔ Good r p ∧ ∃ n d, At p i n d ∧ b = point r n d := by
  constructor
  · rintro ⟨v,x,_,m,⟨d,rfl⟩,s,t⟩
    obtain ⟨n,rfl⟩ := mem_om.mp m
    exact ⟨v,n,d,s,t⟩
  · rintro ⟨v,n,d,s,rfl⟩
    exact ⟨v,num n,num d.val,mem_om.mpr ⟨n,rfl⟩,⟨d,rfl⟩,s,rfl⟩

lemma hs_point (n : ℕ) (d : Bit) : HS (sys M r) (point r n d) :=
  (checked (sys M r) (num n)).ordered (checked _ (num d.val))

lemma ren_point (g : Gr M r) (n : ℕ) (d : Bit) :
    ren (sys M r) g (point r n d) = point r n d := by
  exact (ren_opn g (check_name (sys M r) (num n)) (check_name _ (num d.val))).trans
    (by rw [ren_chk,ren_chk]; rfl)

lemma row_move (g : Gr M r) (k : rowQ r (ix i) b p) :
    rowQ r (ix (act g i)) (ren (sys M r) g b) (push g p) := by
  obtain ⟨v,n,d,s,rfl⟩ := row_iff.mp k
  exact row_iff.mpr ⟨push_good g v,n,d,(push_at g v).mpr s,ren_point g n d⟩

lemma row_exists (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M] (i : Ball r) :
    ∃ a : M, HS (sys M r) a ∧ Built (rowQ r (ix i)) a := by
  let R (n d a : M) := a = opn (P M r) (chk (P M r) n) (chk (P M r) d)
  have S := image₂ (R := R) (numbers M) (small_bits M)
    (by unfold R; dfb [dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_]) (by
      intro _ _ _ _ _ _ e f; exact e.trans f.symm)
  obtain ⟨a,u,_,k,_⟩ := buildHS (B := sys M r) (Q := rowQ r (ix i))
    (Dfb.comp₃ (p := rowQ r) (drowQ M r) (.const (Set.mem_univ _)) (.proj _) (.proj _)) (obj S)
    (by
      intro b p m
      obtain ⟨h,n,d,_,rfl⟩ := row_iff.mp m
      exact ⟨rank_lt_of_mem ((mem_obj (h := S) (x := point r n d)).mpr ⟨_,⟨n,rfl⟩,_,⟨d,rfl⟩,rfl⟩),hs_point n d,h⟩)
    (Set.finite_singleton i) (by
      intro g v b p h
      have t := row_move g h
      rwa [show act g i = i from v _ rfl] at t)
  exact ⟨a,u,k⟩

def rowName (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M] (i : Ball r) : M :=
  (row_exists M i).choose

lemma row_hs (i : Ball r) : HS (sys M r) (rowName M i) := (row_exists M i).choose_spec.1
lemma row_spec (i : Ball r) : Built (rowQ r (ix i)) (rowName M i) := (row_exists M i).choose_spec.2

lemma row_ren (g : Gr M r) (i : Ball r) :
    ren (sys M r) g (rowName M i) = rowName M (act g i) :=
  ren_built (row_hs _).name (row_spec _) (row_spec _) (fun _ _ m => row_move g m)
    (fun _ _ m => by have t := row_move g⁻¹ m; rwa [act_cancel] at t) (row_hs _).name

omit [GroundAC M] in
lemma row_defined (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (k : DfbF Set.univ y) : Dfb Set.univ fun w => Built (rowQ r (x w)) (y w) :=
  dfBuilt _ (drowQ M r) h k

/-- Each ball is the actual graph of its binary sequence. -/
def X (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (G : ZFSet.{u}) (i : Ball r) := val G (rowName M i).1

lemma X_mem (hG : InG M r G) {z : ZFSet.{u}} :
    z ∈ X M G i ↔ ∃ n, pair (num n : M).1 (num (digits M G i n).val : M).1 = z := by
  have v (n : ℕ) (d : Bit) : val G (point r n d : M).1 = pair (num n : M).1 (num d.val : M).1 := by
    unfold point; rw [val_opn hG]
    exact congrArg₂ pair (val_check (generic_meet hG) _) (val_check (generic_meet hG) _)
  rw [X,(row_spec i).mem]
  constructor
  · rintro ⟨b,p,m,u,rfl⟩
    obtain ⟨_,n,d,w,rfl⟩ := row_iff.mp u
    exact ⟨n,by rw [(seen_iff (i := i) (n := n) (d := d) hG).mp ⟨p,m,w⟩,v]⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨p,m,w⟩ := (seen_iff (i := i) (n := n) hG).mpr rfl
    exact ⟨_,p,m,row_iff.mpr ⟨hG.subset m,n,_,w,rfl⟩,v _ _⟩

lemma read (hG : InG M r G) :
    pair (num n : M).1 (num d.val : M).1 ∈ X M G i ↔ digits M G i n = d := by
  rw [X_mem hG]
  constructor
  · rintro ⟨k,w⟩
    obtain ⟨s,t⟩ := pair_inj.mp w
    obtain rfl : k = n := num_inj (M := M) (Subtype.ext s)
    exact Fin.ext (num_inj (M := M) (Subtype.ext t))
  · rintro rfl; exact ⟨n,rfl⟩

lemma X_inj (hG : InG M r G) : Function.Injective (X (r := r) M G) := by
  intro i j e
  apply digits_inj hG; funext n
  exact (read hG).mp (by rw [e]; exact (read hG).mpr rfl)

end Arche.Lessons.Astra.LogicSymmetricChoice1.Balls
