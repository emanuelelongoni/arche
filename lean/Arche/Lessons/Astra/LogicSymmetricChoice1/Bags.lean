import Arche.Lessons.Astra.LogicSymmetricChoice1.Balls

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Bags
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition Extend Graphs Action Support Hereditary Collection Filters Semantic Build Movement Rows Packages Balls 

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]


variable {k l : ZMod r}

def bagRows (r : ℕ) [NeZero r] (t : M) : Set M :=
  {a | ∃ n k j : M, t = pr n k ∧ j.1 ∈ (om : M).1 ∧ Built (rowQ r (pr n (pr k j))) a}

omit [GroundAC M] in
lemma dBagRows (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    Dfb Set.univ fun w : Fin 2 → M => w 1 ∈ bagRows r (w 0) := by
  simp only [bagRows,Set.mem_ofPred_eq]
  dfb [row_defined r ?_ ?_,DfbF.const (Set.mem_univ _)]

lemma bag_rows : a ∈ bagRows r (pr (num n) (color k)) ↔ ∃ j, rowName M (n,k,j) = a := by
  constructor
  · rintro ⟨_,_,j,e,m,t⟩
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    obtain ⟨b,rfl⟩ := mem_om.mp m
    exact ⟨b,(row_spec (n,k,b)).unique t⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,_,num j,rfl,mem_om.mpr ⟨j,rfl⟩,row_spec (n,k,j)⟩

lemma bag_small (n : ℕ) (k : ZMod r) :
    SmallIn (bagRows r (pr (num n : M) (color k))) := by
  let R (j a : M) := Built (rowQ r (pr (num n) (pr (color k) j))) a
  have t := Collection.image (R := R) (numbers M)
    (by unfold R; dfb [row_defined r ?_ ?_,DfbF.const (Set.mem_univ _)])
    (fun _ _ _ _ e f => Built.unique e f)
  refine Eq.mp (congrArg SmallIn ?_) t
  ext a
  constructor
  · rintro ⟨_,⟨j,rfl⟩,e⟩; exact bag_rows.mpr ⟨j,(row_spec (n,k,j)).unique e⟩
  · intro l
    obtain ⟨j,rfl⟩ := bag_rows.mp l
    exact ⟨_,⟨j,rfl⟩,row_spec (n,k,j)⟩

lemma bag_move (g : Gr M r) (m : a ∈ bagRows r (pr (num n) (color k))) :
    ren (sys M r) g a ∈ bagRows r (pr (num n) (color (k + turn g n))) := by
  obtain ⟨j,rfl⟩ := bag_rows.mp m
  rw [row_ren,bag_rows]
  exact ⟨_,congrArg (rowName M) (Prod.ext (ring g (n,k,j)).symm
    (Prod.ext (bag g (n,k,j)).symm rfl))⟩

omit [GroundAC M] in
lemma still (g : Gr M r) (v : act g i = i) : turn g i.1 = 0 := by
  have e := bag g i
  rw [v] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma bag_exists (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (n : ℕ) (k : ZMod r) :
    ∃ b : M, HS (sys M r) b ∧ Built (Full (sys M r) (bagRows r (pr (num n) (color k)))) b := by
  refine full_exists (bag_small _ _) ?_ (Set.finite_singleton (n,k,0)) ?_
  · intro b m; obtain ⟨_,rfl⟩ := bag_rows.mp m; exact row_hs _
  · intro g f b m
    have e : turn g n = 0 := still g (i := (n,k,0)) (f _ rfl)
    simpa only [e,add_zero] using bag_move g m

def bagName (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (n : ℕ) (k : ZMod r) : M := (bag_exists M n k).choose

lemma bag_hs (n : ℕ) (k : ZMod r) : HS (sys M r) (bagName M n k) :=
  (bag_exists M n k).choose_spec.1
lemma bag_spec (n : ℕ) (k : ZMod r) :
    Built (Full (sys M r) (bagRows r (pr (num n) (color k)))) (bagName M n k) :=
  (bag_exists M n k).choose_spec.2

lemma bag_ren (g : Gr M r) (n : ℕ) (k : ZMod r) :
    ren (sys M r) g (bagName M n k) = bagName M n (k + turn g n) := by
  refine ren_full (bag_hs _ _) (bag_spec _ _) (bag_hs _ _) (bag_spec _ _) (fun _ => bag_move g) ?_
  intro x t
  simpa only [turn_inv,Pi.neg_apply,add_neg_cancel_right] using bag_move g⁻¹ t

lemma dfBag (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (j : DfbF Set.univ y) :
    Dfb Set.univ fun v => Built (Full (sys M r) (bagRows r (x v))) (y v) :=
  dfFull (sys M r) _ (dBagRows M r) h j

def Bag (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (G : ZFSet.{u}) (n : ℕ) (k : ZMod r) := val G (bagName M n k).1

lemma bag_mem (hG : InG M r G) {z : ZFSet.{u}} :
    z ∈ Bag M G n k ↔ ∃ j, X M G (n,k,j) = z := by
  rw [Bag,(bag_spec n k).full hG]
  exact ⟨by rintro ⟨a,m,rfl⟩; obtain ⟨j,rfl⟩ := bag_rows.mp m; exact ⟨j,rfl⟩,
    by rintro ⟨j,rfl⟩; exact ⟨_,bag_rows.mpr ⟨j,rfl⟩,rfl⟩⟩

lemma bag_eq (hG : InG M r G) {m : ℕ} (e : Bag M G n k = Bag M G m l) : n = m ∧ k = l := by
  have t : X M G (n,k,0) ∈ Bag M G m l := by rw [← e]; exact (bag_mem hG).mpr ⟨0,rfl⟩
  obtain ⟨j,v⟩ := (bag_mem hG).mp t
  obtain ⟨b,c⟩ := Prod.mk.inj (X_inj hG v.symm)
  exact ⟨b,(Prod.mk.inj c).1⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Bags
