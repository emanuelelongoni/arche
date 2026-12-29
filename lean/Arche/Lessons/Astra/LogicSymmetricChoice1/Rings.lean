import Arche.Lessons.Astra.LogicSymmetricChoice1.Bags

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Rings
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections GroupCodes Cells Condition Extend Graphs Action Support Hereditary Collection Filters Semantic Build Movement Rows Packages Balls Bags 

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]


def bags (r : ℕ) [NeZero r] (t : M) : Set M :=
  {b | ∃ k ∈ Set.range (color (M := M) (r := r)),
    Built (Full (sys M r) (bagRows r (pr t k))) b}

lemma dBags (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : Dfb Set.univ fun v : Fin 2 → M => v 1 ∈ bags r (v 0) := by
  simp only [bags,Set.mem_ofPred_eq]
  dfb [dfb_mem (colors M r) ?_,dfBag r ?_ ?_]

lemma in_bags : a ∈ bags r (num n) ↔ ∃ k : ZMod r, bagName M n k = a := by
  constructor
  · rintro ⟨_,⟨k,rfl⟩,e⟩; exact ⟨k,(bag_spec _ _).unique e⟩
  · rintro ⟨k,rfl⟩; exact ⟨_,⟨k,rfl⟩,bag_spec n k⟩

lemma bags_finite (n : ℕ) : (bags r (num n : M)).Finite := by
  apply (Set.finite_range (fun k : ZMod r => bagName M n k)).subset
  exact fun _ => in_bags.mp

lemma ring_exists (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] (n : ℕ) :
    ∃ b : M, HS (sys M r) b ∧ Built (Full (sys M r) (bags r (num n))) b := by
  refine full_exists (of_finite (bags_finite _)) ?_ Set.finite_empty ?_
  · intro b m; obtain ⟨k,rfl⟩ := in_bags.mp m; exact bag_hs n k
  · intro g _ b m
    obtain ⟨k,rfl⟩ := in_bags.mp m
    exact in_bags.mpr ⟨_,(bag_ren g n k).symm⟩

def ringName (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] (n : ℕ) : M := (ring_exists M r n).choose

lemma ring_hs (n : ℕ) : HS (sys M r) (ringName M r n) :=
  (ring_exists M r n).choose_spec.1
lemma ring_spec (r : ℕ) [NeZero r] (n : ℕ) :
    Built (Full (sys M r) (bags r (num n))) (ringName M r n) :=
  (ring_exists M r n).choose_spec.2

lemma ring_ren (g : Gr M r) (n : ℕ) : ren (sys M r) g (ringName M r n) = ringName M r n := by
  have t (g : Gr M r) (a : M) (m : a ∈ bags r (num n)) :
      ren (sys M r) g a ∈ bags r (num n) := by
    obtain ⟨k,rfl⟩ := in_bags.mp m
    exact in_bags.mpr ⟨_,(bag_ren g n k).symm⟩
  exact ren_full (ring_hs _) (ring_spec _ _) (ring_hs _) (ring_spec _ _) (t g) (t g⁻¹)

lemma dfRing (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (j : DfbF Set.univ y) :
    Dfb Set.univ fun v => Built (Full (sys M r) (bags r (x v))) (y v) :=
  dfFull (sys M r) _ (dBags M r) h j

def T (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] (G : ZFSet.{u}) (n : ℕ) := val G (ringName M r n).1

lemma T_mem (hG : InG M r G) {z : ZFSet.{u}} :
    z ∈ T M r G n ↔ ∃ k : ZMod r, Bag M G n k = z := by
  rw [T,(ring_spec r n).full hG]
  exact ⟨by rintro ⟨a,m,rfl⟩; obtain ⟨k,rfl⟩ := in_bags.mp m; exact ⟨k,rfl⟩,
    by rintro ⟨k,rfl⟩; exact ⟨_,in_bags.mpr ⟨k,rfl⟩,rfl⟩⟩

lemma T_card (hG : InG M r G) (n : ℕ) :
    (T M r G n : Set ZFSet.{u}).Finite ∧ (T M r G n : Set ZFSet.{u}).ncard = r := by
  have e : (T M r G n : Set ZFSet.{u}) = Set.range (fun k : ZMod r => Bag M G n k) :=
    Set.ext fun _ => T_mem hG
  rw [e]
  have u : Function.Injective (fun k : ZMod r => Bag M G n k) :=
    fun _ _ h => (bag_eq hG h).2
  exact ⟨Set.finite_range _,by rw [Set.ncard_range_of_injective u,Nat.card_eq_fintype_card,ZMod.card]⟩

lemma sequence (hG : InG M r G) :
    ∃ t ∈ N (sys M r) G, ∀ z, z ∈ t ↔ ∃ n : ℕ, pair (num n : M).1 (T M r G n) = z := by
  let Q (n b : M) := ∃ y : M, Built (Full (sys M r) (bags r n)) y ∧
    b = opn (P M r) (chk (P M r) n) y
  let S := {b | ∃ n ∈ Set.range (num (M := M)), Q n b}
  have s : SmallIn S := by
    refine Collection.image (R := Q) (numbers M) ?_ ?_
    · unfold Q; dfb [dfRing r ?_ ?_,dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_]
    · rintro a _ b c ⟨x,v,rfl⟩ ⟨y,w,rfl⟩; rw [v.unique w]
  let V (n : ℕ) := opn (P M r) (chk (P M r) (num n)) (ringName M r n)
  have E {b : M} : b ∈ S ↔ ∃ n, V n = b := by
    constructor
    · rintro ⟨_,⟨n,rfl⟩,y,v,rfl⟩
      exact ⟨n,by rw [← (ring_spec r n).unique v]⟩
    · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,_,ring_spec r n,rfl⟩
  have H (n : ℕ) : HS (sys M r) (V n) := (checked _ _).ordered (ring_hs _)
  obtain ⟨a,u,o⟩ := full_exists (B := sys M r) s (by intro b h; obtain ⟨n,rfl⟩ := E.mp h; exact H n)
    Set.finite_empty (by
      intro g _ b h
      obtain ⟨n,rfl⟩ := E.mp h
      refine E.mpr ⟨n,?_⟩
      have j := ren_opn g (check_name (sys M r) (num n)) (ring_hs n).name
      rw [ren_chk,ring_ren] at j
      exact j.symm)
  have val_n (n : ℕ) : val G (V n).1 = pair (num n : M).1 (T M r G n) := by
    unfold V
    rw [val_opn hG]
    exact congrArg (fun x => pair x (T M r G n)) (val_check (generic_meet hG) _)
  refine ⟨_,u.atG G,fun z => (o.full hG).trans ?_⟩
  exact ⟨by rintro ⟨b,h,rfl⟩; obtain ⟨n,rfl⟩ := E.mp h; exact ⟨n,(val_n n).symm⟩,
    by rintro ⟨n,rfl⟩; exact ⟨_,E.mpr ⟨n,rfl⟩,val_n n⟩⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.Rings
