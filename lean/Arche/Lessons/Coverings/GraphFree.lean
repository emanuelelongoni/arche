import Mathlib

namespace Arche.Lessons.Coverings.GraphFree
open FreeGroup
variable {V S T : Type*}

-- Each tree edge stays in its own copy. The chosen orientation of s
-- takes the copy g to the copy g s.
def ends (t : T → V × V) (s : S → V × V) (g : FreeGroup S) :
    T ⊕ S → (V × FreeGroup S) × (V × FreeGroup S)
  | .inl i => (((t i).1,g),((t i).2,g))
  | .inr i => (((s i).1,g),((s i).2,g * of i))

def shift (h : FreeGroup S) (v : V × FreeGroup S) := (v.1,h * v.2)

/-- top.coverings.graph-free.proof step 1 on vertices and edges. -/
theorem translates (t : T → V × V) (s : S → V × V) (g h : FreeGroup S) (i : T ⊕ S) :
    ends t s (h*g) i = Prod.map (shift h) (shift h) (ends t s g i) ∧
    (shift h (ends t s g i).1 = (ends t s g i).1 → h = 1) ∧
    (h*g = g → h = 1) := by
  refine ⟨?_,fun eq => mul_eq_right.mp (congrArg Prod.snd eq),mul_eq_right.mp⟩
  cases i <;> simp [ends,shift,mul_assoc]

/-- top.coverings.graph-free.proof step 2. Connectivity for the edge reachability
relation, with reachability inside each tree copy supplied by the spanning tree. -/
theorem connected (s : S → V × V) (R : V × FreeGroup S → V × FreeGroup S → Prop)
    (eqv : Equivalence R) (inside : ∀ a b g, R (a,g) (b,g))
    (crossing : ∀ i g, R ((s i).1,g) ((s i).2,g * of i))
    (a b : V) (g k : FreeGroup S) : R (a,g) (b,k) := by
  have step (i : S) (x : FreeGroup S) : R (a,x) (a,x * of i) :=
    eqv.trans (inside ..) (eqv.trans (crossing i x) (inside ..))
  have walk (w : FreeGroup S) : ∀ x, R (a,x) (a,x*w) := by
    induction w using FreeGroup.induction_on with
    | one => intro x; rw [mul_one]; exact eqv.refl _
    | of i => exact step i
    | inv_of i _ =>
      intro x
      simpa using eqv.symm (step i (x * (of i)⁻¹))
    | mul u v hu hv =>
      intro x
      rw [← mul_assoc]
      exact eqv.trans (hu x) (hv _)
  have h := walk (g⁻¹*k) g
  rw [mul_inv_cancel_left] at h
  exact eqv.trans h (inside ..)

lemma cancellation (w : List (S × Bool)) (ne : w ≠ []) (eq : FreeGroup.mk w = 1) :
    ¬ IsReduced w := by
  classical
  intro red
  apply ne
  rw [← isReduced_iff_reduce_eq.mp red,← toWord_mk,eq,toWord_one]

def src (s : S → V × V) (i : S × Bool) :=
  if i.2 then (s i.1).1 else (s i.1).2
def dst (s : S → V × V) (i : S × Bool) :=
  if i.2 then (s i.1).2 else (s i.1).1

-- The list of lengths records the intervening reduced paths in the tree.
-- A return inside a tree has length zero. A zero gap cannot backtrack.
def Gaps (s : S → V × V) : List (S × Bool) → List ℕ → Prop
  | i :: j :: w, n :: ns =>
    (dst s i = src s j → n = 0) ∧
    (n = 0 → i.1 = j.1 → i.2 = j.2) ∧ Gaps s (j :: w) ns
  | [], [] | [_], [] => True
  | _, _ => False

lemma reduced (s : S → V × V) (w : List (S × Bool)) (ns : List ℕ)
    (h : Gaps s w ns) : IsReduced w := by
  induction w generalizing ns with
  | nil => exact .nil
  | cons i w ih =>
    cases w with
    | nil => simp
    | cons j w =>
      cases ns with
      | nil => exact False.elim h
      | cons n ns =>
        rw [Gaps] at h
        rw [isReduced_cons_cons]
        refine ⟨fun eq => ?_,ih ns h.2.2⟩
        by_contra opposite
        apply opposite
        apply h.2.1 _ eq
        apply h.1
        unfold dst src
        rw [eq]
        cases hi : i.2 <;> cases hj : j.2 <;> simp_all

/-- top.coverings.graph-free.proof step 2. A closed reduced itinerary has no crossings. -/
theorem noCrossings (s : S → V × V) (w : List (S × Bool)) (ns : List ℕ)
    (h : Gaps s w ns) (g : FreeGroup S) (closed : g * FreeGroup.mk w = g) : w = [] := by
  by_contra ne
  exact cancellation w ne (mul_eq_left.mp closed) (reduced s w ns h)

/-- top.coverings.graph-free.proof step 3. Read the endpoint of the three legs
using the quotient correspondence, in travel order. -/
theorem generator {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] [MulAction (FreeGroup S) Y] {p : Y → X}
    (c : IsQuotientCoveringMap p (FreeGroup S)) (v : Y)
    (a b : S → Y) (first : ∀ i, Path v (a i))
    (crossing : ∀ i, Path (a i) (of i • b i)) (last : ∀ i, Path (b i) v) :
    ∃ φ : (FundamentalGroup X (p v))ᵐᵒᵖ ≃* FreeGroup S,
      ∀ i, ∃ γ : Path (p v) (p v),
        (∀ t, γ t = p (((first i).trans ((crossing i).trans
          ((last i).map (c.continuous_const_smul (of i)))) ) t)) ∧
        φ (MulOpposite.op (FundamentalGroup.fromPath (.mk γ))) = of i := by
  let e : ↥(p ⁻¹' {p v}) := ⟨v,rfl⟩
  let iso := c.fundamentalGroupEquiv e
  refine ⟨(MulEquiv.op iso).trans (MulEquiv.opOp _).symm,fun i => ?_⟩
  let back : Path (of i • b i) (of i • v) :=
    (last i).map (c.continuous_const_smul (of i))
  let lift := (first i).trans ((crossing i).trans back)
  let γ := (lift.map c.continuous).cast rfl (c.map_smul (of i)).symm
  refine ⟨γ,fun _ => rfl,?_⟩
  have endpoint : iso (.of (.mk γ)) = MulOpposite.op (of i) :=
    c.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := lift.toContinuousMap)
      rfl lift.source lift.target
  exact congrArg MulOpposite.unop endpoint

/-- top.coverings.graph-free.proof step 4, using the finite tree edge count. -/
theorem rank [Fintype V] [Fintype S] [Fintype T]
    (tree : Fintype.card T + 1 = Fintype.card V) :
    Fintype.card S = Fintype.card (T ⊕ S) + 1 - Fintype.card V := by
  rw [Fintype.card_sum]
  omega
end Arche.Lessons.Coverings.GraphFree
