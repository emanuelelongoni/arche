import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Four

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleMap
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleEdges

open Sum

abbrev U := Port ⊕ Unit
local instance : DecidableRel (old triangle).Adj := plugDec triangle point triDec pointDec

theorem four_cubic : Cubic (old triangle) := by
  intro x
  have eq : (old triangle).neighborSet x =
      ↑(Finset.univ.filter (fun y => (old triangle).Adj x y)) := by ext; simp
  rw [eq, Set.ncard_coe_finset]
  clear eq
  revert x
  decide +kernel

/-- The three four-vertex cycles, based at u. -/
def word (i : Port) : List U :=
  if i = 0 then [inl 0, k Port, inl 1, inl 2]
  else if i = 1 then [inl 0, k Port, inl 2, inl 1]
  else [inl 0, inl 1, k Port, inl 2]

private theorem valid : ∀ i, (word i).Nodup ∧ (∀ x, x ∈ word i) ∧
    (word i).IsChain (old triangle).Adj ∧ 3 ≤ (word i).length ∧
    ∃ x y, (word i).head? = some x ∧ (word i).getLast? = some y ∧
      (old triangle).Adj y x := by decide +kernel

theorem tour (i : Port) : Tour (old triangle) (word i) :=
  ⟨(valid i).1, (valid i).2.1, (valid i).2.2.1⟩

def cycle (i : Port) : Cycles (old triangle) :=
  ⟨around (word i), word i, ⟨tour i, (valid i).2.2.2⟩, rfl⟩

local instance decAround (L : List U) (x y : U) : Decidable (around L x y) := by
  unfold around used pair
  infer_instance

private theorem distinguish : ∀ i j : Port,
    (∀ a : Port, around (word i) (.inl a) (k _) ↔ around (word j) (.inl a) (k _)) →
    i = j := by decide +kernel

/-- After rotating to put u first, just the six orders of k,w,z remain. -/
private theorem orders :
    ∀ T ∈ ([k Port, inl 1, inl 2] : List U).permutations',
    ∃ i : Port, ∀ a b, around (inl 0 :: T) a b ↔ around (word i) a b := by decide +kernel

noncomputable def allCycles : Port ≃ Cycles (old triangle) := Equiv.ofBijective cycle (by
  constructor
  · intro i j h
    apply distinguish i j
    intro a
    exact Iff.of_eq (congrArg (fun c : Cycles (old triangle) => c.val (inl a) (k _)) h)
  · rintro ⟨E, L, cl, rfl⟩
    obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp (cl.1.all (inl 0))
    obtain ⟨cl', he⟩ := rotate cl
    have perm : (inl 0 :: (B ++ A)).Perm (word 0) :=
      (List.perm_ext_iff_of_nodup cl'.1.simple (valid 0).1).mpr
        (fun x => iff_of_true (cl'.1.all x) ((valid 0).2.1 x))
    have pm : (B ++ A).Perm [k Port, inl 1, inl 2] := perm.cons_inv
    obtain ⟨i, hi⟩ := orders _ (List.mem_permutations'.mpr pm)
    exact ⟨i, Subtype.ext (he.trans (funext fun a => funext fun b => propext (hi a b))).symm⟩)

private theorem uses_edge : ∀ i : Port, i ≠ 2 ↔ around (word i) (inl 0) (k _) := by
  decide +kernel

variable {I : Type} {K : Block I}

/-- The chosen edge is present exactly when port a is used in the crossing. -/
private theorem edge_iff {E : Cycles (old triangle)} {F : Cycles (plug triangle K)}
    (h : Changes triangle point K E F) :
    E.val (inl 0) (k _) ↔ F.val (inl 0) (inr (K.pin 0)) := by
  obtain ⟨A,C,p,q,B,W,f,b,w,r,s⟩ := h
  rw [r,s,read_port f b,read_port f w]
  change ((0 = p ∧ () = ()) ∨ (0 = q ∧ () = ())) ↔
    (0 = p ∧ K.pin 0 = K.pin p) ∨ (0 = q ∧ K.pin 0 = K.pin q)
  grind

/-- The insertion bijection preserves precisely which cycles contain u-a. -/
theorem counts (e : Exact K) :
    Nat.card (Cycles (plug triangle K)) = 3 ∧
    Nat.card (ThroughEdge (plug triangle K) (inl 0) (inr (K.pin 0))) = 2 := by
  obtain ⟨f, hf⟩ := cycles triangle e
  let g := allCycles.trans f
  have through : {i : Port // i ≠ 2} ≃ ThroughEdge (plug triangle K) (inl 0) (inr (K.pin 0)) :=
    g.subtypeEquiv (fun i => (uses_edge i).trans (edge_iff (hf (allCycles i))))
  refine ⟨(Nat.card_congr g).symm.trans (Nat.card_fin 3), (Nat.card_congr through).symm.trans ?_⟩
  rw [Nat.card_eq_fintype_card]
  decide

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Four
