import Mathlib
import Arche.Lessons.Matroids.Intersection
import Arche.Lessons.Matroids.Incidence

namespace Arche.Lessons.Matroids.TreePacking
open Finset
open Rado (Rank)
open Matroids.Union (total cover criterion cost opt)
open Intersection (grow restrictFree)

variable {E : Type} [DecidableEq E]

variable (M : Rank E)

variable [Fintype E] {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
local notation "nV" => Fintype.card V

def parts (p : V → V) := univ.image p
def cross (a b : E → V) (p : V → V) := univ.filter fun e => p (a e) ≠ p (b e)
def inside (a b : E → V) (W : Finset V) := univ.filter fun e => a e ∈ W ∧ b e ∈ W

-- Component count is the largest number of parts with no crossing edge of Y.
structure Graphic (a b : E → V) (c : Finset E → ℕ) : Prop where
  rank : ∀ Y, M.r Y + c Y = nV
  attain : ∀ Y, ∃ p, (parts p).card = c Y ∧ ∀ e ∈ Y, p (a e) = p (b e)
  upper : ∀ Y (p : V → V), (∀ e ∈ Y, p (a e) = p (b e)) → (parts p).card ≤ c Y

variable {a b : E → V} {c : Finset E → ℕ} (g : Graphic M a b c)
omit [Fintype E] in
include g in
lemma positive (Y : Finset E) : 1 ≤ c Y := by
  let v := Classical.arbitrary V
  exact le_trans (card_pos.mpr ⟨v,mem_image_of_mem (fun _ => v) (mem_univ v)⟩)
    (g.upper Y (fun _ => v) (by simp))

variable {k : ℕ}

omit [Fintype E] in
lemma splitCover {S : Finset E} (h : cover (fun _ : Fin k => M) S) :
    ∃ B : Fin k → Finset E, univ.biUnion B = S ∧
      (∀ i, M.r (B i) = (B i).card) ∧ (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint B := by
  classical
  obtain ⟨A,ha,fa⟩ := h
  have l (e : ↥S) : ∃ i, e.val ∈ A i := by
    have : e.val ∈ univ.biUnion A := by rw [ha]; exact e.property
    simpa using this
  choose f hf using l
  let B := fun i => (univ.filter fun e : ↥S => f e = i).image Subtype.val
  refine ⟨B,?_,?_,?_⟩
  · ext e
    simp [B]
  · intro i
    apply restrictFree M _ (fa i)
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    rw [← (mem_filter.mp hz).2]
    exact hf z
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro e hi hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,eq⟩ := mem_image.mp hj
  have := Subtype.ext eq
  subst y
  exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

def Packing (n k : ℕ) := ∃ B : Fin k → Finset E,
  (∀ i, M.r (B i) = (B i).card ∧ (B i).card = n - 1) ∧
  (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint B

def Division (k : ℕ) := ∃ B : Fin k → Finset E, univ.biUnion B = univ ∧
  (∀ i, M.r (B i) = (B i).card) ∧ (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint B

include g in
lemma packRank (U : Rank E) (free : ∀ A, U.r A = A.card ↔ cover (fun _ : Fin k => M) A) :
    Packing M nV k ↔ k * (nV - 1) ≤ U.r univ := by
  constructor
  · rintro ⟨B,h,d⟩
    have l := U.mono (subset_univ (univ.biUnion B))
    rw [(free _).mpr ⟨B,rfl,fun i => (h i).1⟩,card_biUnion d] at l
    simpa [fun i => (h i).2] using l
  intro l
  obtain ⟨S,_,_,fs,rs⟩ := grow U (empty_subset univ) (by simpa using U.bound ∅)
  obtain ⟨B,h,f,d⟩ := splitCover M ((free _).mp fs)
  have bound (i) (_ : i ∈ (univ : Finset (Fin k))) : (B i).card ≤ nV - 1 := by
    have := g.rank (B i)
    have := positive M g (B i)
    have := f i
    omega
  have eq : ∑ i, (B i).card = ∑ _ : Fin k, (nV - 1) := by
    apply le_antisymm (sum_le_sum bound)
    rw [← card_biUnion d,h,rs]
    simpa
  exact ⟨B,fun i => ⟨f i,(sum_eq_sum_iff_of_le bound).mp eq i (mem_univ _)⟩,d⟩

omit [Nonempty V] in
include g in
lemma internalBound (W : Finset V) (w : W.Nonempty) (Y : Finset E)
    (h : Y ⊆ inside a b W) : M.r Y ≤ W.card - 1 := by
  obtain ⟨v,hv⟩ := w
  let p := fun x => if x ∈ W then v else x
  have l := g.upper Y p (by
    intro e he
    obtain ⟨ha,hb⟩ := (mem_filter.mp (h he)).2
    simp [p,ha,hb])
  have s : insert v (univ \ W) ⊆ parts p := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_image.mpr ⟨x,mem_univ _,by simp [p]⟩
    exact mem_image.mpr ⟨x,mem_univ _,by simp [p,(mem_sdiff.mp hx).2]⟩
  have t := (card_le_card s).trans l
  rw [card_insert_of_notMem (by simp [hv]),card_sdiff_of_subset (subset_univ W),card_univ] at t
  have := g.rank Y
  omega

omit [Nonempty V] in
include g in
lemma components (Y : Finset E) (h : ∀ W : Finset V, W.Nonempty →
    (inside a b W).card ≤ k * (W.card - 1)) : Y.card ≤ k * M.r Y := by
  obtain ⟨p,hp,eq⟩ := g.attain Y
  let W := fun i => univ.filter fun v => p v = i
  have ne (i) (hi : i ∈ parts p) : (W i).Nonempty := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact ⟨v,by simp [W]⟩
  have sum : ∑ i ∈ parts p, (W i).card = nV := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := p) (by intro v hv; exact mem_image_of_mem _ hv)).symm
  have count : ∑ i ∈ parts p, ((W i).card - 1) = M.r Y := by
    have l : ∑ i ∈ parts p, ((W i).card - 1 + 1) = ∑ i ∈ parts p, (W i).card :=
      sum_congr rfl fun i hi => Nat.sub_add_cancel (card_pos.mpr (ne i hi))
    rw [sum_add_distrib,sum,sum_const,nsmul_eq_mul,mul_one,hp] at l
    exact Nat.add_right_cancel (l.trans (g.rank Y).symm)
  have yy := card_eq_sum_card_fiberwise (s := Y) (f := fun e => p (a e)) (t := parts p)
    (by intro e _; exact mem_image_of_mem _ (mem_univ _))
  rw [yy,← count,mul_sum]
  apply sum_le_sum
  intro i hi
  apply le_trans _ (h _ (ne i hi))
  apply card_le_card
  intro e he
  obtain ⟨hy,ha⟩ := mem_filter.mp he
  simp [inside,W,← eq e hy,ha]

/-- comb.matroids.tree-packing.proof, using the graphic rank presentation. -/
theorem byRank (G : Graphic M a b c) (_hk : 1 ≤ k) :
    (Packing M nV k ↔ ∀ p : V → V, k * ((parts p).card - 1) ≤ (cross a b p).card) ∧
    (Division M k ↔ ∀ W : Finset V, W.Nonempty → (inside a b W).card ≤ k * (W.card - 1)) := by
  let R := fun _ : Fin k => M
  obtain ⟨U,hu,free⟩ := Union.certificate R
  constructor
  · constructor
    · rintro ⟨B,f,d⟩ p
      let F := fun i => B i ∩ cross a b p
      have each (i) : (parts p).card - 1 ≤ (F i).card := by
        let X := B i \ cross a b p
        have l := G.upper X p (by intro e he; simpa [cross] using (mem_sdiff.mp he).2)
        have r := G.rank X
        rw [restrictFree M (show X ⊆ B i from sdiff_subset) (f i).1] at r
        have m : X.card + (F i).card = (B i).card := card_sdiff_add_card_inter _ _
        have := (f i).2
        omega
      have sub : univ.biUnion F ⊆ cross a b p := biUnion_subset.mpr fun _ _ => inter_subset_right
      have l := card_le_card sub
      rw [card_biUnion (fun i hi j hj ne => (d hi hj ne).mono inter_subset_left inter_subset_left)] at l
      simpa using (sum_le_sum (s := univ) (fun i _ => each i)).trans l
    intro h
    rw [packRank M G U free,hu]
    obtain ⟨Y,_,e⟩ := opt R univ
    obtain ⟨p,hp,eq⟩ := G.attain Y
    have sub : cross a b p ⊆ univ \ Y := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun hy => (mem_filter.mp hx).2 (eq x hy)⟩
    have l := (h p).trans (card_le_card sub)
    rw [hp] at l
    rw [← e]
    have ar : nV - 1 = c Y - 1 + M.r Y := by
      have := G.rank Y
      have := positive M G Y
      omega
    rw [ar,Nat.mul_add]
    simpa [cost,total,R] using Nat.add_le_add_right l (k * M.r Y)
  constructor
  · rintro ⟨B,h,f,_⟩ W w
    have sub : inside a b W ⊆ univ.biUnion (fun i => B i ∩ inside a b W) := by
      intro e he
      have z : e ∈ univ.biUnion B := by rw [h]; simp
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp z
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hi',he⟩⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    have each (i) : (B i ∩ inside a b W).card ≤ W.card - 1 := by
      rw [← restrictFree M inter_subset_left (f i)]
      exact internalBound M G W w _ inter_subset_right
    simpa using sum_le_sum (s := univ) (fun i _ => each i)
  intro h
  apply splitCover M
  rw [criterion]
  intro Y _
  simpa [total] using components M G Y h

open Incidence

omit [Fintype E] [Nonempty V] in
lemma graphData (u v : E → V) : Graphic (graphicRank u v) u v (cc u v) := by
  classical
  refine ⟨fun Y => rankCount u v Y ℚ,?_,?_⟩
  · intro Y
    let : Fintype (Comp u v Y) := Fintype.ofFinite _
    let p : V → V := fun x => (label u v Y x).out
    have e : parts p = univ.image (@Quotient.out V (Relation.EqvGen.setoid (edgeRel u v Y))) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,_,rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (mem_univ (label u v Y z))
      intro hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨q.out,mem_univ _,congrArg Quotient.out q.out_eq⟩
    refine ⟨p,?_,fun i hi => congrArg Quotient.out (same u v Y i hi)⟩
    rw [e,card_image_of_injective _ Quotient.out_injective,card_univ,cc,Nat.card_eq_fintype_card]
  intro Y p h
  let : Fintype (Comp u v Y) := Fintype.ofFinite _
  let f := fun q : Comp u v Y => p q.out
  have sub : parts p ⊆ univ.image f := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨label u v Y z,mem_univ _,
      constant u v Y p h (label u v Y z).out_eq⟩
  rw [cc,Nat.card_eq_fintype_card,← card_univ]
  exact (card_le_card sub).trans card_image_le

/-- comb.matroids.tree-packing.proof -/
theorem certificate (u v : E → V) (hk : 1 ≤ k) :
    (Packing (graphicRank u v) nV k ↔
      ∀ p : V → V, k * ((parts p).card - 1) ≤ (cross u v p).card) ∧
    (Division (graphicRank u v) k ↔
      ∀ W : Finset V, W.Nonempty → (inside u v W).card ≤ k * (W.card - 1)) :=
  byRank _ (graphData u v) hk

end Arche.Lessons.Matroids.TreePacking
