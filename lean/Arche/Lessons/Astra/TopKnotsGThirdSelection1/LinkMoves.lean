import Mathlib
import Arche.Lessons.Knots.CodeParity

namespace Arche.Lessons.Astra.TopKnotsGThirdSelection1.LinkMoves

structure Hit where
  ccw : Bool
  «over» : Bool
  deriving DecidableEq

def value (h : Hit) : ℤ := if h.ccw = h.over then 1 else -1

def total (l : List Hit) : ℤ := (l.map value).sum

/-- Components 0 and 1 are K and L. The Boolean specifies whether the
strand is followed in the reference direction of the local table. -/
structure Strand where
  component : ℕ
  forward : Bool

/-- The four slots run counterclockwise. Reversing a strand interchanges
its incoming and outgoing slots. -/
def out (forward : Bool) (i : Fin 4) : Fin 4 := if forward then i else i + 2

/-- Given the actual outgoing slots of K and L, the turn K to L is
counterclockwise through less than π iff L is the next slot. As in
top.knots.code, ε = false means that slots 0,2 pass over slots 1,3. -/
def readHit (k l : Fin 4) (ε : Bool) : Hit :=
  ⟨decide (l = k + 1), decide (k.val % 2 = ε.toNat)⟩

/-- Read a crossing of strands x and y with reference outgoing slots i
and j. Only intersections of K with L contribute. -/
def cross (x y : Strand) (i j : Fin 4) (ε : Bool) : List Hit :=
  if x.component = 0 ∧ y.component = 1 then
    [readHit (out x.forward i) (out y.forward j) ε]
  else if x.component = 1 ∧ y.component = 0 then
    [readHit (out y.forward j) (out x.forward i) ε]
  else []

/-- In (K) the reference traversal is 0 to 2, around the loop,
then 3 to 1. Reversing it gives the clockwise loop. -/
def kink (x : Strand) (ε : Bool) := cross x x 2 1 ε

/-- In (C) follow both strands from bottom to top. At a, left x
leaves by 2 and right y by 3. The inner edges join a2 to b1 and a3
to b0. Thus x leaves b by 3 and y by 2. The upper strand stays upper. -/
def clasp (x y : Strand) (ε : Bool) :=
  cross x y 2 3 ε ++ cross x y 3 2 (!ε)

/-- The triangle in (T), with crossings listed a,b,c. Reference paths:
x: a0 → a2 – b0 → b2, y: a3 → a1 – c0 → c2, z: c1 → c3 – b1 → b3. -/
def before (x y z : Strand) (a b c : Bool) :=
  cross x y 2 1 a ++ cross x z 2 3 b ++ cross y z 2 3 c

/-- The same boundary positions after (T), in the same path directions:
x: b0 → b2 – c0 → c2, y: a0 → a2 – c3 → c1, z: b1 → b3 – a1 → a3.
Crossings of x,y and y,z have exchanged names a and c. -/
def after (x y z : Strand) (a b c : Bool) :=
  cross y z 2 3 c ++ cross x z 2 3 b ++ cross x y 2 1 a

/-- One strand is upper at both its crossings, respectively x, y, or z. -/
def topStrand (a b c : Bool) : Prop :=
  (a = false ∧ b = false) ∨ (a = true ∧ c = false) ∨ (b = true ∧ c = true)

/-- Local updates, with arbitrary unchanged crossings outside the disc.
Permuting permits any enumeration of the mutual crossings. -/
inductive Move : List Hit → List Hit → Prop where
  | reorder {l l'} : l.Perm l' → Move l l'
  | one (r : List Hit) (x : Strand) (ε : Bool) : Move r (kink x ε ++ r)
  | two (r : List Hit) (x y : Strand) (ε : Bool) : Move r (clasp x y ε ++ r)
  | three (r : List Hit) (x y z : Strand) (a b c : Bool) (h : topStrand a b c) :
      Move (before x y z a b c ++ r) (after x y z a b c ++ r)

abbrev Related := Relation.EqvGen Move

lemma append (l r : List Hit) : total (l ++ r) = total l + total r := by
  simp [total]

lemma kink_empty (x : Strand) (ε : Bool) : kink x ε = [] := by
  unfold kink cross
  split_ifs <;> first | rfl | omega

lemma clasp_zero (x y : Strand) (ε : Bool) : total (clasp x y ε) = 0 := by
  have xy : ∀ u v e : Bool,
      value (readHit (out u 2) (out v 3) e) +
      value (readHit (out u 3) (out v 2) (!e)) = 0 := by decide
  have yx : ∀ u v e : Bool,
      value (readHit (out v 3) (out u 2) e) +
      value (readHit (out v 2) (out u 3) (!e)) = 0 := by decide
  unfold clasp cross
  split_ifs <;> simp [total,xy,yx]

lemma triangle (x y z : Strand) (a b c : Bool) :
    total (before x y z a b c) = total (after x y z a b c) := by
  simp only [before, after, append]
  abel

theorem invariant {l l' : List Hit} (h : Related l l') : total l = total l' := by
  induction h with
  | rel _ _ step =>
    cases step with
    | reorder p => exact (p.map value).sum_eq
    | one => rw [kink_empty, List.nil_append]
    | two => rw [append, clasp_zero, zero_add]
    | three => rw [append, append, triangle]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'


open Filter Topology Arche.Lessons.Knots.CodeParity
open scoped Classical
noncomputable section

abbrev Point := ℝ × ℝ
variable {ι : Type*} [Fintype ι]

structure Polygon (ι : Type*) where
  a : ι → Point
  next : Equiv.Perm ι
  positive : ∀ i, a i ≠ a (next i)

variable (L : Polygon ι)

def Polygon.b (i : ι) := L.a (L.next i)
def Polygon.image := ⋃ i, segment ℝ (L.a i) (L.b i)

lemma evenEnds : EvenEnds L.a L.b := by
  intro p
  let a := Finset.univ.filter fun i => L.a i = p
  let b := Finset.univ.filter fun i => L.b i = p
  have eq : (Finset.univ.filter fun i => L.a i = p ∨ L.b i = p) = a ∪ b := by
    ext i
    simp [a,b]
  have dis : Disjoint a b := by
    refine Finset.disjoint_left.mpr fun i h k => L.positive i ?_
    exact ((Finset.mem_filter.mp h).2).trans (Finset.mem_filter.mp k).2.symm
  have count : b.card = a.card := by
    have k : b.map L.next.toEmbedding = a := by
      ext i
      simp [a,b]
      simp [Polygon.b]
    rw [← k, Finset.card_map]
  rw [eq, Finset.card_union_of_disjoint dis, count]
  exact ⟨_,rfl⟩

def turn (v w : Point) : ℝ := v.1*w.2 - v.2*w.1

lemma sideLine {a b x : Point} (hx : x ∈ openSegment ℝ a b) (v : Point) (t : ℝ) :
    side a b (x + t • v) = -(t * turn v (b-a)) := by
  obtain ⟨r,s,_,_,e,rfl⟩ := hx
  have fst (t : ℝ) (v : Point) : (t • v).1 = t*v.1 := rfl
  have snd (t : ℝ) (v : Point) : (t • v).2 = t*v.2 := rfl
  simp only [side, turn, Prod.fst_add, Prod.snd_add, fst, snd, Prod.fst_sub, Prod.snd_sub]
  linear_combination (a.2*b.1-a.1*b.2) * e

/-- A transverse pass at an interior point of one side, with clear paths
from the adjacent waypoints to either side of that crossing. -/
def Pass (K : Set Point) (p q : Point) (ccw : Bool) : Prop :=
  ∃ (i : ι) (x v : Point), x ∈ K ∧ x ∈ openSegment ℝ (L.a i) (L.b i) ∧
    (∀ j, j ≠ i → x ∉ segment ℝ (L.a j) (L.b j)) ∧
    turn v (L.b i - L.a i) ≠ 0 ∧
    (ccw = true ↔ 0 < turn v (L.b i - L.a i)) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, JoinedIn L.imageᶜ p (x + (-t) • v) ∧
      JoinedIn L.imageᶜ q (x + t • v)

def Paint (f : Point → ZMod 2) : Prop :=
  (∀ p q, JoinedIn L.imageᶜ p q → f p = f q) ∧
  (∀ i, ∀ x ∈ openSegment ℝ (L.a i) (L.b i),
    (∀ j, j ≠ i → x ∉ segment ℝ (L.a j) (L.b j)) →
      ∃ c, ∀ᶠ q in 𝓝 x, (0 < side (L.a i) (L.b i) q → f q = c) ∧
        (side (L.a i) (L.b i) q < 0 → f q = c + 1))

omit [Fintype ι] in
lemma toggle {f : Point → ZMod 2} (hf : Paint L f) {K p q ccw}
    (h : Pass L K p q ccw) : f q = f p + 1 := by
  obtain ⟨i,x,v,_,hx,hu,hn,_,clear⟩ := h
  obtain ⟨c,hc⟩ := hf.2 i x hx hu
  have a : Tendsto (fun t : ℝ => x + (-t) • v) (𝓝[>] 0) (𝓝 x) := by
    have k : Continuous (fun t : ℝ => x + (-t) • v) := by fun_prop
    simpa using (k.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have b : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have k : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (k.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨t,⟨hp,hq⟩,⟨ap,an⟩,⟨bp,bn⟩,ht⟩ :=
    (clear.and ((a.eventually hc).and ((b.eventually hc).and self_mem_nhdsWithin))).exists
  change 0 < t at ht
  rw [hf.1 _ _ hp,hf.1 _ _ hq]
  simp only [sideLine hx, neg_mul, neg_neg] at ap an bp bn
  rcases lt_or_gt_of_ne hn with n|n
  · have lt := mul_neg_of_pos_of_neg ht n
    rw [an lt, bp (neg_pos.mpr lt), add_assoc, show (1:ZMod 2)+1=0 by decide,add_zero]
  · have lt := mul_pos ht n
    rw [ap lt,bn (neg_neg_of_pos lt)]

def lk (a : List Hit) : ℚ := (total a : ℚ) / 2

example : turn (1,0) (0,1) = 1 ∧ value (readHit 2 3 false) = 1 ∧
    value (readHit 0 3 false) = -1 ∧ lk [⟨true,true⟩,⟨false,false⟩] = 1 := by
  norm_num [turn, value, readHit, lk, total]

/-- Read the successive mutual crossings on K, cutting between crossings.
Clear subpaths can be subdivided arbitrarily, and need only be continuous. -/
inductive Route (K : Set Point) : Point → Point → List Hit → Prop where
  | clear {p q} : JoinedIn L.imageᶜ p q → Route K p q []
  | hit {p q} (h : Hit) : Pass L K p q h.ccw → Route K p q [h]
  | join {p q r a b} : Route K p q a → Route K q r b → Route K p r (a ++ b)

def flipK (h : Hit) : Hit := ⟨!h.ccw, h.over⟩

variable {L} {K : Set Point} {p q : Point} {a : List Hit}

omit [Fintype ι] in
lemma reverseRoute (w : Route L K p q a) :
    Route L K q p (a.reverse.map flipK) ∧ total (a.reverse.map flipK) = -total a := by
  induction w with
  | clear h => exact ⟨.clear h.symm,by simp [total]⟩
  | hit h hx =>
    refine ⟨.hit (flipK h) ?_, ?_⟩
    · obtain ⟨i,x,v,hm,hx,hu,hn,ho,hc⟩ := hx
      refine ⟨i,x,-v,hm,hx,hu,?_,?_,?_⟩
      · rw [show turn (-v) (L.b i - L.a i) = -turn v (L.b i - L.a i) by simp [turn]; ring]
        exact neg_ne_zero.mpr hn
      · have e : turn (-v) (L.b i - L.a i) = -turn v (L.b i - L.a i) := by
          simp [turn]
          ring
        rw [e]
        change (!h.ccw) = true ↔ _
        rw [Bool.not_eq_true',← Bool.not_eq_true,ho]
        grind
      · filter_upwards [hc] with t ht
        simpa using And.intro ht.2 ht.1
    · rcases h with ⟨u,v⟩
      cases u <;> cases v <;> decide
  | join _ _ ia ib =>
    rw [List.reverse_append, List.map_append, append, append, ia.2, ib.2]
    exact ⟨ib.1.join ia.1, by ring⟩

omit [Fintype ι] in
lemma sum_mod {f : Point → ZMod 2} (hf : Paint L f) (w : Route L K p q a) :
    f q = f p + (total a : ZMod 2) := by
  induction w with
  | clear h => simp [total,hf.1 _ _ h]
  | hit h hx =>
    have sign : (value h : ZMod 2) = 1 := by
      unfold value
      split <;> decide
    simpa [total, sign] using toggle L hf hx
  | join _ _ ih ij =>
    rw [append, Int.cast_add,ij,ih,add_assoc]

omit [Fintype ι] in
lemma noHit (w : Route L K p q a) (dis : Disjoint K L.image) : a = [] := by
  induction w with
  | clear => rfl
  | hit h hx =>
    obtain ⟨i,x,_,hm,hx,_⟩ := hx
    exact (Set.disjoint_left.mp dis hm (Set.mem_iUnion.mpr
      ⟨i,openSegment_subset_segment _ _ _ hx⟩)).elim
  | join _ _ ih ij => simp [ih,ij]

theorem linking (w : Route L K p p a) :
    (∃ z : ℤ, lk a = z) ∧
    (∀ b, Related a b → lk a = lk b) ∧
    (Disjoint K L.image → lk a = 0) ∧
    (∀ x (γ : Path x x), Disjoint K (Set.range γ) →
      (∀ k ∈ K, ∀ l ∈ L.image, ¬ JoinedIn (Set.range γ)ᶜ k l) → lk a = 0) ∧
    (Route L K p p (a.reverse.map flipK) ∧ lk (a.reverse.map flipK) = -lk a) := by
  obtain ⟨f,_,path,across⟩ := parity (a := L.a) (b := L.b) L.positive (evenEnds L)
  have eq := sum_mod (f := f) ⟨path,across⟩ w
  have zero : (total a : ZMod 2) = 0 := by
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have dis (h : Disjoint K L.image) : lk a = 0 := by
    rw [noHit w h]
    simp [lk,total]
  refine ⟨⟨z,?_⟩,fun b h => by rw [lk,lk,invariant h], dis, ?_, (reverseRoute w).1, ?_⟩
  · rw [lk,hz]
    push_cast
    ring
  · intro x γ hk sep
    refine dis (Set.disjoint_left.mpr fun z hz hl => sep z hz z hl ?_)
    exact JoinedIn.refl (Set.disjoint_left.mp hk hz)
  · rw [lk,lk,(reverseRoute w).2, Int.cast_neg,neg_div]

end

end Arche.Lessons.Astra.TopKnotsGThirdSelection1.LinkMoves
