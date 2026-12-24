import Arche.Lessons.Recognition.Line
import Arche.Lessons.Recognition.NonCut
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Set.IsoIoo

open Set TopologicalSpace
open Arche.Lessons.Recognition.NonCut (CutPoint Splits)

namespace Arche.Lessons.Recognition.Interval

/-- The conclusion of step 1: the two sides of every point. -/
structure Cuts {X : Type*} [TopologicalSpace X] (a b : X) (A B : X → Set X) : Prop where
  openLeft : ∀ p, IsOpen (A p)
  openRight : ∀ p, IsOpen (B p)
  disjoint : ∀ p, Disjoint (A p) (B p)
  compl : ∀ p, ({p}ᶜ : Set X) = A p ∪ B p
  left : ∀ p, IsPreconnected (A p ∪ {p})
  right : ∀ p, IsPreconnected (B p ∪ {p})
  first : ∀ p, p ≠ a → a ∈ A p
  last : ∀ p, p ≠ b → b ∈ B p

/-- Step 1. Every cut has two connected sides. -/
lemma exists_cuts {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetrizableSpace X] {a b : X} (ab : a ≠ b) (ends : ∀ x : X, ¬ CutPoint x ↔ x = a ∨ x = b) :
    ∃ A B : X → Set X, Cuts a b A B := by
  have each : ∀ p : X, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      ({p}ᶜ : Set X) = A ∪ B ∧ IsPreconnected (A ∪ {p}) ∧ IsPreconnected (B ∪ {p}) ∧
      (p ≠ a → a ∈ A) ∧ (p ≠ b → b ∈ B) := by
    intro p
    have whole : ({p}ᶜ ∪ {p} : Set X) = univ := compl_union_self _
    by_cases pa : p = a
    · subst pa
      exact ⟨∅, {p}ᶜ, isOpen_empty, isOpen_compl_singleton, empty_disjoint _, by simp,
        by simpa using isPreconnected_singleton, by rw [whole]; exact isPreconnected_univ,
        fun h => absurd rfl h, fun h => h.symm⟩
    by_cases pb : p = b
    · subst pb
      exact ⟨{p}ᶜ, ∅, isOpen_compl_singleton, isOpen_empty, disjoint_empty _, by simp,
        by rw [whole]; exact isPreconnected_univ, by simpa using isPreconnected_singleton,
        fun h => h.symm, fun h => absurd rfl h⟩
    have cut : CutPoint p := by
      by_contra h
      exact ((ends p).mp h).elim pa pb
    obtain ⟨U, V, s⟩ := cut.splits
    obtain ⟨-, ⟨u, hu, nu⟩, v, hv, nv⟩ := NonCut.nonCut.1 p U V s.openLeft s.openRight s.left
      s.right s.disjoint s.compl
    have uv : u ≠ v := fun e => s.disjoint.notMem_of_mem_left hu (e ▸ hv)
    rcases (ends u).mp nu with rfl | rfl <;> rcases (ends v).mp nv with rfl | rfl
    · exact absurd rfl uv
    · exact ⟨U, V, s.openLeft, s.openRight, s.disjoint, s.compl, s.isConnected.isPreconnected,
        s.symm.isConnected.isPreconnected, fun _ => hu, fun _ => hv⟩
    · exact ⟨V, U, s.openRight, s.openLeft, s.disjoint.symm, s.symm.compl,
        s.symm.isConnected.isPreconnected, s.isConnected.isPreconnected, fun _ => hv, fun _ => hu⟩
    · exact absurd rfl uv
  choose A B h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ using each
  exact ⟨A, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

namespace Cuts
variable {X : Type*} [TopologicalSpace X] {a b : X} {A B : X → Set X}

/-- The same cuts seen from the other end. -/
lemma symm (h : Cuts a b A B) : Cuts b a B A :=
  ⟨h.openRight, h.openLeft, fun p => (h.disjoint p).symm, fun p => (h.compl p).trans (union_comm _ _),
    h.right, h.left, h.last, h.first⟩

lemma notMem (h : Cuts a b A B) (p : X) : p ∉ A p := fun hp => by
  have : p ∈ ({p}ᶜ : Set X) := h.compl p ▸ Or.inl hp
  exact this rfl

lemma mem_or (h : Cuts a b A B) {p q : X} (pq : p ≠ q) : p ∈ A q ∨ p ∈ B q := by
  have : p ∈ ({q}ᶜ : Set X) := pq
  rwa [h.compl] at this

lemma union_eq (h : Cuts a b A B) (p : X) : A p ∪ {p} = (B p)ᶜ := by
  ext y
  constructor
  · rintro (hy | rfl)
    · exact (h.disjoint p).notMem_of_mem_left hy
    · exact h.symm.notMem _
  · intro hy
    by_cases e : y = p
    · exact Or.inr e
    · exact Or.inl ((h.mem_or e).resolve_right hy)

/-- Step 2, the comparison: if `p` is on the first side of `q`, then `q` is on the last side of `p`,
and the first side of `p`, together with `p`, lies in the first side of `q`. -/
lemma compare (h : Cuts a b A B) {p q : X} (pq : p ∈ A q) : q ∈ B p ∧ A p ∪ {p} ⊆ A q := by
  have avoid : p ∉ B q ∪ {q} := by rw [h.symm.union_eq]; exact not_not.mpr pq
  have hb : b ∈ B q ∪ {q} := by
    by_cases e : q = b
    · exact Or.inr e.symm
    · exact Or.inl (h.last q e)
  have pb : p ≠ b := fun e => avoid (e ▸ hb)
  have sub : B q ∪ {q} ⊆ B p := by
    refine (h.right q).subset_right_of_subset_union (h.openLeft p) (h.openRight p) (h.disjoint p)
      ?_ ⟨b, hb, h.last p pb⟩
    exact fun z hz => h.mem_or fun e => avoid (e ▸ hz)
  refine ⟨sub (Or.inr rfl), ?_⟩
  rw [h.symm.union_eq] at sub
  rw [h.union_eq]
  exact compl_subset_comm.mp sub

lemma mem_iff (h : Cuts a b A B) {p q : X} : p ∈ A q ↔ q ∈ B p :=
  ⟨fun k => (h.compare k).1, fun k => (h.symm.compare k).1⟩

/-- Step 2. The total order: `p < q` means `p ∈ A q`. -/
@[instance_reducible] noncomputable def order (h : Cuts a b A B) : LinearOrder X :=
  have : IsStrictTotalOrder X (fun p q => p ∈ A q) :=
    { irrefl := h.notMem
      trans := fun _ _ _ pq qr => (h.compare qr).2 (Or.inl pq)
      trichotomous := fun p q npq nqp => by
        by_contra ne
        exact (h.mem_or ne).elim npq fun k => nqp (h.mem_iff.mpr k) }
  @linearOrderOfSTO X (fun p q => p ∈ A q) this (Classical.decRel _)

end Cuts

section Ordered
variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [ConnectedSpace X]

/-- Step 3. Between two points there is an element of every dense set. -/
lemma between (lo : ∀ p : X, IsOpen (Iio p)) (hi : ∀ p : X, IsOpen (Ioi p)) {D : Set X}
    (hD : Dense D) {p q : X} (pq : p < q) : ∃ d ∈ D, p < d ∧ d < q := by
  have nonempty : (Ioi p ∩ Iio q).Nonempty := by
    have := isPreconnected_univ (α := X) (Iio q) (Ioi p) (lo q) (hi p)
      (fun z _ => (lt_or_ge z q).imp id fun k => pq.trans_le k) ⟨p, trivial, pq⟩ ⟨q, trivial, pq⟩
    obtain ⟨z, -, h₁, h₂⟩ := this
    exact ⟨z, h₂, h₁⟩
  obtain ⟨d, hd, dD⟩ := hD.inter_open_nonempty _ ((hi p).inter (lo q)) nonempty
  exact ⟨d, dD, hd⟩

/-- Step 4. Every nonempty set has a least upper bound. -/
lemma complete (lo : ∀ p : X, IsOpen (Iio p)) (hi : ∀ p : X, IsOpen (Ioi p)) {b : X}
    (last : ∀ p, p ≤ b) (S : Set X) (hS : S.Nonempty) : ∃ x, IsLUB S x := by
  by_cases largest : ∃ m, IsGreatest S m
  · obtain ⟨m, hm⟩ := largest
    exact ⟨m, hm.isLUB⟩
  by_contra none
  let R := upperBounds S
  have sub : S ⊆ Rᶜ := fun s hs r => largest ⟨s, hs, r⟩
  have eL : Rᶜ = ⋃ s ∈ S, Iio s := by
    ext y; simp [R, upperBounds]
  have eR : R = ⋃ r ∈ R, Ioi r := by
    ext y
    simp only [mem_iUnion, mem_Ioi, exists_prop]
    constructor
    · intro hy
      by_contra! h
      exact none ⟨y, hy, h⟩
    · rintro ⟨r, hr, ry⟩ s hs
      exact (hr hs).trans ry.le
  have oL : IsOpen Rᶜ := eL ▸ isOpen_biUnion fun s _ => lo s
  have oR : IsOpen R := by rw [eR]; exact isOpen_biUnion fun r _ => hi r
  obtain ⟨s, hs⟩ := hS
  obtain ⟨z, -, h₁, h₂⟩ := isPreconnected_univ (α := X) Rᶜ R oL oR
    (fun z _ => (em (z ∈ R)).symm) ⟨s, trivial, sub hs⟩ ⟨b, trivial, fun p _ => last p⟩
  exact h₁ h₂

/-- Step 5. The homeomorphism. -/
lemma homeomorphic [CompactSpace X] [SeparableSpace X] (lo : ∀ p : X, IsOpen (Iio p))
    (hi : ∀ p : X, IsOpen (Ioi p)) {a b : X} (ab : a < b) (first : ∀ p, a ≤ p)
    (last : ∀ p, p ≤ b) : Nonempty (X ≃ₜ Icc (0 : ℝ) 1) := by
  classical
  let D := range (denseSeq X)
  have : Nonempty X := ⟨a⟩
  have gap {p q : X} (pq : p < q) : ∃ d ∈ D, p < d ∧ d < q :=
    between lo hi (denseRange_denseSeq X) pq
  -- the order without its two ends
  let X' := {x : X // a < x ∧ x < b}
  have nonempty : Nonempty X' := by
    obtain ⟨d, -, h⟩ := gap ab
    exact ⟨⟨d, h⟩⟩
  obtain ⟨f, bij, mono⟩ := Line.line (X := X')
    (fun x => by
      obtain ⟨y, -, h₁, h₂⟩ := gap x.2.1
      obtain ⟨z, -, h₃, h₄⟩ := gap x.2.2
      exact ⟨⟨y, h₁, h₂.trans x.2.2⟩, ⟨z, x.2.1.trans h₃, h₄⟩, h₂, h₃⟩)
    (fun S hS hb => by
      obtain ⟨s, hs⟩ := hS
      obtain ⟨u, hu⟩ := hb
      obtain ⟨x, hx⟩ := complete lo hi last (Subtype.val '' S) ⟨s, s, hs, rfl⟩
      have xu : x ≤ u := hx.2 (by rintro _ ⟨t, ht, rfl⟩; exact hu ht)
      refine ⟨⟨x, s.2.1.trans_le (hx.1 ⟨s, hs, rfl⟩), xu.trans_lt u.2.2⟩, ?_, ?_⟩
      · exact fun t ht => hx.1 ⟨t, ht, rfl⟩
      · intro v hv
        exact hx.2 (by rintro _ ⟨t, ht, rfl⟩; exact hv ht))
    ⟨Subtype.val ⁻¹' D, (countable_range _).preimage Subtype.val_injective, fun x y xy => by
      obtain ⟨d, hd, h₁, h₂⟩ := gap (show (x : X) < y from xy)
      exact ⟨⟨d, x.2.1.trans h₁, h₂.trans y.2.2⟩, hd, h₁, h₂⟩⟩
  -- the order of the line is the order of `(0,1)`
  let g : X' → ℝ := fun x => ((orderIsoIooNegOneOne ℝ (f x) : ℝ) + 1) / 2
  have gpos (x) : 0 < g x := by
    have := (orderIsoIooNegOneOne ℝ (f x)).2.1
    simp only [g]; linarith
  have glt (x) : g x < 1 := by
    have := (orderIsoIooNegOneOne ℝ (f x)).2.2
    simp only [g]; linarith
  have gmono {x y : X'} (h : x < y) : g x < g y := by
    have : (orderIsoIooNegOneOne ℝ (f x) : ℝ) < orderIsoIooNegOneOne ℝ (f y) :=
      (orderIsoIooNegOneOne ℝ).strictMono ((mono x y).mp h)
    simp only [g]; linarith
  have gonto (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) : ∃ x, g x = t := by
    obtain ⟨x, hx⟩ := bij.2 ((orderIsoIooNegOneOne ℝ).symm ⟨2 * t - 1, by linarith, by linarith⟩)
    refine ⟨x, ?_⟩
    simp only [g, hx, OrderIso.apply_symm_apply]; ring
  -- add the ends
  let F : X → Icc (0 : ℝ) 1 := fun x =>
    if h : a < x ∧ x < b then ⟨g ⟨x, h⟩, (gpos _).le, (glt _).le⟩ else if x = a then 0 else 1
  have Fa : F a = 0 := by simp [F]
  have Fb : F b = 1 := by simp [F, ab.ne']
  have Fin (x : X') : (F x : ℝ) = g x := by simp [F, x.2]
  have cases (x : X) : x = a ∨ x = b ∨ ∃ y : X', (y : X) = x := by
    rcases (first x).eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases (last x).eq_or_lt with k | k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr ⟨⟨x, h, k⟩, rfl⟩)
  have Fmono : StrictMono F := by
    intro x y xy
    rw [← Subtype.coe_lt_coe]
    rcases cases x with rfl | rfl | ⟨x, rfl⟩ <;> rcases cases y with rfl | rfl | ⟨y, rfl⟩
    · exact absurd xy (lt_irrefl _)
    · rw [Fa, Fb]; simp
    · rw [Fa, Fin]; exact gpos y
    · exact absurd xy ab.not_gt
    · exact absurd xy (lt_irrefl _)
    · exact absurd xy (last _).not_gt
    · exact absurd xy (first _).not_gt
    · rw [Fb, Fin]; exact glt x
    · rw [Fin, Fin]; exact gmono xy
  have Fonto : Function.Surjective F := by
    intro t
    rcases t.2.1.eq_or_lt with h | h
    · exact ⟨a, Fa.trans (Subtype.ext h)⟩
    rcases t.2.2.eq_or_lt with k | k
    · exact ⟨b, Fb.trans (Subtype.ext k.symm)⟩
    · obtain ⟨x, hx⟩ := gonto t h k
      exact ⟨x, Subtype.ext ((Fin x).trans hx)⟩
  -- inverse images of the two sides of a point are the two sides of a point
  have Fcont : Continuous F := by
    refine OrderTopology.continuous_iff.mpr fun t => ?_
    obtain ⟨p, rfl⟩ := Fonto t
    constructor
    · convert hi p using 1
      ext q; exact Fmono.lt_iff_lt
    · convert lo p using 1
      ext q; exact Fmono.lt_iff_lt
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨Fmono.injective, Fonto⟩) Fcont⟩

end Ordered

/-- The interval has exactly two points that are not cut points. -/
theorem unit_ends (x : Icc (0 : ℝ) 1) : ¬ CutPoint x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    by_contra! ne
    have h := not_not.mp h
    exact h.Icc_subset (a := 0) (b := 1) ne.1.symm ne.2.symm ⟨x.2.1, x.2.2⟩ rfl
  · rintro (rfl | rfl)
    · have : ({0}ᶜ : Set (Icc (0 : ℝ) 1)) = Ioi 0 := by
        ext y; exact ⟨fun h => lt_of_le_of_ne (α := Icc (0 : ℝ) 1) y.2.1 (Ne.symm h), fun h => ne_of_gt h⟩
      exact not_not.mpr (this ▸ isPreconnected_Ioi)
    · have : ({1}ᶜ : Set (Icc (0 : ℝ) 1)) = Iio 1 := by
        ext y; exact ⟨fun h => lt_of_le_of_ne (α := Icc (0 : ℝ) 1) y.2.2 h, fun h => ne_of_lt h⟩
      exact not_not.mpr (this ▸ isPreconnected_Iio)

/-- top.characterisations.interval.proof. A continuum with exactly two points that are not cut
points is homeomorphic to `[0,1]`. A continuum with more than one point has at least two such points,
and `[0,1]` has exactly two. -/
theorem interval :
    (∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [MetrizableSpace X],
      ({x : X | ¬ CutPoint x}.encard = 2 → Nonempty (X ≃ₜ Icc (0 : ℝ) 1)) ∧
      (Nontrivial X → 2 ≤ {x : X | ¬ CutPoint x}.encard)) ∧
    {x : Icc (0 : ℝ) 1 | ¬ CutPoint x}.encard = 2 := by
  refine ⟨fun X _ _ _ _ => ⟨fun two => ?_, fun nontrivial => ?_⟩, ?_⟩
  · obtain ⟨a, b, ab, e⟩ := encard_eq_two.mp two
    have ends (x : X) : ¬ CutPoint x ↔ x = a ∨ x = b := by
      have : x ∈ {x : X | ¬ CutPoint x} ↔ x ∈ ({a, b} : Set X) := by rw [e]
      simpa using this
    obtain ⟨A, B, h⟩ := exists_cuts ab ends
    have sep : SeparableSpace X := by
      let := metrizableSpaceMetric X
      infer_instance
    let := h.order
    have right (p : X) : Ioi p = B p := by ext q; exact h.mem_iff
    refine homeomorphic (fun p => h.openLeft p) (fun p => right p ▸ h.openRight p)
      (h.first b ab.symm) (fun p => ?_) (fun p => ?_)
    · by_cases e : p = a
      · exact e.ge
      · exact le_of_lt (h.first p e)
    · by_cases e : p = b
      · exact e.le
      · exact le_of_lt (h.mem_iff.mpr (h.last p e))
  · obtain ⟨p, q, ne, hp, hq⟩ := NonCut.nonCut.2 nontrivial
    rw [← encard_pair ne]
    exact encard_le_encard (by rintro _ (rfl | rfl) <;> assumption)
  · have : {x : Icc (0 : ℝ) 1 | ¬ CutPoint x} = {0, 1} := by
      ext x; simpa using unit_ends x
    rw [this]; exact encard_pair zero_ne_one

end Arche.Lessons.Recognition.Interval
