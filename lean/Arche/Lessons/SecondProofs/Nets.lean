import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Bases
import Mathlib.Order.Zorn
import Mathlib.Order.Directed
import Mathlib.Tactic
noncomputable section
namespace Arche.Lessons.SecondProofs.Nets
open Set
universe u

/-- A point `x` is a cluster point of the net `η` if the net comes back to every open set
containing `x` after every index. -/
def ClusterPoint {N X : Type*} [Preorder N] [TopologicalSpace X] (η : N → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ n, ∃ m, n ≤ m ∧ η m ∈ U

/-- Step 1. A space in which every net has a cluster point is compact. -/
lemma step1 {X : Type u} [TopologicalSpace X]
    (H : ∀ (N : Type u) [Preorder N] [IsDirectedOrder N] [Nonempty N] (η : N → X),
      ∃ x, ClusterPoint η x) : CompactSpace X := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} C oC cover => ?_⟩
  by_contra! none
  -- For each finite part of the covering choose a point outside it.
  have out : ∀ n : Finset ι, ∃ x, x ∉ ⋃ i ∈ n, C i := fun n => by
    obtain ⟨x, -, hx⟩ := not_subset.mp (none n)
    exact ⟨x, hx⟩
  choose η hη using out
  obtain ⟨x, hx⟩ := H (Finset ι) η
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover (mem_univ x))
  obtain ⟨m, hm, hU⟩ := hx (C i) (oC i) hi {i}
  exact hη m (mem_iUnion₂.mpr ⟨i, hm (Finset.mem_singleton_self i), hU⟩)

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
variable {N : Type*} [Preorder N]

/-- The net `η_J` of the restrictions to the coordinates in `J`. -/
def part (η : N → ∀ i, X i) (J : Set I) (n : N) : ∀ i : J, X i := fun i => η n i

/-- The set `𝒫` of the pairs `(J, g)` in which `g` is a cluster point of `η_J`. -/
structure Partial (η : N → ∀ i, X i) where
  J : Set I
  g : ∀ i : J, X i
  cluster : ClusterPoint (part η J) g

/-- `(J, g) ≤ (J', g')` if `J ⊆ J'` and `g'` restricts to `g`. -/
instance (η : N → ∀ i, X i) : Preorder (Partial η) where
  le p q := ∃ h : p.J ⊆ q.J, ∀ i (hi : i ∈ p.J), q.g ⟨i, h hi⟩ = p.g ⟨i, hi⟩
  le_refl p := ⟨subset_rfl, fun _ _ => rfl⟩
  le_trans p q r := fun ⟨h, e⟩ ⟨h', e'⟩ =>
    ⟨h.trans h', fun i hi => (e' i (h hi)).trans (e i hi)⟩

/-- Step 2. Every chain in `𝒫` has an upper bound. -/
lemma step2 [Nonempty N] (η : N → ∀ i, X i) (c : Set (Partial η)) (hc : IsChain (· ≤ ·) c) :
    BddAbove c := by
  classical
  rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · -- The empty chain: the product over no coordinates has one point.
    refine ⟨⟨∅, fun i => i.2.elim, fun U _ hU n => ⟨n, le_rfl, ?_⟩⟩, fun _ h => h.elim⟩
    rw [show part η ∅ n = fun i : (∅ : Set I) => i.2.elim from funext fun i => i.2.elim]
    exact hU
  -- The common extension.
  let J : Set I := {i | ∃ p ∈ c, i ∈ p.J}
  choose f fc fJ using fun i : J => i.2
  let g : ∀ i : J, X i := fun i => (f i).g ⟨i, fJ i⟩
  have agree : ∀ p (hp : p ∈ c) i (hi : i ∈ p.J), g ⟨i, p, hp, hi⟩ = p.g ⟨i, hi⟩ := by
    intro p hp i hi
    rcases hc.total (fc ⟨i, p, hp, hi⟩) hp with ⟨_, e⟩ | ⟨_, e⟩
    · exact (e i _).symm
    · exact e i hi
  refine ⟨⟨J, g, fun U oU gU n => ?_⟩, fun p hp => ⟨fun i hi => ⟨p, hp, hi⟩, agree p hp⟩⟩
  -- Open conditions on finitely many coordinates.
  obtain ⟨F, u, hu, sub⟩ := isOpen_pi_iff.mp oU g gU
  -- All these coordinates lie in one member of the chain.
  have one : ∃ p ∈ c, ∀ i ∈ F, (i : I) ∈ p.J := by
    clear hu sub
    induction F using Finset.induction_on with
    | empty => exact ⟨p₀, hp₀, by simp⟩
    | insert a F _ ih =>
      obtain ⟨p, hp, h⟩ := ih
      rcases hc.total hp (fc a) with ⟨s, -⟩ | ⟨s, -⟩
      · refine ⟨f a, fc a, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact fJ i
        · exact s (h i hi)
      · refine ⟨p, hp, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact s (fJ i)
        · exact h i hi
  obtain ⟨p, hp, hF⟩ := one
  obtain ⟨m, hm, h⟩ := p.cluster
    (⋂ i : F, (fun y : ∀ i : p.J, X i => y ⟨i.1, hF i.1 i.2⟩) ⁻¹' u i.1)
    (isOpen_iInter_of_finite fun i => (hu i.1 i.2).1.preimage
      (continuous_apply (⟨i.1, hF i.1 i.2⟩ : p.J)))
    (mem_iInter.mpr fun i => by
      have := (hu i.1 i.2).2
      rw [show i.1 = ⟨i.1.1, p, hp, hF i.1 i.2⟩ from rfl, agree p hp] at this
      exact this) n
  exact ⟨m, hm, sub fun i hi => mem_iInter.mp h ⟨i, hi⟩⟩

/-- A partial point on `J` and a value at `k` together. -/
def glue {J : Set I} {k : I} (p : (∀ i : J, X i) × X k) : ∀ i : (insert k J : Set I), X i :=
  fun i => by
    classical
    exact if h : i.1 = k then cast (congrArg X h.symm) p.2 else p.1 ⟨i.1, i.2.resolve_left h⟩

lemma glue_continuous {J : Set I} {k : I} :
    Continuous (glue : (∀ i : J, X i) × X k → ∀ i : (insert k J : Set I), X i) := by
  refine continuous_pi fun ⟨i, hi⟩ => ?_
  by_cases h : i = k
  · subst h; simpa [glue] using continuous_snd
  · simp only [glue, h, dite_false]
    exact (continuous_apply _).comp continuous_fst

omit [∀ i, TopologicalSpace (X i)] [Preorder N] in
lemma glue_part (η : N → ∀ i, X i) (J : Set I) (k : I) (m : N) :
    glue (part η J m, η m k) = part η (insert k J) m := by
  funext ⟨i, hi⟩
  by_cases h : i = k
  · subst h; simp [glue, part]
  · simp [glue, h, part]

/-- Step 3. A cluster point over the coordinates `J` can be extended to one more coordinate. -/
lemma step3 [IsDirectedOrder N] [Nonempty N] (η : N → ∀ i, X i) {J : Set I} {g : ∀ i : J, X i}
    (hg : ClusterPoint (part η J) g) {k : I} [CompactSpace (X k)] :
    ∃ x : X k, ClusterPoint (part η (insert k J)) (glue (g, x)) := by
  classical
  let A : N × {V : Set (∀ i : J, X i) // IsOpen V ∧ g ∈ V} → Set (X k) :=
    fun a => {x | ∃ m, a.1 ≤ m ∧ part η J m ∈ a.2.1 ∧ η m k = x}
  have ne : ∀ a, (A a).Nonempty := by
    rintro ⟨n, V, oV, gV⟩
    obtain ⟨m, hm, h⟩ := hg V oV gV n
    exact ⟨_, m, hm, h, rfl⟩
  -- Any finitely many closures have a common point.
  have fin : ∀ s : Finset _, (⋂ a ∈ s, closure (A a)).Nonempty := by
    intro s
    obtain ⟨n, hn⟩ := (s.image Prod.fst).exists_le
    obtain ⟨x, m, hm, h, rfl⟩ := ne ⟨n, ⋂ a ∈ s, a.2.1, isOpen_biInter_finset fun a _ => a.2.2.1,
      mem_iInter₂.mpr fun a _ => a.2.2.2⟩
    refine ⟨η m k, mem_iInter₂.mpr fun a ha => subset_closure ⟨m, ?_, ?_, rfl⟩⟩
    · exact (hn a.1 (Finset.mem_image_of_mem _ ha)).trans hm
    · exact mem_iInter₂.mp h a ha
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty (fun a => isClosed_closure (s := A a)) fin
  refine ⟨x, fun U oU hU n => ?_⟩
  -- The sets `V × W` are a base at the new point.
  obtain ⟨V, W, oV, oW, gV, xW, sub⟩ :=
    isOpen_prod_iff.mp (oU.preimage glue_continuous) g x hU
  obtain ⟨_, hW, m, hm, hV, rfl⟩ :=
    mem_closure_iff.mp (mem_iInter.mp hx (n, ⟨V, oV, gV⟩)) W oW xW
  refine ⟨m, hm, ?_⟩
  rw [← glue_part]
  exact sub ⟨hV, hW⟩

/-- Step 4, first part. Every net in a product of compact spaces has a cluster point. -/
lemma step4 [IsDirectedOrder N] [Nonempty N] [∀ i, CompactSpace (X i)] (η : N → ∀ i, X i) :
    ∃ x, ClusterPoint η x := by
  classical
  obtain ⟨⟨J, g, hg⟩, max⟩ := zorn_le (step2 η)
  have full : ∀ k, k ∈ J := by
    intro k
    by_contra hk
    obtain ⟨x, hx⟩ := step3 η hg (k := k)
    refine hk ((max (b := ⟨insert k J, glue (g, x), hx⟩) ⟨subset_insert k J, ?_⟩).1
      (mem_insert k J))
    intro i hi
    have : i ≠ k := by rintro rfl; exact hk hi
    simp [glue, this]
  refine ⟨fun i => g ⟨i, full i⟩, fun U oU hU n => ?_⟩
  exact hg ((fun (y : ∀ i : J, X i) (i : I) => y ⟨i, full i⟩) ⁻¹' U)
    (oU.preimage (by fun_prop)) hU n

/-- top.compact.tychonoff.proof-by-nets. A product of compact spaces is compact, for any family
of factors; and the open sets of the product are the unions of finite intersections of preimages
of open sets under the projections. -/
theorem tychonoff {I : Type*} (X : I → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] :
    CompactSpace (∀ i, X i) ∧
    ∀ O : Set (∀ i, X i), IsOpen O ↔ ∃ S : Set (Set (∀ i, X i)), O = ⋃₀ S ∧
      ∀ B ∈ S, ∃ (F : Finset I) (U : ∀ i, Set (X i)), (∀ i ∈ F, IsOpen (U i)) ∧
        B = ⋂ i ∈ F, (fun x => x i) ⁻¹' U i := by
  refine ⟨step1 fun N _ _ _ η => step4 η, fun O => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨S, hS, e⟩ := (isTopologicalBasis_pi fun i =>
      TopologicalSpace.isTopologicalBasis_opens (α := X i)).open_eq_sUnion h
    refine ⟨S, e, fun B hB => ?_⟩
    obtain ⟨U, F, hU, rfl⟩ := hS hB
    exact ⟨F, U, hU, Set.pi_def _ _⟩
  · rintro ⟨S, rfl, h⟩
    refine isOpen_sUnion fun B hB => ?_
    obtain ⟨F, U, hU, rfl⟩ := h B hB
    exact isOpen_biInter_finset fun i hi => (hU i hi).preimage (continuous_apply i)

end Arche.Lessons.SecondProofs.Nets
