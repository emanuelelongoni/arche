import Arche.Lessons.First.G1Between.Partition

set_option autoImplicit false

namespace Arche.Developments.SeaAndGarden.Claim2

open Arche.Lessons.First.G1Between.Partition

/-!
Certificate for the claim `m2` of `dev.geo.between.wall.sea-and-garden`, stated in the section
"Paint every point". The space `X` is any affine space over any ordered field `K`. Segments and
convex sets are those of the certificate of `geo.between.partition`.
-/

section
variable (K : Type*) {V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddTorsor V X]

/-- The sets among which one looks for the red set: the convex sets that contain `A` and have no
common point with `B`. -/
def Red (A B : Set X) : Set (Set X) := {C | IsConvex K C ∧ A ⊆ C ∧ C ∩ B = ∅}

/-- `C` cannot be made larger: it is one of these sets, and it lies in no larger one. -/
def IsMaximal (A B C : Set X) : Prop := C ∈ Red K A B ∧ ∀ C' ∈ Red K A B, C ⊆ C' → C' = C

/-- The union of a chain that is not empty. -/
theorem union_mem {A B : Set X} {c : Set (Set X)} (hc : c ⊆ Red K A B) (hne : c.Nonempty)
    (hchain : IsChain (· ⊆ ·) c) : ⋃₀ c ∈ Red K A B := by
  refine ⟨?_, ?_, ?_⟩
  · -- two points of the union lie already in one of the sets
    rintro P ⟨S, hS, hP⟩ Q ⟨T, hT, hQ⟩
    rcases hchain.total hS hT with h | h
    · exact ((hc hT).1 P (h hP) Q hQ).trans (Set.subset_sUnion_of_mem hT)
    · exact ((hc hS).1 P hP Q (h hQ)).trans (Set.subset_sUnion_of_mem hS)
  · obtain ⟨S, hS⟩ := hne
    exact (hc hS).2.1.trans (Set.subset_sUnion_of_mem hS)
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro P ⟨⟨S, hS, hP⟩, hB⟩
    exact Set.eq_empty_iff_forall_notMem.1 (hc hS).2.2 P ⟨hP, hB⟩

open Classical in
/-- One point after the other, in the order `e 0, e 1, ...`: begin with `A`; in the step `k` add the
point `e k` with everything that this makes necessary, that is, take the convex hull, unless that
would touch `B`. -/
noncomputable def grow (A B : Set X) (e : ℕ → X) : ℕ → Set X
  | 0 => A
  | k + 1 => if conv K (grow A B e k ∪ {e k}) ∩ B = ∅ then conv K (grow A B e k ∪ {e k})
      else grow A B e k

theorem subset_hull (S : Set X) : S ⊆ conv K S := fun _ hP _ hC => hC.2 hP

theorem hull_convex (S : Set X) : IsConvex K (conv K S) := fun P hP Q hQ _ hR C hC =>
  hC.1 P (hP C hC) Q (hQ C hC) hR

theorem grow_le_succ (A B : Set X) (e : ℕ → X) (k : ℕ) : grow K A B e k ⊆ grow K A B e (k + 1) := by
  rw [grow]
  split_ifs
  · exact Set.subset_union_left.trans (subset_hull K _)
  · exact subset_rfl

theorem grow_mono (A B : Set X) (e : ℕ → X) : Monotone (grow K A B e) :=
  monotone_nat_of_le_succ (grow_le_succ K A B e)

/-- Each step gives a convex set that contains `A` and does not touch `B`. -/
theorem grow_mem {A B : Set X} (hA : IsConvex K A) (hAB : A ∩ B = ∅) (e : ℕ → X) (k : ℕ) :
    grow K A B e k ∈ Red K A B := by
  induction k with
  | zero => exact ⟨hA, subset_rfl, hAB⟩
  | succ k ih =>
    have hs := ih.2.1.trans (grow_le_succ K A B e k)
    rw [grow] at hs ⊢
    split_ifs at hs ⊢ with h
    · exact ⟨hull_convex K _, hs, h⟩
    · exact ih

/-- If every point has its turn, the union of the steps cannot be made larger. For a larger set `C'`
and a point `e k` of it, the hull that was tried in the step `k` lies in `C'`. So it does not touch
`B`, and `e k` was added. Zorn's lemma is not used. -/
theorem grow_maximal {A B : Set X} (hA : IsConvex K A) (hAB : A ∩ B = ∅) {e : ℕ → X}
    (he : Function.Surjective e) : IsMaximal K A B (⋃ k, grow K A B e k) := by
  constructor
  · rw [← Set.sUnion_range]
    refine union_mem K (Set.range_subset_iff.2 (grow_mem K hA hAB e)) (Set.range_nonempty _) ?_
    exact (grow_mono K A B e).isChain_range
  · refine fun C' hC' hsub => Set.Subset.antisymm (fun P hP => ?_) hsub
    obtain ⟨k, rfl⟩ := he P
    have hh : conv K (grow K A B e k ∪ {e k}) ⊆ C' := Set.sInter_subset_of_mem
      ⟨hC'.1, Set.union_subset ((Set.subset_iUnion _ k).trans hsub) (Set.singleton_subset_iff.2 hP)⟩
    have h0 : conv K (grow K A B e k ∪ {e k}) ∩ B = ∅ :=
      Set.subset_empty_iff.1 ((Set.inter_subset_inter_left B hh).trans hC'.2.2.subset)
    refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
    rw [grow, ite_eq_left h0]
    exact subset_hull K _ (Or.inr rfl)

end

/-- The claim `m2`. -/
theorem certificate (K V X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V X] (A B : Set X) :
    -- the union of a chain of such sets, not empty, is such a set
    (∀ c : Set (Set X), c ⊆ Red K A B → c.Nonempty → IsChain (· ⊆ ·) c → ⋃₀ c ∈ Red K A B) ∧
    -- if `A` is convex and has no common point with `B`, there is a maximal such set
    (IsConvex K A → A ∩ B = ∅ → ∃ C, IsMaximal K A B C) ∧
    -- if `C` is maximal and not empty, each point `P` outside `C` has a point `D` of `C` such that
    -- the segment `[P, D]` meets `B`
    (∀ C, IsMaximal K A B C → C.Nonempty → ∀ P, P ∉ C → ∃ D ∈ C, (seg K P D ∩ B).Nonempty) ∧
    -- if the space is countable, there is a list `e` in which every point occurs, ...
    (Countable X → ∃ e : ℕ → X, Function.Surjective e) ∧
    -- ... and for each such list one point after the other gives a maximal set
    (IsConvex K A → A ∩ B = ∅ → ∀ e : ℕ → X, Function.Surjective e →
      (∀ k, grow K A B e k ∈ Red K A B ∧ grow K A B e k ⊆ grow K A B e (k + 1)) ∧
      IsMaximal K A B (⋃ k, grow K A B e k)) := by
  refine ⟨fun c => union_mem K, fun hA hAB => ?_, fun C ⟨hC, hmax⟩ hne P hP => ?_,
    fun _ => exists_surjective_nat X, fun hA hAB e he =>
      ⟨fun k => ⟨grow_mem K hA hAB e k, grow_le_succ K A B e k⟩, grow_maximal K hA hAB he⟩⟩
  · obtain ⟨C, hC, hmax⟩ := step1 hA hAB
    exact ⟨C, hC, fun C' h => hmax C' h.1 h.2.1 h.2.2⟩
  · exact step2 hC.1 hC.2.1 hne (fun C' h1 h2 h3 => hmax C' ⟨h1, h2, h3⟩) hP

end Arche.Developments.SeaAndGarden.Claim2
