import Arche.Lessons.Dynamics.Entropy

namespace Arche.Lessons.Astra.TopSymbols1.Itinerary

open Arche.Lessons.Dynamics.Entropy Set Function Filter Topology
variable {X : Type*} {k : ℕ} (T : X → X) (P : Fin k → Set X)

def follows (a : ℕ → Fin k) (x : X) : Prop := ∀ n : ℕ, T^[n] x ∈ P (a n)
def wordsOf : Set (ℕ → Fin k) := {a | ∃ x, follows T P a x}
def K (a : ℕ → Fin k) (N : ℕ) : Set X := {x | ∀ n < N, T^[n] x ∈ P (a n)}

private theorem advance {a : ℕ → Fin k} {x : X} (h : follows T P a x) :
    follows T P (shift a) (T x) := fun n => h (n + 1)

private theorem coded (cover : ∀ x, ∃ i, x ∈ P i) (x : X) : ∃ a, follows T P a x := by
  choose i hi using cover
  exact ⟨fun n => i (T^[n] x), fun n => hi _⟩

/-- An orbit meeting two parts has two different words. -/
theorem overlap (cover : ∀ x, ∃ i, x ∈ P i) (x : X) (n : ℕ) (i j : Fin k)
    (ne : i ≠ j) (hi : T^[n] x ∈ P i) (hj : T^[n] x ∈ P j) :
    ∃ a b, follows T P a x ∧ follows T P b x ∧ a ≠ b := by
  obtain ⟨a,ha⟩ := coded T P cover x
  have replace (r : Fin k) (hr : T^[n] x ∈ P r) : follows T P (update a n r) x := by
    intro m
    by_cases h : m = n
    · simpa [h] using hr
    · simpa [h] using ha m
  exact ⟨_,_,replace i hi,replace j hj,fun e => ne (by simpa using congrFun e n)⟩

variable [MetricSpace X] [CompactSpace X]

/-- Step 1. Approximate a word by agreeing on longer and longer prefixes. -/
private theorem closed_words (hT : Continuous T) (hP : ∀ i, IsClosed (P i)) :
    IsClosed (wordsOf T P) := by
  apply isClosed_of_closure_subset
  intro a ha
  have closed (N : ℕ) : IsClosed (K T P a N) := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      (hP (a n)).preimage (hT.iterate n)
  have nonempty (N : ℕ) : (K T P a N).Nonempty := by
    obtain ⟨b,hb,x,hx⟩ := mem_closure_iff.mp ha _ (PiNat.isOpen_cylinder (fun _ => Fin k) a N)
      (PiNat.self_mem_cylinder a N)
    exact ⟨x, fun n hn => by rw [← PiNat.mem_cylinder_iff.mp hb n hn]; exact hx n⟩
  have decreasing (N : ℕ) : K T P a (N+1) ⊆ K T P a N :=
    fun _ h n hn => h n (Nat.lt_succ_of_lt hn)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ decreasing nonempty (closed 0).isCompact closed
  exact ⟨x,fun n => mem_iInter.mp hx (n+1) n (Nat.lt_succ_self n)⟩

theorem certificate [Nonempty X] (hT : Continuous T) (hP : ∀ i, IsClosed (P i))
    (cover : ∀ x, ∃ i, x ∈ P i) :
    IsClosed (wordsOf T P) ∧ (wordsOf T P).Nonempty ∧
    ∃ s : MapsTo shift (wordsOf T P) (wordsOf T P), Continuous (σ s) ∧
      ((∀ a : wordsOf T P, Tendsto (fun N => Metric.diam (K T P a N)) atTop (𝓝 0)) →
        ∃ π : wordsOf T P → X, (∀ a x, follows T P a.val x ↔ x = π a) ∧
          Surjective π ∧ Semiconj π (σ s) T ∧ Continuous π ∧
          (Pairwise (fun i j => Disjoint (P i) (P j)) → Injective π)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a,ha⟩ := coded T P cover x
  have s : MapsTo shift (wordsOf T P) (wordsOf T P) := by
    rintro a ⟨x,hx⟩
    exact ⟨T x,advance T P hx⟩
  refine ⟨closed_words T P hT hP,⟨a,x,ha⟩,s,?_,?_⟩
  · have hc : Continuous (fun b : wordsOf T P => shift b.val) := by
      exact continuous_pi fun i => (continuous_apply (A := fun _ => Fin k) (i+1)).comp continuous_subtypeVal
    exact hc.subtype_mk _
  -- Step 2. A realized word determines exactly one point.
  intro shrink
  choose π hπ using (fun a : wordsOf T P => show ∃ x, follows T P a.val x from a.property)
  have close (a : wordsOf T P) (N : ℕ) {y : X} (hy : y ∈ K T P a N) :
      dist y (π a) ≤ Metric.diam (K T P a N) :=
    Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
      hy (fun n _ => hπ a n)
  have unique (a : wordsOf T P) (y : X) : follows T P a.val y ↔ y = π a := by
    refine ⟨fun h => dist_le_zero.mp ?_,fun e => e.symm ▸ hπ a⟩
    exact ge_of_tendsto (shrink a) (Eventually.of_forall fun N => close a N (fun n _ => h n))
  refine ⟨π,unique,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨b,hb⟩ := coded T P cover y
    exact ⟨⟨b,y,hb⟩, ((unique ⟨b,y,hb⟩ y).mp hb).symm⟩
  · intro b
    exact ((unique (σ s b) _).mp (advance T P (hπ b))).symm
  · -- Step 3. Agreement on a sufficiently long prefix bounds the distance.
    refine continuous_iff_continuousAt.mpr fun b => Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := ((shrink b).eventually (gt_mem_nhds hε)).exists
    have cyl := (PiNat.isOpen_cylinder (fun _ => Fin k) b.val N).preimage
      (continuous_subtypeVal (p := fun v => v ∈ wordsOf T P))
    filter_upwards [cyl.mem_nhds (show b ∈ _ from PiNat.self_mem_cylinder b.val N)] with c hc
    apply lt_of_le_of_lt (close b N _) hN
    intro n hn
    rw [← PiNat.mem_cylinder_iff.mp (show c.val ∈ PiNat.cylinder b.val N from hc) n hn]
    exact hπ c n
  · intro disj b c e
    apply Subtype.ext
    funext n
    by_contra ne
    exact Set.disjoint_left.mp (disj ne) (hπ b n) (by rw [e]; exact hπ c n)

example : wordsOf (id : Unit → Unit) (fun _ : Fin 1 => univ) = univ := by
  exact eq_univ_of_forall (fun _ => ⟨(), fun _ => trivial⟩)

example : (0 : ℕ) ∉ K id (fun i : Fin 2 => {i.val}) (fun _ => 1) 1 := by
  intro h
  exact Nat.zero_ne_one (h 0 (by decide))

end Arche.Lessons.Astra.TopSymbols1.Itinerary
