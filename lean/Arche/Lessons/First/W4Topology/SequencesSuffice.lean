import Arche.Lessons.First.W4Topology.AtAPoint
import Arche.Lessons.First.W4Topology.Products
import Arche.Lessons.First.W4Topology.Touching
import Mathlib.Data.Set.Countable

set_option autoImplicit false

/-!
Sequences in first countable spaces: they find closures, closed sets and continuity at a point. The
convergence of a sequence is `Products.ConvergesTo`, with open sets. Mathlib's filters `𝓝 x` and its
class `FirstCountableTopology` are not used.
-/

namespace Arche.Lessons.First.W4Topology.SequencesSuffice

open Set Topology Neighbourhoods AtAPoint Products

universe u v

variable {X : Type u}

/-- A local base at `x`: open sets that contain `x`, one of them inside each open set around `x`. -/
def IsLocalBase (t : TopologicalSpace X) (x : X) (𝓑 : Set (Set X)) : Prop :=
  (∀ B ∈ 𝓑, IsOpen[t] B ∧ x ∈ B) ∧ ∀ U, IsOpen[t] U → x ∈ U → ∃ B ∈ 𝓑, B ⊆ U

/-- There is a finite or countably infinite local base at `x`. -/
def HasCountableLocalBase (t : TopologicalSpace X) (x : X) : Prop :=
  ∃ 𝓑 : Set (Set X), 𝓑.Countable ∧ IsLocalBase t x 𝓑

/-- Each point has a countable local base. -/
def IsFirstCountable (t : TopologicalSpace X) : Prop := ∀ x, HasCountableLocalBase t x

/-- Step 1: a decreasing local base `V 0 ⊇ V 1 ⊇ …`; if `a n ∈ V n` for all `n`, then `a` converges
to `x`. -/
theorem decreasing [t : TopologicalSpace X] {x : X} (h : HasCountableLocalBase t x) :
    ∃ V : ℕ → Set X, IsLocalBase t x (range V) ∧ (∀ m n, m ≤ n → V n ⊆ V m) ∧
      ∀ a : ℕ → X, (∀ n, a n ∈ V n) → ConvergesTo a x := by
  obtain ⟨𝓑, hc, hB, hU⟩ := h
  -- the local base is not empty, so it can be listed, if necessary with repetitions
  obtain ⟨B₀, hB₀, _⟩ := hU univ isOpen_univ trivial
  obtain ⟨B, rfl⟩ := hc.exists_eq_range ⟨B₀, hB₀⟩
  have small : ∀ n, ⋂ k ∈ Iic n, B k ⊆ B n := fun n => biInter_subset_of_mem (mem_Iic.2 le_rfl)
  have mono : ∀ m n, m ≤ n → ⋂ k ∈ Iic n, B k ⊆ ⋂ k ∈ Iic m, B k := fun m n hmn =>
    biInter_subset_biInter_left (Iic_subset_Iic.2 hmn)
  refine ⟨fun n => ⋂ k ∈ Iic n, B k, ⟨?_, ?_⟩, mono, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(finite_Iic n).isOpen_biInter fun k _ => (hB _ ⟨k, rfl⟩).1,
      mem_iInter₂.2 fun k _ => (hB _ ⟨k, rfl⟩).2⟩
  · intro U hUo hx
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hU U hUo hx
    exact ⟨_, ⟨N, rfl⟩, (small N).trans hN⟩
  · intro a ha U hUo hx
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hU U hUo hx
    exact ⟨N, fun n hn => hN (small N (mono N n hn (ha n)))⟩

/-- Step 2, the direction that holds in every space. -/
theorem mem_closure_of_seq [TopologicalSpace X] {A : Set X} {x : X} {a : ℕ → X}
    (ha : ∀ n, a n ∈ A) (hx : ConvergesTo a x) : x ∈ closure A := by
  refine (Touching.mem_closure_iff A x).2 ?_
  rintro M ⟨U, hU, hxU, hUM⟩
  obtain ⟨N, hN⟩ := hx U hU hxU
  exact ⟨a N, hUM (hN N le_rfl), ha N⟩

/-- Step 2: the closure, at a point with a countable local base. -/
theorem mem_closure_iff_seq [t : TopologicalSpace X] {x : X} (h : HasCountableLocalBase t x)
    (A : Set X) : x ∈ closure A ↔ ∃ a : ℕ → X, (∀ n, a n ∈ A) ∧ ConvergesTo a x := by
  constructor
  · intro hx
    obtain ⟨V, hV, _, hlim⟩ := decreasing h
    have meets : ∀ n, (V n ∩ A).Nonempty := fun n =>
      (Touching.mem_closure_iff A x).1 hx (V n)
        ⟨V n, (hV.1 _ ⟨n, rfl⟩).1, (hV.1 _ ⟨n, rfl⟩).2, Subset.rfl⟩
    choose a ha using meets
    exact ⟨a, fun n => (ha n).2, hlim a fun n => (ha n).1⟩
  · rintro ⟨a, ha, hx⟩
    exact mem_closure_of_seq ha hx

/-- Step 3, the direction that holds in every space. -/
theorem seq_of_contAt [t : TopologicalSpace X] {Y : Type v} [s : TopologicalSpace Y] {f : X → Y}
    {x : X} (hf : ContAt t s f x) {a : ℕ → X} (ha : ConvergesTo a x) :
    ConvergesTo (fun n => f (a n)) (f x) := by
  intro V hV hx
  obtain ⟨U, hU, hxU, hUV⟩ := hf V ⟨V, hV, hx, Subset.rfl⟩
  obtain ⟨N, hN⟩ := ha U hU hxU
  exact ⟨N, fun n hn => hUV (hN n hn)⟩

/-- Step 3: continuity at a point with a countable local base. -/
theorem contAt_iff_seq [t : TopologicalSpace X] {x : X} (h : HasCountableLocalBase t x)
    {Y : Type v} [s : TopologicalSpace Y] (f : X → Y) :
    ContAt t s f x ↔
      ∀ a : ℕ → X, ConvergesTo a x → ConvergesTo (fun n => f (a n)) (f x) := by
  constructor
  · exact fun hf a ha => seq_of_contAt hf ha
  · intro hseq
    by_contra hf
    obtain ⟨V, hV, _, hlim⟩ := decreasing h
    -- an open set `W` around `f x` whose inverse image contains no `V n`
    have bad : ∃ W, IsOpen W ∧ f x ∈ W ∧ ∀ n, ¬ V n ⊆ f ⁻¹' W := by
      by_contra! hno
      refine hf ?_
      rintro N ⟨W, hW, hxW, hWN⟩
      obtain ⟨n, hn⟩ := hno W hW hxW
      exact ⟨V n, (hV.1 _ ⟨n, rfl⟩).1, (hV.1 _ ⟨n, rfl⟩).2, hn.trans (preimage_mono hWN)⟩
    obtain ⟨W, hW, hxW, hn⟩ := bad
    choose a ha haW using fun n => not_subset.1 (hn n)
    obtain ⟨N, hN⟩ := hseq a (hlim a ha) W hW hxW
    exact haW N (hN N le_rfl)

/-- Step 4: closed sets. -/
theorem isClosed_iff_seq [t : TopologicalSpace X] (h : IsFirstCountable t) (A : Set X) :
    IsClosed A ↔ ∀ (a : ℕ → X) (x : X), (∀ n, a n ∈ A) → ConvergesTo a x → x ∈ A := by
  rw [Touching.closed_iff]
  constructor
  · intro hA a x ha hx
    rw [← hA]
    exact (mem_closure_iff_seq (h x) A).2 ⟨a, ha, hx⟩
  · intro hA
    refine Subset.antisymm (fun x hx => ?_) (Touching.closure_isLeast A).1.2
    obtain ⟨a, ha, hax⟩ := (mem_closure_iff_seq (h x) A).1 hx
    exact hA a x ha hax

/-- Certifies `top.filters.first-countable.proof`. In a first countable space: (a) the points of the
closure are the limits of sequences of points of the set; (b) continuity at a point is tested by
sequences; (c) a set is closed if and only if it contains the limits of its sequences. -/
theorem first_countable {X : Type u} [t : TopologicalSpace X] (h : IsFirstCountable t) :
    (∀ (A : Set X) (x : X),
      x ∈ closure A ↔ ∃ a : ℕ → X, (∀ n, a n ∈ A) ∧ ConvergesTo a x) ∧
    (∀ (Y : Type v) [s : TopologicalSpace Y] (f : X → Y) (x : X),
      ContAt t s f x ↔
        ∀ a : ℕ → X, ConvergesTo a x → ConvergesTo (fun n => f (a n)) (f x)) ∧
    ∀ A : Set X,
      IsClosed A ↔ ∀ (a : ℕ → X) (x : X), (∀ n, a n ∈ A) → ConvergesTo a x → x ∈ A :=
  ⟨fun A x => mem_closure_iff_seq (h x) A, fun _ _ f x => contAt_iff_seq (h x) f,
    isClosed_iff_seq h⟩

end Arche.Lessons.First.W4Topology.SequencesSuffice
