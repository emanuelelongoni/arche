import Arche.Lessons.Next.N4Functions.NormalTests
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Sequences
import Mathlib.Data.Nat.Nth

/-!
A metric space is compact exactly if its continuous functions are bounded. In a space that is not
compact, values can be prescribed on a sequence that has no convergent subsequence.
-/

namespace Arche.Lessons.Next.N4Functions.BoundedCompact
open Set Filter Topology

universe u
variable {X : Type u} [MetricSpace X]

/-- No subsequence of `s` converges. -/
def Nowhere (s : ℕ → X) : Prop := ∀ (p : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (s ∘ φ) atTop (𝓝 p)

/-- The equivalence of the forms of compactness gives a sequence without a convergent subsequence. -/
lemma exists_nowhere (h : ¬ CompactSpace X) : ∃ s : ℕ → X, Nowhere s := by
  rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact] at h
  simp only [IsSeqCompact, mem_univ, forall_const, true_and] at h
  push Not at h
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun p φ hφ => hs p φ hφ⟩

/-- No point occurs infinitely often. -/
lemma finite_fibre {s : ℕ → X} (hs : Nowhere s) (p : X) : {n | s n = p}.Finite := by
  by_contra h
  have h : {n | s n = p}.Infinite := h
  refine hs p (Nat.nth (s · = p)) (Nat.nth_strictMono h) ?_
  rw [show s ∘ Nat.nth (s · = p) = fun _ => p from funext fun n => Nat.nth_mem_of_infinite h n]
  exact tendsto_const_nhds

/-- Leave out repetitions: keep the first occurrence of each point. -/
lemma distinct {s : ℕ → X} (hs : Nowhere s) : ∃ x : ℕ → X, Function.Injective x ∧ Nowhere x := by
  let P : ℕ → Prop := fun n => ∀ m < n, s m ≠ s n
  have hP : (Set.ofPred P).Infinite := by
    intro hfin
    refine infinite_univ (α := ℕ) ((hfin.biUnion fun m _ => finite_fibre hs (s m)).subset ?_)
    intro n _
    classical
    have ex : ∃ m, s m = s n := ⟨n, rfl⟩
    refine mem_biUnion (x := Nat.find ex) ?_ (Nat.find_spec ex).symm
    intro m hm h
    exact Nat.find_min ex hm (h.trans (Nat.find_spec ex))
  have mono := Nat.nth_strictMono hP
  refine ⟨s ∘ Nat.nth P, ?_, fun p φ hφ => hs p _ (mono.comp hφ)⟩
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Nat.nth_mem_of_infinite hP b _ (mono h) hab
  · exact Nat.nth_mem_of_infinite hP a _ (mono h) hab.symm

/-- Step 1. Every subset of the set of these points is closed. -/
lemma closed_parts {x : ℕ → X} (hx : Nowhere x) {E : Set X} (hE : E ⊆ range x) : IsClosed E := by
  refine isClosed_of_closure_subset fun p hp => ?_
  by_contra hpE
  -- every ball around `p` contains points of `E` with arbitrarily large numbers
  have far (k : ℕ) : ∃ᶠ n in atTop, x n ∈ E ∧ dist (x n) p < 1 / ((k : ℝ) + 1) := by
    refine frequently_atTop.2 fun N => ?_
    have fin : (x '' Iio N ∩ E).Finite := ((finite_Iio N).image x).inter_of_left E
    have hN : (x '' Iio N ∩ E)ᶜ ∈ 𝓝 p := fin.isClosed.isOpen_compl.mem_nhds fun h => hpE h.2
    obtain ⟨y, ⟨hy1, hy2⟩, hyE⟩ := mem_closure_iff_nhds.1 hp _
      (inter_mem hN (Metric.ball_mem_nhds p (Nat.one_div_pos_of_nat (n := k))))
    obtain ⟨n, rfl⟩ := hE hyE
    exact ⟨n, not_lt.1 fun h => hy1 ⟨⟨n, h, rfl⟩, hyE⟩, hyE, hy2⟩
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently far
  exact hx p φ hφ (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat))

/-- Step 1, put together. -/
lemma discrete_sequence (h : ¬ CompactSpace X) :
    ∃ x : ℕ → X, Function.Injective x ∧ ∀ E ⊆ range x, IsClosed E := by
  obtain ⟨s, hs⟩ := exists_nowhere h
  obtain ⟨x, inj, hx⟩ := distinct hs
  exact ⟨x, inj, fun E hE => closed_parts hx hE⟩

/-- Step 2, part (a). -/
theorem prescribe (h : ¬ CompactSpace X) : ∃ x : ℕ → X, Function.Injective x ∧
    ∀ c : ℕ → ℝ, ∃ f : X → ℝ, Continuous f ∧ ∀ n, f (x n) = c n := by
  obtain ⟨x, inj, closed⟩ := discrete_sequence h
  refine ⟨x, inj, fun c => ?_⟩
  let e : range x → ℝ := fun d => c d.2.choose
  have he : Continuous e := by
    -- every subset of `D` is closed in `D`
    refine continuous_iff_isClosed.2 fun S _ => ?_
    rw [← preimage_image_eq (e ⁻¹' S) Subtype.val_injective]
    exact (closed _ (Subtype.coe_image_subset _ _)).preimage continuous_subtypeVal
  obtain ⟨f, hf, hfe⟩ := NormalTests.extends_ (range x) (closed _ Subset.rfl) e he
  refine ⟨f, hf, fun n => (hfe ⟨x n, n, rfl⟩).trans ?_⟩
  exact congrArg c (inj (Exists.choose_spec (⟨n, rfl⟩ : x n ∈ range x)))

/-- Step 3. On a compact space a continuous function is bounded. -/
lemma bounded_of_compact (h : CompactSpace X) (f : X → ℝ) (hf : Continuous f) :
    ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ => {x | |f x| < n})
    (fun n => isOpen_lt hf.abs continuous_const)
    fun x _ => mem_iUnion.2 (exists_nat_gt |f x|)
  refine ⟨(t.sup id : ℕ), fun x => ?_⟩
  obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact (show |f x| < n from hx).le.trans (by exact_mod_cast Finset.le_sup (f := id) hn)

/-- Step 3. On a space that is not compact some continuous function is not bounded. -/
theorem unbounded (h : ¬ CompactSpace X) : ∃ f : X → ℝ, Continuous f ∧ ¬ ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨x, -, hx⟩ := prescribe h
  obtain ⟨f, hf, hfx⟩ := hx fun n => n
  refine ⟨f, hf, fun ⟨M, hM⟩ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have := (le_abs_self _).trans (hM (x n))
  rw [hfx] at this
  exact this.not_gt hn

/-- `top.functions.bounded-compact.proof`. Both parts. -/
theorem boundedCompact (X : Type u) [MetricSpace X] :
    (¬ CompactSpace X → ∃ x : ℕ → X, Function.Injective x ∧
      ∀ c : ℕ → ℝ, ∃ f : X → ℝ, Continuous f ∧ ∀ n, f (x n) = c n) ∧
    (CompactSpace X ↔ ∀ f : X → ℝ, Continuous f → ∃ M, ∀ x, |f x| ≤ M) := by
  refine ⟨prescribe, bounded_of_compact, fun h => ?_⟩
  by_contra hc
  obtain ⟨f, hf, hu⟩ := unbounded hc
  exact hu (h f hf)

end Arche.Lessons.Next.N4Functions.BoundedCompact
