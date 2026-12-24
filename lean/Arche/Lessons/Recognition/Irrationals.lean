import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Instances.Irrational
import Arche.Lessons.Recognition.Cantor

/-!
# How to recognise the irrational numbers

The three steps of `top.characterisations.irrationals.proof`.
-/

open Set Filter Topology TopologicalSpace PiNat

namespace Arche.Lessons.Recognition.Irrationals

open Partition Scheme

universe u

/-- No compact subset contains a nonempty open set. -/
def NowhereLocallyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ¬ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ K

/-! ### Step 1 -/

theorem exists_tree {X : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X] (h0 : ZeroDim X)
    (hn : NowhereLocallyCompact X) : ∃ A : List ℕ → Set X, Tree A := by
  -- a nonempty clopen set is not compact
  have hcut : ∀ (C : {C : Set X // IsClopen C ∧ C.Nonempty}) (k : ℕ),
      ∃ W : ℕ → Set X, Pieces C.1 (1 / ((k : ℝ) + 1)) W := fun C k =>
    exists_infinite h0 C.2.1 C.2.2 (by positivity)
      fun hc => hn C.1 hc ⟨C.1, C.2.1.isOpen, C.2.2, Subset.rfl⟩
  choose W hW using hcut
  let node : List ℕ → {C : Set X // IsClopen C ∧ C.Nonempty} := fun s =>
    s.rec ⟨univ, isClopen_univ, univ_nonempty⟩
      fun n s C => ⟨W C s.length n, (hW C s.length).clopen n, (hW C s.length).nonempty n⟩
  have hs : ∀ s, Pieces (node s).1 (1 / ((s.length : ℝ) + 1)) fun n => (node (n :: s)).1 :=
    fun s => hW _ _
  refine ⟨fun s => (node s).1, rfl, fun s => (node s).2.1, fun s => (node s).2.2,
    fun s => (hs s).union, fun s => (hs s).disjoint, fun a ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 1, fun x hx y hy => ((hs (res a k)).small (a k) x hx y hy).trans ?_⟩
  rw [res_length]
  exact hk.le

/-! ### Step 2 -/

/-- Points chosen from the sets of a branch form a Cauchy sequence. -/
theorem branch_nonempty {X : Type*} [MetricSpace X] [CompleteSpace X] {A : List ℕ → Set X}
    (h : Tree A) (a : ℕ → ℕ) : ∃ x, ∀ k, x ∈ A (res a k) := by
  choose u hu using fun k => h.nonempty (res a k)
  have hmem : ∀ k m, k ≤ m → u m ∈ A (res a k) := fun k m hkm => h.antitone a hkm (hu m)
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := h.small a _ (half_pos hε)
    exact ⟨k, fun m hm n hn => (hk _ (hmem k m hm) _ (hmem k n hn)).trans_lt (half_lt_self hε)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, fun k => (h.clopen _).isClosed.mem_of_tendsto hx
    (eventually_atTop.mpr ⟨k, fun m hm => hmem k m hm⟩)⟩

theorem alexandrov_urysohn (X : Type*) [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (h0 : ZeroDim X) (hn : NowhereLocallyCompact X) : Nonempty (X ≃ₜ (ℕ → ℕ)) := by
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨A, h⟩ := exists_tree h0 hn
  choose f hf using branch_nonempty h
  -- `f` is the inverse of the map that sends a point to its address
  have hsurj : Function.Surjective h.address := fun a => ⟨f a, h.eq_address (hf a)⟩
  exact ⟨h.isEmbedding_address.toHomeomorphOfSurjective hsurj⟩

/-! ### Step 3 -/

/-- The irrational numbers. -/
abbrev Y : Type := {x : ℝ // Irrational x}

/-- The set of the irrational numbers in `(q, r)` for rational `q`, `r`. -/
def part (q r : ℚ) : Set Y := {y | (q : ℝ) < y.1 ∧ y.1 < r}

theorem isClopen_part (q r : ℚ) : IsClopen (part q r) := by
  constructor
  · have : part q r = Subtype.val ⁻¹' Icc (q : ℝ) r := by
      ext y
      exact ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h =>
        ⟨lt_of_le_of_ne h.1 (y.2.ne_rat q).symm, lt_of_le_of_ne h.2 (y.2.ne_rat r)⟩⟩
    exact this ▸ isClosed_Icc.preimage continuous_subtypeVal
  · exact isOpen_Ioo.preimage continuous_subtypeVal

theorem part_basis {O : Set Y} (hO : IsOpen O) {y : Y} (hy : y ∈ O) :
    ∃ q r : ℚ, y ∈ part q r ∧ part q r ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO y hy
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self y.1 hε)
  obtain ⟨r, h3, h4⟩ := exists_rat_btwn (lt_add_of_pos_right y.1 hε)
  refine ⟨q, r, ⟨h2, h3⟩, fun z hz => hεO (Metric.mem_ball.mpr ?_)⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hz.1, hz.2]

theorem zeroDim_Y : ZeroDim Y := zeroDim_iff.mpr fun _ hO _ hy =>
  let ⟨q, r, h1, h2⟩ := part_basis hO hy
  ⟨_, isClopen_part q r, h1, h2⟩

/-- The map `y ↦ (y, 1/(y - q₁), 1/(y - q₂), …)`. -/
noncomputable def g (q : ℕ → ℚ) (y : Y) : ℕ → ℝ
  | 0 => y.1
  | i + 1 => 1 / (y.1 - q i)

theorem continuous_g (q : ℕ → ℚ) : Continuous (g q) := by
  refine continuous_pi fun i => ?_
  cases i with
  | zero => exact continuous_subtypeVal
  | succ i =>
    exact continuous_const.div (continuous_subtypeVal.sub continuous_const)
      fun y => sub_ne_zero.mpr (y.2.ne_rat _)

theorem isClosed_range_g {q : ℕ → ℚ} (hq : Function.Surjective q) : IsClosed (range (g q)) := by
  refine IsSeqClosed.isClosed fun u z hu hz => ?_
  choose y hy using hu
  have hz' := fun i => tendsto_pi_nhds.mp hz i
  have h0 : Tendsto (fun n => (y n).1) atTop (𝓝 (z 0)) :=
    (hz' 0).congr fun n => (congrFun (hy n) 0).symm
  have h1 : ∀ i, (z 0 - q i) * z (i + 1) = 1 := by
    intro i
    have h := (h0.sub_const (q i : ℝ)).mul (hz' (i + 1))
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
    rw [← hy n]
    exact (mul_one_div_cancel (sub_ne_zero.mpr ((y n).2.ne_rat _))).symm
  have hirr : Irrational (z 0) := by
    rintro ⟨p, hp⟩
    obtain ⟨i, rfl⟩ := hq p
    have := h1 i
    rw [← hp, sub_self, zero_mul] at this
    exact zero_ne_one this
  refine ⟨⟨z 0, hirr⟩, funext fun i => ?_⟩
  cases i with
  | zero => rfl
  | succ i =>
    exact (eq_one_div_of_mul_eq_one_right (h1 i)).symm

theorem polish_Y : PolishSpace Y := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  -- the first coordinate is the inverse map
  have hv : (fun x : ℕ → ℝ => x 0) ∘ g q = Subtype.val := rfl
  have he : IsEmbedding (g q) := IsEmbedding.of_comp (continuous_g q) (continuous_apply 0)
    (hv ▸ IsEmbedding.subtypeVal)
  exact IsClosedEmbedding.polishSpace ⟨he, isClosed_range_g hq⟩

theorem nowhere_Y : NowhereLocallyCompact Y := by
  rintro K hK ⟨U, hU, ⟨y, hy⟩, hUK⟩
  obtain ⟨q, r, hyqr, hsub⟩ := part_basis hU hy
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (hyqr.1.trans hyqr.2)
  -- irrational numbers in `(q, r)` that converge to the rational number `p`
  have hcl : (p : ℝ) ∈ closure (Ioo (q : ℝ) r ∩ {x | Irrational x}) :=
    dense_irrational.open_subset_closure_inter isOpen_Ioo ⟨hp1, hp2⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  obtain ⟨z, -, φ, hφ, hz⟩ := hK.tendsto_subseq (x := fun n => ⟨u n, (hu n).2⟩)
    fun n => hUK (hsub (hu n).1)
  have h1 : Tendsto (fun n => u (φ n)) atTop (𝓝 z.1) :=
    (continuous_subtypeVal.tendsto z).comp hz
  exact z.2.ne_rat p (tendsto_nhds_unique h1 (hlim.comp hφ.tendsto_atTop))

theorem nonempty_Y : Nonempty Y := ⟨⟨_, irrational_sqrt_two⟩⟩

/-! ### The last condition cannot be left out -/

theorem isClopen_cylinder {β : Type*} [TopologicalSpace β] [DiscreteTopology β] (x : ℕ → β)
    (n : ℕ) : IsClopen (cylinder x n) := by
  refine ⟨?_, isOpen_cylinder _ x n⟩
  rw [cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_discrete _

theorem zeroDim_sequences {β : Type*} [TopologicalSpace β] [DiscreteTopology β] :
    ZeroDim (ℕ → β) := by
  refine zeroDim_iff.mpr fun O hO x hx => ?_
  obtain ⟨-, ⟨y, n, rfl⟩, h1, h2⟩ :=
    (isTopologicalBasis_cylinders fun _ : ℕ => β).exists_subset_of_mem_open hx hO
  exact ⟨_, isClopen_cylinder y n, h1, h2⟩

theorem polish_sequences : PolishSpace (ℕ → Bool) := by
  have : PolishSpace Bool := inferInstance
  infer_instance

/-- The first members form a compact, so a finite, set of natural numbers. -/
theorem baire_not_compact : ¬ CompactSpace (ℕ → ℕ) := by
  intro _
  have h := (isCompact_univ (X := ℕ → ℕ)).image (continuous_apply 0)
  refine infinite_univ (h.finite_of_discrete.subset fun n _ => ?_)
  exact ⟨fun _ => n, mem_univ _, rfl⟩

/-- top.characterisations.irrationals.proof -/
theorem irrationals :
    (∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X], ZeroDim X →
      NowhereLocallyCompact X → Nonempty (X ≃ₜ (ℕ → ℕ))) ∧
    ((Nonempty Y ∧ ZeroDim Y ∧ PolishSpace Y ∧ NowhereLocallyCompact Y) ∧
      Nonempty (Y ≃ₜ (ℕ → ℕ))) ∧
    (Nonempty (ℕ → Bool) ∧ ZeroDim (ℕ → Bool) ∧ PolishSpace (ℕ → Bool) ∧
      ¬ NowhereLocallyCompact (ℕ → Bool) ∧ ¬ Nonempty ((ℕ → Bool) ≃ₜ (ℕ → ℕ))) := by
  have := polish_Y
  have := nonempty_Y
  refine ⟨fun X => alexandrov_urysohn X, ⟨⟨nonempty_Y, zeroDim_Y, polish_Y, nowhere_Y⟩,
    alexandrov_urysohn Y zeroDim_Y nowhere_Y⟩, inferInstance, zeroDim_sequences, polish_sequences,
    fun h => h univ isCompact_univ ⟨univ, isOpen_univ, univ_nonempty, Subset.rfl⟩, ?_⟩
  rintro ⟨e⟩
  exact baire_not_compact e.compactSpace

end Arche.Lessons.Recognition.Irrationals
