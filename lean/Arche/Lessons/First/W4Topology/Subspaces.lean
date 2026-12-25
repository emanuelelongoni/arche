import Arche.Lessons.First.W4Topology.MetricTopology
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

set_option autoImplicit false

/-!
The topology of a part. The subspace topology is built here from the traces `U ∩ A`, and is then
seen to be the one that Mathlib puts on a subtype. After that only the description by traces is
used: Mathlib's lemmas on induced topologies, embeddings and subtypes are not.
A subset of `A` is a `Set A`; its image under `(↑) : A → X` is the same set, seen in `X`.
-/

namespace Arche.Lessons.First.W4Topology.Subspaces

open Set Topology MetricTopology

universe u v

section Space

variable {X : Type u}

/-- The trace of `U`, seen in `X`, is `U ∩ A`. For the inclusion `i` this is `i⁻¹(U) = U ∩ A`. -/
theorem image_trace (A U : Set X) : ((↑) : A → X) '' ((↑) ⁻¹' U) = U ∩ A := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, a.2⟩
  · rintro ⟨hU, hA⟩
    exact ⟨⟨x, hA⟩, hU, rfl⟩

/-- A subset of `A` is the intersection `U ∩ A` if and only if it is the inverse image of `U`. -/
theorem image_eq_iff (A : Set X) (V : Set A) (U : Set X) :
    ((↑) : A → X) '' V = U ∩ A ↔ V = (↑) ⁻¹' U := by
  rw [← image_trace]
  exact ⟨fun h => Subtype.val_injective.image_injective h, fun h => h ▸ rfl⟩

/-- Step 1: the sets `U ∩ A` with `U` open in `X` form a topology on `A`. -/
@[instance_reducible]
def subspaceTopology (t : TopologicalSpace X) (A : Set X) : TopologicalSpace A where
  IsOpen V := ∃ U : Set X, IsOpen[t] U ∧ ((↑) : A → X) '' V = U ∩ A
  isOpen_univ := ⟨univ, t.isOpen_univ, (image_eq_iff A _ _).2 rfl⟩
  isOpen_inter := by
    rintro V V' ⟨U, hU, h⟩ ⟨U', hU', h'⟩
    refine ⟨U ∩ U', t.isOpen_inter U U' hU hU', (image_eq_iff A _ _).2 ?_⟩
    rw [(image_eq_iff A _ _).1 h, (image_eq_iff A _ _).1 h', preimage_inter]
  isOpen_sUnion S hS := by
    choose! U hU h using hS
    refine ⟨⋃₀ (U '' S), t.isOpen_sUnion _ (by rintro _ ⟨V, hV, rfl⟩; exact hU V hV),
      (image_eq_iff A _ _).2 ?_⟩
    rw [sUnion_image, preimage_iUnion₂, sUnion_eq_biUnion]
    exact iUnion₂_congr fun V hV => (image_eq_iff A _ _).1 (h V hV)

/-- Mathlib's topology on the subtype is the one just built. -/
theorem subspaceTopology_eq [t : TopologicalSpace X] (A : Set X) :
    subspaceTopology t A = instTopologicalSpaceSubtype := by
  apply TopologicalSpace.ext
  funext V
  exact propext ⟨fun ⟨U, hU, h⟩ => ⟨U, hU, ((image_eq_iff A V U).1 h).symm⟩,
    fun ⟨U, hU, h⟩ => ⟨U, hU, (image_eq_iff A V U).2 h.symm⟩⟩

variable [TopologicalSpace X]

/-- The definition of `top.built.subspace`. -/
theorem isOpen_iff (A : Set X) (V : Set A) :
    IsOpen V ↔ ∃ U : Set X, IsOpen U ∧ ((↑) : A → X) '' V = U ∩ A := by
  rw [← subspaceTopology_eq A]
  rfl

/-- The trace of an open set is open. -/
theorem isOpen_trace (A : Set X) {U : Set X} (hU : IsOpen U) : IsOpen ((↑) ⁻¹' U : Set A) :=
  (isOpen_iff A _).2 ⟨U, hU, image_trace A U⟩

/-- Step 1: the inclusion is continuous. -/
theorem continuous_inclusion (A : Set X) : Continuous ((↑) : A → X) :=
  continuous_def.2 fun _ hU => isOpen_trace A hU

/-- Step 2: `f⁻¹(U ∩ A) = (i ∘ f)⁻¹(U)`, so the two maps have the same inverse images. -/
theorem continuous_iff (A : Set X) {W : Type v} [TopologicalSpace W] (f : W → A) :
    Continuous f ↔ Continuous (((↑) : A → X) ∘ f) := by
  have same (U : Set X) : f ⁻¹' ((↑) ⁻¹' U) = (((↑) : A → X) ∘ f) ⁻¹' U := rfl
  constructor
  · intro h
    refine continuous_def.2 fun U hU => ?_
    rw [← same]
    exact continuous_def.1 h _ (isOpen_trace A hU)
  · intro h
    refine continuous_def.2 fun V hV => ?_
    obtain ⟨U, hU, hVU⟩ := (isOpen_iff A V).1 hV
    rw [(image_eq_iff A V U).1 hVU, same]
    exact continuous_def.1 h U hU

/-- Step 3: the closed sets of `A` are the sets `F ∩ A`. The complement of `U ∩ A` in `A` is
`(X \ U) ∩ A`. -/
theorem isClosed_iff (A : Set X) (C : Set A) :
    IsClosed C ↔ ∃ F : Set X, IsClosed F ∧ ((↑) : A → X) '' C = F ∩ A := by
  rw [← isOpen_compl_iff, isOpen_iff]
  constructor
  · rintro ⟨U, hU, h⟩
    refine ⟨Uᶜ, hU.isClosed_compl, (image_eq_iff A _ _).2 ?_⟩
    rw [preimage_compl, ← (image_eq_iff A _ _).1 h, compl_compl]
  · rintro ⟨F, hF, h⟩
    refine ⟨Fᶜ, hF.isOpen_compl, (image_eq_iff A _ _).2 ?_⟩
    rw [preimage_compl, ← (image_eq_iff A _ _).1 h]

/-- Step 3: the closure of `B` in `A` is the trace of the closure in `X`. -/
theorem closure_eq (A : Set X) (B : Set A) :
    ((↑) : A → X) '' closure B = closure ((↑) '' B) ∩ A := by
  rw [image_eq_iff]
  apply Subset.antisymm
  · exact closure_minimal (fun b hb => subset_closure (mem_image_of_mem _ hb))
      ((isClosed_iff A _).2 ⟨_, isClosed_closure, image_trace A _⟩)
  · obtain ⟨F, hF, h⟩ := (isClosed_iff A (closure B)).1 isClosed_closure
    have hBF : ((↑) : A → X) '' B ⊆ F := fun x hx =>
      (h ▸ image_mono subset_closure hx : x ∈ F ∩ A).1
    rw [(image_eq_iff A _ _).1 h]
    exact preimage_mono (closure_minimal hBF hF)

/-- Step 4, open sets. -/
theorem isOpen_of_open {A : Set X} (hA : IsOpen A) (V : Set A) :
    IsOpen V ↔ IsOpen (((↑) : A → X) '' V) := by
  constructor
  · intro h
    obtain ⟨U, hU, hV⟩ := (isOpen_iff A V).1 h
    rw [hV]
    exact hU.inter hA
  · intro h
    exact (isOpen_iff A V).2 ⟨_, h, (inter_eq_left.2 (Subtype.coe_image_subset A V)).symm⟩

/-- Step 4, closed sets. -/
theorem isClosed_of_closed {A : Set X} (hA : IsClosed A) (C : Set A) :
    IsClosed C ↔ IsClosed (((↑) : A → X) '' C) := by
  constructor
  · intro h
    obtain ⟨F, hF, hC⟩ := (isClosed_iff A C).1 h
    rw [hC]
    exact hF.inter hA
  · intro h
    exact (isClosed_iff A C).2 ⟨_, h, (inter_eq_left.2 (Subtype.coe_image_subset A C)).symm⟩

/-- Step 5: `(U ∩ A) ∩ B = U ∩ B`, so the open sets of `B` are the same from `A` and from `X`. -/
theorem part_of_part {A B : Set X} (hBA : B ⊆ A) (V : Set X) :
    (∃ O : Set A, IsOpen O ∧ V = ((↑) : A → X) '' O ∩ B) ↔ ∃ U : Set X, IsOpen U ∧ V = U ∩ B := by
  have cut (U : Set X) : U ∩ A ∩ B = U ∩ B := by rw [inter_assoc, inter_eq_right.2 hBA]
  constructor
  · rintro ⟨O, hO, rfl⟩
    obtain ⟨U, hU, h⟩ := (isOpen_iff A O).1 hO
    exact ⟨U, hU, by rw [h, cut]⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨_, isOpen_trace A hU, by rw [image_trace, cut]⟩

end Space

/-- The restricted distance is a metric. -/
theorem isMetric_restrict {X : Type u} {d : X → X → ℝ} (hd : IsMetric d) (A : Set X) :
    IsMetric fun a b : A => d a b where
  nonneg a b := hd.nonneg a b
  eq_zero a b := (hd.eq_zero a b).trans Subtype.ext_iff.symm
  symm a b := hd.symm a b
  triangle a b c := hd.triangle a b c

/-- Step 6: the restricted distance gives the subspace topology. -/
theorem restricted_distance {X : Type u} {d : X → X → ℝ} (hd : IsMetric d) (A : Set X) :
    metricTopology (fun a b : A => d a b) = subspaceTopology (metricTopology d) A := by
  have balls (a : A) (r : ℝ) :
      ball (fun a b : A => d a b) a r = ((↑) : A → X) ⁻¹' ball d a r := rfl
  apply TopologicalSpace.ext
  funext V
  refine propext ⟨fun hV => ?_, ?_⟩
  · choose! r hr hrV using hV
    refine ⟨⋃₀ ((fun a : A => ball d a (r a)) '' V), (metricTopology d).isOpen_sUnion _ ?_,
      (image_eq_iff A _ _).2 (Subset.antisymm (fun a ha => ?_) ?_)⟩
    · rintro _ ⟨a, _, rfl⟩
      exact isOpen_ball hd a (r a)
    · refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      change d a a < r a
      rw [(hd.eq_zero a a).2 rfl]
      exact hr a ha
    · rintro b ⟨_, ⟨a, ha, rfl⟩, hb⟩
      exact hrV a ha hb
  · rintro ⟨U, hU, h⟩ a ha
    rw [(image_eq_iff A V U).1 h] at ha ⊢
    obtain ⟨r, hr, hrU⟩ := hU a ha
    exact ⟨r, hr, (balls a r).trans_subset (preimage_mono hrU)⟩

/-- Certifies `top.built.subspace-map.proof`, parts (a) to (f). -/
theorem subspace_map :
    (∀ (X : Type u) [t : TopologicalSpace X] (A : Set X),
      -- (a) the traces are the open sets of a topology, the one used below; `i` is continuous
      ((∀ V : Set A, IsOpen[subspaceTopology t A] V ↔
          ∃ U : Set X, IsOpen U ∧ ((↑) : A → X) '' V = U ∩ A) ∧
        subspaceTopology t A = instTopologicalSpaceSubtype ∧ Continuous ((↑) : A → X)) ∧
      -- (b)
      (∀ (W : Type v) [TopologicalSpace W] (f : W → A),
        Continuous f ↔ Continuous (((↑) : A → X) ∘ f)) ∧
      -- (c)
      ((∀ C : Set A, IsClosed C ↔ ∃ F : Set X, IsClosed F ∧ ((↑) : A → X) '' C = F ∩ A) ∧
        ∀ B : Set A, ((↑) : A → X) '' closure B = closure ((↑) '' B) ∩ A) ∧
      -- (d)
      ((IsOpen A → ∀ V : Set A, IsOpen V ↔ IsOpen (((↑) : A → X) '' V)) ∧
        (IsClosed A → ∀ C : Set A, IsClosed C ↔ IsClosed (((↑) : A → X) '' C))) ∧
      -- (e)
      ∀ B : Set X, B ⊆ A → ∀ V : Set X,
        (∃ O : Set A, IsOpen O ∧ V = ((↑) : A → X) '' O ∩ B) ↔ ∃ U : Set X, IsOpen U ∧ V = U ∩ B) ∧
    -- (f)
    ∀ (X : Type u) (d : X → X → ℝ), IsMetric d → ∀ A : Set X,
      IsMetric (fun a b : A => d a b) ∧
        metricTopology (fun a b : A => d a b) = subspaceTopology (metricTopology d) A :=
  ⟨fun _ _ A => ⟨⟨fun _ => Iff.rfl, subspaceTopology_eq A, continuous_inclusion A⟩,
      fun _ _ f => continuous_iff A f, ⟨isClosed_iff A, closure_eq A⟩,
      ⟨isOpen_of_open, isClosed_of_closed⟩, fun _ h V => part_of_part h V⟩,
    fun _ _ hd A => ⟨isMetric_restrict hd A, restricted_distance hd A⟩⟩

/-- `[0,1)` is not open in the line: every interval around `0` contains negative numbers. -/
theorem not_isOpen_Ico : ¬ IsOpen (Ico (0 : ℝ) 1) := by
  intro h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h 0 ⟨le_rfl, one_pos⟩
  have hmem : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  linarith [(hball hmem).1]

/-- Certifies `top.built.false-open-in-part.witness`: the interval, the refutation of the claim, the
place where the argument breaks, and what is true. -/
theorem false_open_in_part :
    (Ico (0 : ℝ) 1 = Ioo (-1) 1 ∩ Icc 0 2 ∧
      IsOpen ((↑) ⁻¹' Ico (0 : ℝ) 1 : Set (Icc (0 : ℝ) 2)) ∧ ¬ IsOpen (Ico (0 : ℝ) 1)) ∧
    (¬ ∀ (X : Type) [TopologicalSpace X] (A : Set X) (V : Set A),
      IsOpen V → IsOpen (((↑) : A → X) '' V)) ∧
    ¬ IsOpen (Icc (0 : ℝ) 2) ∧
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X), IsOpen A → ∀ V : Set A,
      IsOpen V → IsOpen (((↑) : A → X) '' V) := by
  have hV : Ico (0 : ℝ) 1 = Ioo (-1) 1 ∩ Icc 0 2 := by
    ext x
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨⟨by linarith, h1⟩, h0, by linarith⟩
    · rintro ⟨⟨_, h1⟩, h0, _⟩
      exact ⟨h0, h1⟩
  have himage : ((↑) : Icc (0 : ℝ) 2 → ℝ) '' ((↑) ⁻¹' Ico (0 : ℝ) 1) = Ico 0 1 := by
    rw [image_trace]
    exact inter_eq_left.2 (hV ▸ inter_subset_right)
  have hopen : IsOpen ((↑) ⁻¹' Ico (0 : ℝ) 1 : Set (Icc (0 : ℝ) 2)) :=
    (isOpen_iff _ _).2 ⟨Ioo (-1) 1, isOpen_Ioo, himage.trans hV⟩
  have claim : ¬ ∀ (X : Type) [TopologicalSpace X] (A : Set X) (V : Set A),
      IsOpen V → IsOpen (((↑) : A → X) '' V) := fun h =>
    not_isOpen_Ico (himage ▸ h ℝ _ _ hopen)
  refine ⟨⟨hV, hopen, not_isOpen_Ico⟩, claim, fun h => ?_, fun X _ A hA V =>
    (isOpen_of_open hA V).1⟩
  exact not_isOpen_Ico (hV ▸ isOpen_Ioo.inter h)

end Arche.Lessons.First.W4Topology.Subspaces
