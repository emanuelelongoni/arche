import Arche.Lessons.First.W4Topology.Subspaces

set_option autoImplicit false

/-!
Continuous pieces give a continuous map: for open pieces, and for finitely many closed pieces, but
not for infinitely many closed pieces. The open and closed sets of a piece are read in the whole by
`Subspaces`. Mathlib's own gluing lemmas are not used.
-/

namespace Arche.Lessons.First.W4Topology.Patching

open Set Topology

universe u v w

section Pieces

variable {X : Type u} {Y : Type v} {ι : Type w}

/-- The inverse image under `f` is the union of the inverse images under the restrictions. -/
theorem preimage_eq_iUnion {A : ι → Set X} (hA : ⋃ j, A j = univ) (f : X → Y) (V : Set Y) :
    f ⁻¹' V = ⋃ j, ((↑) : A j → X) '' ((A j).domRestrict f ⁻¹' V) := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hA ▸ mem_univ x : x ∈ ⋃ j, A j)
    exact ⟨j, ⟨x, hj⟩, hx, rfl⟩
  · rintro ⟨j, a, ha, rfl⟩
    exact ha

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The hypothesis on the pieces: all are open, or there are finitely many and all are closed. The
finiteness is that of the family of sets, so an infinite index set with repetitions is allowed. -/
def GoodPieces (A : ι → Set X) : Prop :=
  (∀ j, IsOpen (A j)) ∨ (range A).Finite ∧ ∀ j, IsClosed (A j)

/-- Step 1: a restriction is the composite with the inclusion. -/
theorem continuous_restrict {f : X → Y} (hf : Continuous f) (A : Set X) :
    Continuous (A.domRestrict f) :=
  hf.comp (Subspaces.continuous_inclusion A)

/-- Step 2: open pieces. -/
theorem continuous_of_open {A : ι → Set X} (hA : ⋃ j, A j = univ) (ho : ∀ j, IsOpen (A j))
    {f : X → Y} (hf : ∀ j, Continuous ((A j).domRestrict f)) : Continuous f := by
  refine continuous_def.2 fun V hV => ?_
  rw [preimage_eq_iUnion hA]
  exact isOpen_iUnion fun j =>
    (Subspaces.isOpen_of_open (ho j) _).1 (continuous_def.1 (hf j) V hV)

/-- Step 3: finitely many closed pieces. -/
theorem continuous_of_closed {A : ι → Set X} (hA : ⋃ j, A j = univ) (hfin : (range A).Finite)
    (hc : ∀ j, IsClosed (A j)) {f : X → Y} (hf : ∀ j, Continuous ((A j).domRestrict f)) :
    Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  rw [preimage_eq_iUnion hA, ← biUnion_range (f := A)
    (g := fun B : Set X => ((↑) : B → X) '' (B.domRestrict f ⁻¹' C))]
  refine hfin.isClosed_biUnion ?_
  rintro _ ⟨j, rfl⟩
  exact (Subspaces.isClosed_of_closed (hc j) _).1 (continuous_iff_isClosed.1 (hf j) C hC)

/-- Steps 2 and 3 together. -/
theorem continuous_of_pieces {A : ι → Set X} (hA : ⋃ j, A j = univ) (hg : GoodPieces A)
    {f : X → Y} (hf : ∀ j, Continuous ((A j).domRestrict f)) : Continuous f :=
  hg.elim (fun ho => continuous_of_open hA ho hf)
    fun hc => continuous_of_closed hA hc.1 hc.2 hf

/-- Step 4: the value at `x` has to be `f_j(x)` for a piece that contains `x`. -/
theorem glue {A : ι → Set X} (hA : ⋃ j, A j = univ) (hg : GoodPieces A) (g : ∀ j, A j → Y)
    (hcont : ∀ j, Continuous (g j))
    (agree : ∀ j k x (hj : x ∈ A j) (hk : x ∈ A k), g j ⟨x, hj⟩ = g k ⟨x, hk⟩) :
    ∃ f : X → Y, (∀ j, (A j).domRestrict f = g j) ∧ Continuous f ∧
      ∀ f' : X → Y, (∀ j, (A j).domRestrict f' = g j) → f' = f := by
  have cover (x : X) : ∃ j, x ∈ A j := mem_iUnion.1 (hA ▸ mem_univ x : x ∈ ⋃ j, A j)
  choose p hp using cover
  have hf (j : ι) : (A j).domRestrict (fun x => g (p x) ⟨x, hp x⟩) = g j := by
    funext a
    exact agree (p a) j a (hp a) a.2
  refine ⟨fun x => g (p x) ⟨x, hp x⟩, hf,
    continuous_of_pieces hA hg fun j => (hf j).symm ▸ hcont j, fun f' hf' => ?_⟩
  funext x
  exact congrFun (hf' (p x)) ⟨x, hp x⟩

end Pieces

/-- Certifies `top.built.patching.proof`, parts (a) and (b). -/
theorem patching (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (ι : Type w) (A : ι → Set X) (hA : ⋃ j, A j = univ)
    (hg : (∀ j, IsOpen (A j)) ∨ (range A).Finite ∧ ∀ j, IsClosed (A j)) :
    (∀ f : X → Y, Continuous f ↔ ∀ j, Continuous ((A j).domRestrict f)) ∧
    ∀ g : ∀ j, A j → Y, (∀ j, Continuous (g j)) →
      (∀ j k x (hj : x ∈ A j) (hk : x ∈ A k), g j ⟨x, hj⟩ = g k ⟨x, hk⟩) →
      ∃ f : X → Y, (∀ j, (A j).domRestrict f = g j) ∧ Continuous f ∧
        ∀ f' : X → Y, (∀ j, (A j).domRestrict f' = g j) → f' = f :=
  ⟨fun _ => ⟨fun hf j => continuous_restrict hf (A j), continuous_of_pieces hA hg⟩, glue hA hg⟩

/-- The jump: `0` for `x < 0` and `1` for `x ≥ 0`. -/
noncomputable def jump (x : ℝ) : ℝ := if x < 0 then 0 else 1

theorem jump_of_neg {x : ℝ} (h : x < 0) : jump x = 0 := ite_eq_left h

theorem jump_of_nonneg {x : ℝ} (h : 0 ≤ x) : jump x = 1 := ite_eq_right h.not_gt

/-- Every function on a set with one point is continuous: an inverse image is empty or the whole
set. -/
theorem continuous_on_point {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (g : ({x} : Set X) → Y) : Continuous g := by
  refine continuous_def.2 fun V _ => ?_
  by_cases h : g ⟨x, rfl⟩ ∈ V
  · convert isOpen_univ
    exact eq_univ_of_forall fun ⟨_, hy⟩ => by cases hy; exact h
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun ⟨_, hy⟩ => by cases hy; exact h

theorem jump_preimage_open : jump ⁻¹' Ioo (1 / 2) 2 = Ici 0 := by
  ext x
  rcases lt_or_ge x 0 with h | h
  · simp only [mem_preimage, jump_of_neg h, mem_Ioo, mem_Ici, h.not_ge, iff_false]
    norm_num
  · simp only [mem_preimage, jump_of_nonneg h, mem_Ioo, mem_Ici, h, iff_true]
    norm_num

theorem jump_preimage_zero : jump ⁻¹' {0} = Iio 0 := by
  ext x
  rcases lt_or_ge x 0 with h | h
  · simp [jump_of_neg h, h]
  · simp [jump_of_nonneg h, h]

/-- `[0,∞)` is not open: every interval around `0` contains negative numbers. -/
theorem not_isOpen_Ici : ¬ IsOpen (Ici (0 : ℝ)) := fun h =>
  Subspaces.not_isOpen_Ico (by simpa only [Ici_inter_Iio] using h.inter (isOpen_Iio (a := (1 : ℝ))))

theorem not_continuous_jump : ¬ Continuous jump := fun h =>
  not_isOpen_Ici (jump_preimage_open ▸ continuous_def.1 h _ isOpen_Ioo)

/-- Certifies `top.built.false-closed-patching.witness`: the line cut into points with the jump, the
refutation of the claim, the place where the argument breaks, and what is true. -/
theorem false_closed_patching :
    ((⋃ x : ℝ, ({x} : Set ℝ)) = univ ∧ (∀ x : ℝ, IsClosed ({x} : Set ℝ)) ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), Continuous (({x} : Set ℝ).domRestrict f)) ∧
      jump ⁻¹' Ioo (1 / 2) 2 = Ici 0 ∧ ¬ IsOpen (Ici (0 : ℝ)) ∧ ¬ Continuous jump) ∧
    (¬ ∀ (X Y ι : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : ι → Set X) (f : X → Y),
      ⋃ j, A j = univ → (∀ j, IsClosed (A j)) → (∀ j, Continuous ((A j).domRestrict f)) →
        Continuous f) ∧
    (jump ⁻¹' {0} = Iio 0 ∧ Iio (0 : ℝ) = ⋃ x ∈ Iio (0 : ℝ), {x} ∧ ¬ IsClosed (Iio (0 : ℝ))) ∧
    ∀ (X : Type u) (Y : Type v) (ι : Type w) [TopologicalSpace X] [TopologicalSpace Y]
      (A : ι → Set X) (f : X → Y), ⋃ j, A j = univ →
      ((range A).Finite ∧ (∀ j, IsClosed (A j)) ∨ ∀ j, IsOpen (A j)) →
      (∀ j, Continuous ((A j).domRestrict f)) → Continuous f := by
  have cover : (⋃ x : ℝ, ({x} : Set ℝ)) = univ := iUnion_of_singleton ℝ
  have closed (x : ℝ) : IsClosed ({x} : Set ℝ) := isClosed_singleton
  have restr (f : ℝ → ℝ) (x : ℝ) : Continuous (({x} : Set ℝ).domRestrict f) :=
    continuous_on_point x _
  refine ⟨⟨cover, closed, restr, jump_preimage_open, not_isOpen_Ici, not_continuous_jump⟩,
    fun h => not_continuous_jump (h ℝ ℝ ℝ _ jump cover closed (restr jump)),
    ⟨jump_preimage_zero, (biUnion_of_singleton _).symm, fun h => not_isOpen_Ici ?_⟩,
    fun X Y ι _ _ A f hA hg hf => continuous_of_pieces hA hg.symm hf⟩
  simpa only [compl_Iio] using h.isOpen_compl

end Arche.Lessons.First.W4Topology.Patching
