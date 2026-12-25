import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! The diagonal of a space, Hausdorff spaces, and maps that agree on a dense set. -/

namespace Arche.Lessons.First.W4Topology.Diagonals

open Set Topology

variable {X W : Type*}

/-- The diagonal of `X`. -/
def diag (X : Type*) : Set (X × X) := {z | ∃ x, z = (x, x)}

theorem mem_diag (x y : X) : (x, y) ∈ diag X ↔ x = y := by
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · rintro rfl
    exact ⟨x, rfl⟩

/-- Step 1: a rectangle misses the diagonal exactly if its sides are disjoint. -/
theorem rectangle_iff (U V : Set X) : U ×ˢ V ∩ diag X = ∅ ↔ U ∩ V = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact notMem_empty (z, z) (h ▸ ⟨⟨hz.1, hz.2⟩, z, rfl⟩)
  · intro h
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hz, z, rfl⟩
    exact notMem_empty z (h ▸ ⟨hz.1, hz.2⟩)

section

variable [TopologicalSpace X] [TopologicalSpace W]

/-- Step 1: the diagonal is closed exactly if each point beside it has a rectangle around it that
misses the diagonal. -/
theorem isClosed_diag_iff : IsClosed (diag X) ↔ ∀ x y : X, x ≠ y →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ×ˢ V ∩ diag X = ∅ := by
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  constructor
  · intro h x y hne
    obtain ⟨U, V, hU, hV, hx, hy, hs⟩ := h x y fun hd => hne ((mem_diag x y).1 hd)
    exact ⟨U, V, hU, hV, hx, hy, (disjoint_left.2 fun _ hz => hs hz).inter_eq⟩
  · intro h x y hxy
    obtain ⟨U, V, hU, hV, hx, hy, hs⟩ := h x y fun he => hxy ((mem_diag x y).2 he)
    exact ⟨U, V, hU, hV, hx, hy, fun _ hz hd => notMem_empty _ (hs.subset ⟨hz, hd⟩)⟩

/-- Step 1: a space is a Hausdorff space if and only if its diagonal is closed. -/
theorem hausdorff_iff : T2Space X ↔ IsClosed (diag X) := by
  rw [isClosed_diag_iff, t2Space_iff]
  simp only [rectangle_iff, disjoint_iff_inter_eq_empty, Pairwise]

/-- Step 2: the set where two continuous maps into a Hausdorff space agree is closed. -/
theorem isClosed_agree [T2Space X] {f g : W → X} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {w | f w = g w} := by
  have hh : Continuous fun w => (f w, g w) := hf.prodMk hg
  have : {w | f w = g w} = (fun w => (f w, g w)) ⁻¹' diag X := by
    ext w
    exact (mem_diag _ _).symm
  rw [this]
  exact (hausdorff_iff.1 inferInstance).preimage hh

/-- Step 3: maps that agree on a dense set are equal. -/
theorem eq_of_agree [T2Space X] {f g : W → X} (hf : Continuous f) (hg : Continuous g)
    {D : Set W} (hD : ∀ U : Set W, IsOpen U → U.Nonempty → ∃ d ∈ D, d ∈ U)
    (h : ∀ d ∈ D, f d = g d) : f = g := by
  funext w
  by_contra hw
  obtain ⟨d, hd, hdU⟩ := hD {w | f w = g w}ᶜ (isClosed_agree hf hg).isOpen_compl ⟨w, hw⟩
  exact hdU (h d hd)

end

/-- The map of the answer to (c): `0` at the rational numbers and `1` at the others. -/
noncomputable def mark (w : ℝ) : Fin 2 := by
  classical exact if w ∈ range ((↑) : ℚ → ℝ) then 0 else 1

/-- Step 4: every function into an indiscrete space is continuous. -/
theorem continuous_indiscrete [TW : TopologicalSpace W] (f : W → X) : Continuous[TW, ⊤] f := by
  refine @Continuous.mk _ _ _ ⊤ _ fun U hU => ?_
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · rw [preimage_empty]; exact isOpen_empty
  · rw [preimage_univ]; exact isOpen_univ

theorem not_hausdorff_indiscrete : ¬ @T2Space (Fin 2) ⊤ := by
  intro h
  obtain ⟨U, V, hU, _, hx, hy, hd⟩ := (@t2Space_iff _ ⊤).1 h (show (0 : Fin 2) ≠ 1 by decide)
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact hx
  · exact disjoint_left.1 hd trivial hy

/-- Step 4: every nonempty open set of real numbers contains a rational number. -/
theorem rational_dense (U : Set ℝ) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ d ∈ range ((↑) : ℚ → ℝ), d ∈ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show x < x + e by linarith)
  refine ⟨r, ⟨r, rfl⟩, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Certifies `x.top.built.diagonal.solution`: (a) a space is a Hausdorff space if and only if its
diagonal is closed; (b) the set where two continuous maps into a Hausdorff space agree is closed,
and the maps are equal if they agree on a dense set; (c) the constant map `0` and the map that is
`0` exactly at the rational numbers are continuous from the line to the indiscrete space `{0, 1}`,
which is not a Hausdorff space, agree on the dense set of rational numbers, and differ at `√2`. -/
theorem diagonals :
    (∀ (X : Type*) [TopologicalSpace X], T2Space X ↔ IsClosed (diag X)) ∧
    (∀ (X W : Type*) [TopologicalSpace X] [TopologicalSpace W] [T2Space X] (f g : W → X),
      Continuous f → Continuous g → IsClosed {w | f w = g w} ∧
        ∀ D : Set W, (∀ U : Set W, IsOpen U → U.Nonempty → ∃ d ∈ D, d ∈ U) →
          (∀ d ∈ D, f d = g d) → f = g) ∧
    (¬ @T2Space (Fin 2) ⊤ ∧
      Continuous[inferInstance, ⊤] (fun _ : ℝ => (0 : Fin 2)) ∧
      Continuous[inferInstance, ⊤] mark ∧
      (∀ U : Set ℝ, IsOpen U → U.Nonempty → ∃ d ∈ range ((↑) : ℚ → ℝ), d ∈ U) ∧
      (∀ w, mark w = 0 ↔ ¬ Irrational w) ∧ (∀ w, mark w = 1 ↔ Irrational w) ∧
      (∀ d ∈ range ((↑) : ℚ → ℝ), 0 = mark d) ∧ 0 ≠ mark √2) := by
  refine ⟨fun _ _ => hausdorff_iff, fun _ _ _ _ _ _ _ hf hg => ⟨isClosed_agree hf hg,
    fun _ hD h => eq_of_agree hf hg hD h⟩, not_hausdorff_indiscrete, continuous_indiscrete _,
    continuous_indiscrete _, rational_dense, fun w => ?_, fun w => ?_,
    fun d hd => ?_, ?_⟩
  · by_cases h : w ∈ range ((↑) : ℚ → ℝ)
    · rw [mark, ite_eq_left h]; exact iff_of_true rfl fun h' => h' h
    · rw [mark, ite_eq_right h]; exact iff_of_false (by decide) fun h' => h' h
  · by_cases h : w ∈ range ((↑) : ℚ → ℝ)
    · rw [mark, ite_eq_left h]; exact iff_of_false (by decide) fun h' => h' h
    · rw [mark, ite_eq_right h]; exact iff_of_true rfl h
  · rw [mark, ite_eq_left hd]
  · rw [mark, ite_eq_right irrational_sqrt_two]
    decide

end Arche.Lessons.First.W4Topology.Diagonals
