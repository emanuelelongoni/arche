import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic

/-!
# Operators that are not defined everywhere

Shared vocabulary for the family `ana.unbounded`. An operator in the complex Hilbert space `E` is a
`LinearPMap`, written `E →ₗ.[ℂ] E`; `A ≤ B` says that `B` is an extension of `A`.
Mathlib's inner product is linear in the second variable, so the number `⟨x, y⟩` of the atoms
is `inner ℂ y x` here. The conditions below are symmetric under this exchange.
-/

namespace Arche.Lessons.Unbounded.Basics

open LinearPMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `(x, y)` is in the graph exactly if `x` is in the domain and `A x = y`. -/
theorem mem_graph {A : E →ₗ.[ℂ] E} {x y : E} :
    (x, y) ∈ A.graph ↔ ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u, rfl, h⟩
    exact ⟨u.2, h⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨x, h⟩, rfl, e⟩

/-- `B` extends `A` exactly if the graph of `B` contains the graph of `A`. -/
theorem le_iff {A B : E →ₗ.[ℂ] E} :
    A ≤ B ↔ ∀ x : A.domain, ∃ h : (x : E) ∈ B.domain, B ⟨x, h⟩ = A x := by
  rw [← le_graph_iff]
  constructor
  · intro h x
    exact mem_graph.1 (h (A.mem_graph x))
  · rintro h ⟨x, y⟩ hx
    obtain ⟨hd, rfl⟩ := mem_graph.1 hx
    exact mem_graph.2 (h ⟨x, hd⟩)

/-- A closed operator, in terms of sequences. -/
theorem isClosed_iff {A : E →ₗ.[ℂ] E} :
    A.IsClosed ↔ ∀ (u : ℕ → A.domain) (x y : E), Tendsto (fun n => (u n : E)) atTop (𝓝 x) →
      Tendsto (fun n => A (u n)) atTop (𝓝 y) → ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y := by
  constructor
  · intro h u x y hx hy
    refine mem_graph.1 (h.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall fun n => ?_))
    exact A.mem_graph (u n)
  · intro h
    refine IsSeqClosed.isClosed ?_
    rintro p ⟨x, y⟩ hp hl
    choose hd he using fun n => mem_graph.1 (show ((p n).1, (p n).2) ∈ A.graph from hp n)
    refine mem_graph.2 (h (fun n => ⟨(p n).1, hd n⟩) x y ?_ ?_)
    · exact (continuous_fst.tendsto _).comp hl
    · simp only [he]
      exact (continuous_snd.tendsto _).comp hl

/-- A point is in the closure of the graph exactly if it is the limit of a sequence. -/
theorem mem_closure_graph {A : E →ₗ.[ℂ] E} {x y : E} :
    (x, y) ∈ A.graph.topologicalClosure ↔ ∃ u : ℕ → A.domain,
      Tendsto (fun n => (u n : E)) atTop (𝓝 x) ∧ Tendsto (fun n => A (u n)) atTop (𝓝 y) := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨p, hp, hl⟩
    choose hd he using fun n => mem_graph.1 (show ((p n).1, (p n).2) ∈ A.graph from hp n)
    refine ⟨fun n => ⟨(p n).1, hd n⟩, (continuous_fst.tendsto _).comp hl, ?_⟩
    simp only [he]
    exact (continuous_snd.tendsto _).comp hl
  · rintro ⟨u, hx, hy⟩
    exact ⟨fun n => (u n, A (u n)), fun n => A.mem_graph (u n), hx.prodMk_nhds hy⟩

/-- A symmetric operator: densely defined, with `⟨A x, y⟩ = ⟨x, A y⟩` on the domain. -/
structure Symmetric (A : E →ₗ.[ℂ] E) : Prop where
  dense : Dense (A.domain : Set E)
  inner_eq : ∀ x y : A.domain, ⟪A x, (y : E)⟫ = ⟪(x : E), A y⟫

/-- The operator `A + c`, with the domain of `A`. -/
def shift (A : E →ₗ.[ℂ] E) (c : ℂ) : E →ₗ.[ℂ] E :=
  ⟨A.domain, A.toFun + c • A.domain.subtype⟩

@[simp] theorem shift_domain (A : E →ₗ.[ℂ] E) (c : ℂ) : (shift A c).domain = A.domain := rfl

@[simp] theorem shift_apply (A : E →ₗ.[ℂ] E) (c : ℂ) (x : A.domain) :
    (shift A c) x = A x + c • (x : E) := rfl

theorem shift_dense {A : E →ₗ.[ℂ] E} (h : Dense (A.domain : Set E)) (c : ℂ) :
    Dense ((shift A c).domain : Set E) := h

/-- The image of the operator `A + c`. -/
def image (A : E →ₗ.[ℂ] E) (c : ℂ) : Submodule ℂ E := LinearMap.range (shift A c).toFun

theorem mem_image {A : E →ₗ.[ℂ] E} {c : ℂ} {y : E} :
    y ∈ image A c ↔ ∃ x : A.domain, A x + c • (x : E) = y := Iff.rfl

theorem image_eq_top {A : E →ₗ.[ℂ] E} {c : ℂ} :
    image A c = ⊤ ↔ Function.Surjective fun x : A.domain => A x + c • (x : E) :=
  LinearMap.range_eq_top

section Adjoint

variable [CompleteSpace E]

/-- The adjoint by vectors: for a densely defined `A`, the pair `(y, z)` is in the graph of the
adjoint exactly if `⟨A x, y⟩ = ⟨x, z⟩` for all `x` in the domain of `A`. -/
theorem mem_graph_adjoint {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) {y z : E} :
    (y, z) ∈ A†.graph ↔ ∀ x : A.domain, ⟪A x, y⟫ = ⟪(x : E), z⟫ := by
  rw [mem_graph]
  constructor
  · rintro ⟨h, rfl⟩ x
    exact (adjoint_isFormalAdjoint hA).symm x ⟨y, h⟩
  · intro h
    have h' : ∀ x : A.domain, ⟪z, (x : E)⟫ = ⟪y, A x⟫ := fun x => by
      rw [← inner_conj_symm, ← h x, inner_conj_symm]
    exact ⟨mem_adjoint_domain_of_exists y ⟨z, h'⟩, adjoint_apply_eq hA _ h'⟩

/-- The domain of the adjoint, as in the definition of the atom. -/
theorem mem_adjoint_domain {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) {y : E} :
    y ∈ A†.domain ↔ ∃ z, ∀ x : A.domain, ⟪A x, y⟫ = ⟪(x : E), z⟫ := by
  simp only [← mem_graph_adjoint hA, mem_domain_iff]

/-- The defining equation of the adjoint. -/
theorem inner_adjoint {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (x : A.domain)
    (y : A†.domain) : ⟪A x, (y : E)⟫ = ⟪(x : E), A† y⟫ :=
  (mem_graph_adjoint hA).1 (A†.mem_graph y) x

/-- `A` is symmetric exactly if it is densely defined and `A ⊆ A*`. -/
theorem symmetric_iff {A : E →ₗ.[ℂ] E} :
    Symmetric A ↔ Dense (A.domain : Set E) ∧ A ≤ A† := by
  constructor
  · intro h
    refine ⟨h.dense, le_iff.2 fun x => mem_graph.1 ((mem_graph_adjoint h.dense).2 fun u => ?_)⟩
    exact h.inner_eq u x
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x y => ?_⟩
    obtain ⟨hy, e⟩ := le_iff.1 h y
    rw [← e]
    exact inner_adjoint hd x ⟨y, hy⟩

/-- Self-adjoint means densely defined and equal to the adjoint. -/
theorem isSelfAdjoint_iff {A : E →ₗ.[ℂ] E} :
    IsSelfAdjoint A ↔ Dense (A.domain : Set E) ∧ A† = A :=
  ⟨fun h => ⟨h.dense_domain, isSelfAdjoint_def.1 h⟩, fun h => isSelfAdjoint_def.2 h.2⟩

theorem symmetric_of_isSelfAdjoint {A : E →ₗ.[ℂ] E} (h : IsSelfAdjoint A) : Symmetric A :=
  symmetric_iff.2 ⟨h.dense_domain, (isSelfAdjoint_def.1 h).ge⟩

/-- A symmetric operator is self-adjoint once the domain of the adjoint is not larger. -/
theorem isSelfAdjoint_of_domain {A : E →ₗ.[ℂ] E} (h : Symmetric A)
    (hd : A†.domain ≤ A.domain) : IsSelfAdjoint A :=
  isSelfAdjoint_def.2 (eq_of_le_of_domain_eq (symmetric_iff.1 h).2
    (le_antisymm (symmetric_iff.1 h).2.1 hd)).symm

/-- Extensions have smaller adjoints. -/
theorem adjoint_anti {A B : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (h : A ≤ B) :
    B† ≤ A† := by
  have hB : Dense (B.domain : Set E) := hA.mono h.1
  rw [← le_graph_iff]
  rintro ⟨y, z⟩ hy
  refine (mem_graph_adjoint hA).2 fun x => ?_
  obtain ⟨hx, e⟩ := le_iff.1 h x
  rw [← e]
  exact (mem_graph_adjoint hB).1 hy ⟨x, hx⟩

/-- The adjoint of `A + c` is `A* + c̄`. -/
theorem adjoint_shift {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (c : ℂ) :
    (shift A c)† = shift A† (starRingEnd ℂ c) := by
  refine eq_of_eq_graph ?_
  ext ⟨y, z⟩
  rw [mem_graph_adjoint (shift_dense hA c)]
  have key : (y, z) ∈ (shift A† (starRingEnd ℂ c)).graph ↔
      (y, z - starRingEnd ℂ c • y) ∈ A†.graph := by
    rw [mem_graph, mem_graph]
    exact exists_congr fun h => eq_sub_iff_add_eq.symm
  rw [key, mem_graph_adjoint hA]
  refine forall_congr' fun (x : A.domain) => ?_
  change ⟪A x + c • (x : E), y⟫ = _ ↔ _
  rw [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right]
  exact eq_sub_iff_add_eq.symm

end Adjoint

end Arche.Lessons.Unbounded.Basics
