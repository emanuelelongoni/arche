import Arche.Lessons.Unbounded.Basics
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed and closable operators

Certificate for `ana.unbounded.closed.proof`: everything is read off the graph.
-/

namespace Arche.Lessons.Unbounded.Closed

open LinearPMap Filter Topology Basics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The condition of part (a): no sequence tending to zero has a wrong limit of images. -/
def NoWrongLimit (A : E →ₗ.[ℂ] E) : Prop :=
  ∀ (u : ℕ → A.domain) (y : E), Tendsto (fun n => (u n : E)) atTop (𝓝 0) →
    Tendsto (fun n => A (u n)) atTop (𝓝 y) → y = 0

/-- The condition says that the closure of the graph contains no vertical vector. -/
theorem noWrongLimit_iff (A : E →ₗ.[ℂ] E) :
    NoWrongLimit A ↔ ∀ y : E, ((0 : E), y) ∈ A.graph.topologicalClosure → y = 0 := by
  constructor
  · intro h y hy
    obtain ⟨u, hu, hv⟩ := mem_closure_graph.1 hy
    exact h u y hu hv
  · exact fun h u y hu hv => h y (mem_closure_graph.2 ⟨u, hu, hv⟩)

/-- Step 1, first half. Without vertical vectors the closure of the graph is a graph. -/
theorem isClosable_of_noWrongLimit {A : E →ₗ.[ℂ] E} (h : NoWrongLimit A) : A.IsClosable := by
  refine ⟨A.graph.topologicalClosure.toLinearPMap, (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
  rintro ⟨x, y⟩ hp (rfl : x = 0)
  exact (noWrongLimit_iff A).1 h y hp

/-- Step 1. The closure is closed. -/
theorem closure_isClosed {A : E →ₗ.[ℂ] E} (h : A.IsClosable) : A.closure.IsClosed := by
  change _root_.IsClosed (A.closure.graph : Set (E × E))
  rw [← h.graph_closure_eq_closure_graph]
  exact A.graph.isClosed_topologicalClosure

/-- Step 1. The closed graph of a closed extension contains the closure of the graph. -/
theorem closure_le {A B : E →ₗ.[ℂ] E} (h : A.IsClosable) (hB : B.IsClosed) (hAB : A ≤ B) :
    A.closure ≤ B := by
  rw [← le_graph_iff, ← h.graph_closure_eq_closure_graph]
  exact A.graph.topologicalClosure_minimal (le_graph_iff.2 hAB) hB

/-- Step 1, second half. A closed extension forces the condition. -/
theorem noWrongLimit_of_extension {A B : E →ₗ.[ℂ] E} (hB : B.IsClosed) (hAB : A ≤ B) :
    NoWrongLimit A := by
  intro u y hu hv
  obtain ⟨h0, e⟩ := isClosed_iff.1 hB (fun n => ⟨u n, hAB.1 (u n).2⟩) 0 y hu
    (hv.congr fun n => hAB.2 rfl)
  rw [← e]
  exact B.map_zero

/-- Vectors in the domain of the closure are limits. -/
theorem exists_seq {A : E →ₗ.[ℂ] E} (h : A.IsClosable) (x : A.closure.domain) :
    ∃ u : ℕ → A.domain, Tendsto (fun n => (u n : E)) atTop (𝓝 x) ∧
      Tendsto (fun n => A (u n)) atTop (𝓝 (A.closure x)) := by
  refine mem_closure_graph.1 ?_
  rw [h.graph_closure_eq_closure_graph]
  exact A.closure.mem_graph x

/-- Step 2. A bounded operator may be added to a closed one. `B +ᵥ A` is Mathlib's notation for
`A + B` with the domain of `A`. -/
theorem add_bounded {A : E →ₗ.[ℂ] E} (hA : A.IsClosed) (B : E →L[ℂ] E) :
    ((B : E →ₗ[ℂ] E) +ᵥ A).IsClosed := by
  refine isClosed_iff.2 fun u x y hx hy => ?_
  have h1 : Tendsto (fun n => B (u n : E)) atTop (𝓝 (B x)) := (B.continuous.tendsto x).comp hx
  have h2 : Tendsto (fun n => A (u n)) atTop (𝓝 (y - B x)) :=
    (hy.sub h1).congr fun n => by
      change B (u n : E) + A (u n) - B (u n : E) = _
      abel
  obtain ⟨h, e⟩ := isClosed_iff.1 hA u x _ hx h2
  refine ⟨h, ?_⟩
  change B x + A ⟨x, h⟩ = y
  rw [e]
  abel

/-- `A + c` is closed if `A` is. -/
theorem shift_isClosed {A : E →ₗ.[ℂ] E} (hA : A.IsClosed) (c : ℂ) : (shift A c).IsClosed := by
  have h := add_bounded hA (c • ContinuousLinearMap.id ℂ E)
  convert h using 1
  refine LinearPMap.ext rfl fun x hx _ => ?_
  exact add_comm (A ⟨x, hx⟩) (c • x)

/-- Step 2. The graph of the inverse is the set of the pairs `(y, x)` with `(x, y)` in the
graph. -/
theorem mem_graph_inverse {A : E →ₗ.[ℂ] E} (hi : Function.Injective A) (x y : E) :
    (y, x) ∈ A.inverse.graph ↔ (x, y) ∈ A.graph := by
  rw [inverse_graph (ker_eq_bot.2 hi)]
  constructor
  · rintro ⟨⟨a, b⟩, hp, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hp
  · exact fun h => ⟨(x, y), h, rfl⟩

/-- Step 2. So the inverse is closed. -/
theorem inverse_isClosed {A : E →ₗ.[ℂ] E} (hA : A.IsClosed) (hi : Function.Injective A) :
    A.inverse.IsClosed := by
  have h : (A.inverse.graph : Set (E × E)) = Prod.swap ⁻¹' (A.graph : Set (E × E)) := by
    ext ⟨y, x⟩
    exact mem_graph_inverse hi x y
  change _root_.IsClosed (A.inverse.graph : Set (E × E))
  rw [h]
  exact _root_.IsClosed.preimage continuous_swap hA

/-- Step 3. The closed graph theorem: a closed operator on the whole space is a continuous linear
map. -/
theorem exists_continuous [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : A.IsClosed)
    (hd : A.domain = ⊤) : ∃ S : E →L[ℂ] E, ∀ x : A.domain, S x = A x := by
  let T : E →ₗ[ℂ] E := A.toFun ∘ₗ LinearMap.codRestrict A.domain LinearMap.id fun x => by
    rw [hd]; trivial
  have hT : (T.graph : Set (E × E)) = A.graph := by
    ext ⟨x, y⟩
    refine Iff.trans ?_ (mem_graph (A := A)).symm
    exact ⟨fun h => ⟨by rw [hd]; trivial, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  have hc : Continuous T := T.continuous_of_isClosed_graph (by rw [hT]; exact hA)
  exact ⟨⟨T, hc⟩, fun x => rfl⟩

/-- Step 3. A bijective closed operator has a bounded inverse. -/
theorem exists_bounded_inverse [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : A.IsClosed)
    (hb : Function.Bijective A) : ∃ S : E →L[ℂ] E, (∀ x : A.domain, S (A x) = x) ∧
      ∀ y, ∃ h : S y ∈ A.domain, A ⟨S y, h⟩ = y := by
  have hd : A.inverse.domain = ⊤ := by
    rw [inverse_domain]
    exact LinearMap.range_eq_top.2 hb.2
  obtain ⟨S, hS⟩ := exists_continuous (inverse_isClosed hA hb.1) hd
  have key : ∀ y, (S y, y) ∈ A.graph := fun y => by
    have hy : y ∈ A.inverse.domain := by rw [hd]; trivial
    rw [← mem_graph_inverse hb.1, show S y = A.inverse ⟨y, hy⟩ from hS ⟨y, hy⟩]
    exact A.inverse.mem_graph ⟨y, hy⟩
  refine ⟨S, fun x => ?_, fun y => mem_graph.1 (key y)⟩
  obtain ⟨h, e⟩ := mem_graph.1 (key (A x))
  exact congrArg Subtype.val (hb.1 e)

/-- Step 4. A symmetric operator has no wrong limits. -/
theorem symmetric_noWrongLimit {A : E →ₗ.[ℂ] E} (hA : Symmetric A) : NoWrongLimit A := by
  intro u y hu hv
  refine hA.dense.eq_zero_of_inner_left (𝕜 := ℂ) fun z => ?_
  intro hz
  have h1 : Tendsto (fun n => ⟪A (u n), z⟫) atTop (𝓝 ⟪y, z⟫) := hv.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪(u n : E), A ⟨z, hz⟩⟫) atTop (𝓝 ⟪(0 : E), A ⟨z, hz⟩⟫) :=
    hu.inner tendsto_const_nhds
  rw [inner_zero_left] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hA.inner_eq (u n) ⟨z, hz⟩).symm)

theorem symmetric_isClosable {A : E →ₗ.[ℂ] E} (hA : Symmetric A) : A.IsClosable :=
  isClosable_of_noWrongLimit (symmetric_noWrongLimit hA)

/-- Step 4. The closure of a symmetric operator is symmetric: pass to the limit. -/
theorem symmetric_closure {A : E →ₗ.[ℂ] E} (hA : Symmetric A) : Symmetric A.closure := by
  refine ⟨hA.dense.mono A.le_closure.1, fun x z => ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_seq (symmetric_isClosable hA) x
  obtain ⟨v, hv, hv'⟩ := exists_seq (symmetric_isClosable hA) z
  exact tendsto_nhds_unique (hu'.inner hv)
    ((hu.inner hv').congr fun n => (hA.inner_eq (u n) (v n)).symm)

/-- **ana.unbounded.closed.proof.** Parts (a) to (d), for operators in a complex Hilbert space. -/
theorem closed [CompleteSpace E] (A : E →ₗ.[ℂ] E) :
    -- (a) the criterion, and the closure as the smallest closed extension
    (((∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B) ↔
        ∀ (u : ℕ → A.domain) (y : E), Tendsto (fun n => (u n : E)) atTop (𝓝 0) →
          Tendsto (fun n => A (u n)) atTop (𝓝 y) → y = 0) ∧
      ((∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B) →
        (A.closure.graph : Set (E × E)) = _root_.closure (A.graph : Set (E × E)) ∧
        A.closure.IsClosed ∧ A ≤ A.closure ∧
        ∀ B : E →ₗ.[ℂ] E, B.IsClosed → A ≤ B → A.closure ≤ B)) ∧
    -- (b) sums with bounded operators, and inverses
    (A.IsClosed → (∀ B : E →L[ℂ] E, ((B : E →ₗ[ℂ] E) +ᵥ A).IsClosed) ∧
      (Function.Injective A → A.inverse.domain = LinearMap.range A.toFun ∧
        (∀ x : A.domain, ∃ h : A x ∈ A.inverse.domain, A.inverse ⟨A x, h⟩ = x) ∧
        A.inverse.IsClosed)) ∧
    -- (c) bounded operators
    (A.IsClosed → (A.domain = ⊤ → ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : E)‖) ∧
      (Function.Bijective A → ∃ S : E →L[ℂ] E, (∀ x : A.domain, S (A x) = x) ∧
        ∀ y, ∃ h : S y ∈ A.domain, A ⟨S y, h⟩ = y)) ∧
    -- (d) symmetric operators
    (Symmetric A → (∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B) ∧ Symmetric A.closure) := by
  have ext_of : NoWrongLimit A → ∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B := fun h =>
    ⟨A.closure, closure_isClosed (isClosable_of_noWrongLimit h), A.le_closure⟩
  refine ⟨⟨⟨fun ⟨B, hB, hAB⟩ => noWrongLimit_of_extension hB hAB, ext_of⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨B, hB, hAB⟩
    have h := isClosable_of_noWrongLimit (noWrongLimit_of_extension hB hAB)
    refine ⟨?_, closure_isClosed h, A.le_closure, fun B hB hAB => closure_le h hB hAB⟩
    rw [← h.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  · refine fun hA => ⟨add_bounded hA, fun hi => ⟨inverse_domain, fun x => ?_,
      inverse_isClosed hA hi⟩⟩
    exact mem_graph.1 ((mem_graph_inverse hi _ _).2 (A.mem_graph x))
  · refine fun hA => ⟨fun hd => ?_, exists_bounded_inverse hA⟩
    obtain ⟨S, hS⟩ := exists_continuous hA hd
    exact ⟨‖S‖, fun x => by rw [← hS]; exact S.le_opNorm x⟩
  · exact fun hA => ⟨ext_of (symmetric_noWrongLimit hA), symmetric_closure hA⟩

end Arche.Lessons.Unbounded.Closed
