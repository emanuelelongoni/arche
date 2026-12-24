import Arche.Lessons.Unbounded.Closed
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The adjoint of the adjoint

Certificate for `ana.unbounded.adjoint.proof`: turn the graph by a right angle. The Hilbert space
`H × H` is `WithLp 2 (E × E)`, whose inner product is the sum of the two inner products.
-/

namespace Arche.Lessons.Unbounded.Adjoint

open LinearPMap Filter Topology Basics Closed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The Hilbert space `H × H`. -/
abbrev Square (E : Type*) := WithLp 2 (E × E)

/-- The pair `(x, y)` in the Hilbert space `H × H`. -/
abbrev pair (x y : E) : Square E := WithLp.toLp 2 (x, y)

theorem inner_pair (x y x' y' : E) : ⟪pair x y, pair x' y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  simp [WithLp.prod_inner_apply]

/-- The graph of `A` as a subspace of the Hilbert space `H × H`. -/
def G (A : E →ₗ.[ℂ] E) : Submodule ℂ (Square E) :=
  A.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ E E : Square E →ₗ[ℂ] E × E)

theorem mem_G {A : E →ₗ.[ℂ] E} {x y : E} : pair x y ∈ G A ↔ (x, y) ∈ A.graph := Iff.rfl

/-- The closure of the graph does not depend on which of the two equivalent norms is used. -/
theorem mem_closure_G {A : E →ₗ.[ℂ] E} {x y : E} :
    pair x y ∈ (G A).topologicalClosure ↔ (x, y) ∈ A.graph.topologicalClosure := by
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Submodule.topologicalClosure_coe]
  have h := (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toHomeomorph.preimage_closure
    (A.graph : Set (E × E))
  exact (Set.ext_iff.1 h (pair x y)).symm

/-- The right angle `J (x, y) = (y, -x)`. -/
def J : Square E →ₗ[ℂ] Square E where
  toFun p := pair p.snd (-p.fst)
  map_add' p q := by
    refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
    exact neg_add _ _
  map_smul' c p := by
    refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
    exact (smul_neg _ _).symm

theorem J_pair (x y : E) : J (pair x y) = pair y (-x) := rfl

/-- `J² = -1`. -/
theorem J_J (p : Square E) : J (J p) = -p := by
  obtain ⟨x, y⟩ := p
  change pair (-x) (-y) = -pair x y
  rw [← WithLp.toLp_neg]; rfl

/-- `J` preserves the inner product. -/
theorem inner_J (p q : Square E) : ⟪J p, J q⟫ = ⟪p, q⟫ := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  change ⟪pair y (-x), pair y' (-x')⟫ = ⟪pair x y, pair x' y'⟫
  rw [inner_pair, inner_pair, inner_neg_neg, add_comm]

/-- `J (Mᗮ) = (J M)ᗮ` for each subspace `M`. -/
theorem map_J_orthogonal (M : Submodule ℂ (Square E)) : Mᗮ.map J = (M.map J)ᗮ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rintro _ ⟨m, hm, rfl⟩
    rw [inner_J]
    exact hq m hm
  · intro hp
    refine ⟨-J p, fun m hm => ?_, by rw [_root_.map_neg, J_J, neg_neg]⟩
    rw [← inner_J, _root_.map_neg, J_J, neg_neg]
    exact hp _ ⟨m, hm, rfl⟩

/-- `J² M = M`. -/
theorem map_J_map_J (M : Submodule ℂ (Square E)) : (M.map J).map J = M := by
  ext p
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    rw [J_J]
    exact M.neg_mem hm
  · intro hp
    exact ⟨J (-p), ⟨-p, M.neg_mem hp, rfl⟩, by rw [J_J, neg_neg]⟩

theorem eq_of_G {A B : E →ₗ.[ℂ] E} (h : G A = G B) : A = B := by
  refine eq_of_eq_graph ?_
  ext ⟨x, y⟩
  exact Submodule.ext_iff.1 h (pair x y)

theorem G_closure {A : E →ₗ.[ℂ] E} (h : A.IsClosable) :
    G A.closure = (G A).topologicalClosure := by
  ext ⟨x, y⟩
  refine Iff.trans ?_ mem_closure_G.symm
  rw [h.graph_closure_eq_closure_graph]
  rfl

variable [CompleteSpace E]

/-- Step 1. The graph of the adjoint is the complement of the turned graph. -/
theorem G_adjoint {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) : G A† = ((G A).map J)ᗮ := by
  ext ⟨y, z⟩
  refine (mem_graph_adjoint hA).trans ?_
  have key : ∀ x : A.domain, ⟪pair (A x) (-(x : E)), pair y z⟫ = 0 ↔ ⟪A x, y⟫ = ⟪(x : E), z⟫ := by
    intro x
    rw [inner_pair, inner_neg_left, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro h _ ⟨⟨a, b⟩, hm, rfl⟩
    obtain ⟨ha, rfl⟩ := mem_graph.1 (mem_G.1 hm)
    exact (key ⟨a, ha⟩).2 (h ⟨a, ha⟩)
  · intro h x
    exact (key x).1 (h _ ⟨pair x (A x), A.mem_graph x, rfl⟩)

/-- Step 1. So the adjoint is closed. -/
theorem adjoint_isClosed {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) : A†.IsClosed := by
  have h : _root_.IsClosed (G A† : Set (Square E)) := by
    rw [G_adjoint hA]
    exact Submodule.isClosed_orthogonal _
  exact h.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.continuous

/-- Step 2. The closure of the graph is the complement of the turned graph of the adjoint. -/
theorem closure_G {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) :
    (G A).topologicalClosure = ((G A†).map J)ᗮ := by
  rw [G_adjoint hA, ← map_J_orthogonal (G A), map_J_map_J, Submodule.orthogonal_orthogonal_eq_closure]

/-- Step 2. `(0, y)` is in the closure of the graph exactly if `y ⊥ D(A*)`. -/
theorem vertical_iff {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (y : E) :
    ((0 : E), y) ∈ A.graph.topologicalClosure ↔ y ∈ A†.domainᗮ := by
  rw [← mem_closure_G, closure_G hA]
  have key : ∀ z : A†.domain, ⟪pair (A† z) (-(z : E)), pair 0 y⟫ = 0 ↔ ⟪(z : E), y⟫ = 0 := by
    intro z
    rw [inner_pair, inner_zero_right, zero_add, inner_neg_left, neg_eq_zero]
  constructor
  · intro h z hz
    exact (key ⟨z, hz⟩).1 (h _ ⟨pair z (A† ⟨z, hz⟩), A†.mem_graph ⟨z, hz⟩, rfl⟩)
  · rintro h _ ⟨⟨a, b⟩, hm, rfl⟩
    obtain ⟨ha, rfl⟩ := mem_graph.1 (mem_G.1 hm)
    exact (key ⟨a, ha⟩).2 (h a ha)

/-- Step 2. Closable means that the domain of the adjoint is dense. -/
theorem dense_iff {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) :
    Dense (A†.domain : Set E) ↔ A.IsClosable := by
  have h1 : A.IsClosable ↔ NoWrongLimit A :=
    ⟨fun h => noWrongLimit_of_extension (closure_isClosed h) A.le_closure,
      isClosable_of_noWrongLimit⟩
  rw [h1, noWrongLimit_iff, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact forall_congr' fun y => by rw [vertical_iff hA]

/-- Step 3. The adjoint of the adjoint is the closure. -/
theorem adjoint_adjoint {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (h : A.IsClosable) :
    A†† = A.closure :=
  eq_of_G (by rw [G_adjoint ((dense_iff hA).2 h), ← closure_G hA, G_closure h])

/-- Step 3. An operator and its closure have the same adjoint, since a set and its closure have
the same perpendicular vectors. -/
theorem adjoint_closure {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (h : A.IsClosable) :
    A.closure† = A† := by
  refine eq_of_G ?_
  rw [G_adjoint (hA.mono A.le_closure.1), G_adjoint hA, G_closure h, ← map_J_orthogonal,
    ← map_J_orthogonal, Submodule.orthogonal_closure]

/-- Step 4. The kernel of the adjoint is the complement of the image. -/
theorem kernel_adjoint {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (y : E) :
    (∃ h : y ∈ A†.domain, A† ⟨y, h⟩ = 0) ↔ ∀ x : A.domain, ⟪A x, y⟫ = 0 := by
  rw [← Basics.mem_graph, mem_graph_adjoint hA]
  simp only [inner_zero_right]

/-- Step 4 for `A + c`: the complement of its image is the kernel of `A* + c̄`. -/
theorem mem_image_orthogonal {A : E →ₗ.[ℂ] E} (hA : Dense (A.domain : Set E)) (c : ℂ) (y : E) :
    y ∈ (image A c)ᗮ ↔ ∃ h : y ∈ A†.domain, A† ⟨y, h⟩ + starRingEnd ℂ c • y = 0 := by
  have h := kernel_adjoint (shift_dense hA c) y
  rw [adjoint_shift hA] at h
  refine Iff.trans ?_ h.symm
  constructor
  · exact fun hy x => hy _ ⟨x, rfl⟩
  · rintro hy _ ⟨x, rfl⟩
    exact hy x

/-- **ana.unbounded.adjoint.proof.** Parts (a), (b), (c) for every densely defined operator `A`
in a complex Hilbert space, with the remark on closed operators. -/
theorem adjoint (A : E →ₗ.[ℂ] E) (hA : Dense (A.domain : Set E)) :
    -- (a)
    A†.IsClosed ∧
    -- (b)
    ((Dense (A†.domain : Set E) ↔ ∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B) ∧
      ((∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B) → A†† = A.closure ∧ A.closure† = A†)) ∧
    -- (c)
    (A†.ker : Set E) = {y | ∀ x : A.domain, ⟪A x, y⟫ = 0} ∧
    -- the remark
    (A.IsClosed → A†† = A) := by
  have hc : (∃ B : E →ₗ.[ℂ] E, B.IsClosed ∧ A ≤ B) ↔ A.IsClosable :=
    ⟨fun ⟨B, hB, h⟩ => isClosable_of_noWrongLimit (noWrongLimit_of_extension hB h),
      fun h => ⟨_, closure_isClosed h, A.le_closure⟩⟩
  refine ⟨adjoint_isClosed hA, ⟨(dense_iff hA).trans hc.symm, fun h => ?_⟩, ?_, fun h => ?_⟩
  · exact ⟨adjoint_adjoint hA (hc.1 h), adjoint_closure hA (hc.1 h)⟩
  · ext y
    refine Iff.trans ?_ (kernel_adjoint hA y)
    refine mem_ker_iff.trans ⟨?_, fun ⟨h, e⟩ => ⟨⟨y, h⟩, rfl, e⟩⟩
    rintro ⟨u, rfl, e⟩
    exact ⟨u.2, e⟩
  · have hcl := hc.1 ⟨A, h, le_rfl⟩
    exact (adjoint_adjoint hA hcl).trans (le_antisymm (closure_le hcl h le_rfl) A.le_closure)

end Arche.Lessons.Unbounded.Adjoint
