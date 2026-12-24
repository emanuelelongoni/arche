import Arche.Lessons.Unbounded.Cayley
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Von Neumann's extensions

Certificate for `ana.unbounded.deficiency.proof`: to extend the operator one completes the Cayley
transform to a unitary map of the whole space.
-/

namespace Arche.Lessons.Unbounded.Deficiency

open LinearPMap Filter Topology Basics Closed Adjoint SelfAdjoint Cayley Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The space of all `u` in the domain of `B` with `B u = c u`. -/
def eigen (B : E →ₗ.[ℂ] E) (c : ℂ) : Submodule ℂ E :=
  B.graph.comap (LinearMap.prod LinearMap.id (c • LinearMap.id))

theorem mem_eigen {B : E →ₗ.[ℂ] E} {c : ℂ} {u : E} :
    u ∈ eigen B c ↔ ∃ h : u ∈ B.domain, B ⟨u, h⟩ = c • u := Basics.mem_graph

variable [CompleteSpace E]

/-- `K₊ = {u ∈ D(A*) : A* u = i u}`. -/
noncomputable abbrev Kplus (A : E →ₗ.[ℂ] E) : Submodule ℂ E := eigen A† I

/-- `K₋ = {v ∈ D(A*) : A* v = -i v}`. -/
noncomputable abbrev Kminus (A : E →ₗ.[ℂ] E) : Submodule ℂ E := eigen A† (-I)

/-- The graph of `A_W`: all pairs `(x + u - W u, A x + i u + i W u)`. -/
noncomputable def graphW (A : E →ₗ.[ℂ] E) (W : Kplus A ≃ₗᵢ[ℂ] Kminus A) : Submodule ℂ (E × E) :=
  LinearMap.range (LinearMap.coprod
    (LinearMap.prod A.domain.subtype A.toFun)
    (LinearMap.prod ((Kplus A).subtype - (Kminus A).subtype ∘ₗ W.toLinearEquiv.toLinearMap)
      (I • ((Kplus A).subtype + (Kminus A).subtype ∘ₗ W.toLinearEquiv.toLinearMap))))

/-- The operator `A_W`. -/
noncomputable def extW (A : E →ₗ.[ℂ] E) (W : Kplus A ≃ₗᵢ[ℂ] Kminus A) : E →ₗ.[ℂ] E :=
  (graphW A W).toLinearPMap

theorem mem_graphW {A : E →ₗ.[ℂ] E} {W : Kplus A ≃ₗᵢ[ℂ] Kminus A} {a b : E} :
    (a, b) ∈ graphW A W ↔ ∃ (x : A.domain) (u : Kplus A),
      (x : E) + ((u : E) - W u) = a ∧ A x + I • ((u : E) + W u) = b := by
  constructor
  · rintro ⟨⟨x, u⟩, h⟩
    exact ⟨x, u, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  · rintro ⟨x, u, rfl, rfl⟩
    exact ⟨(x, u), rfl⟩

section Steps

variable {A : E →ₗ.[ℂ] E}

/-- Step 1. `K₊ = Mᗮ`. -/
theorem Kplus_eq (hA : Symmetric A) : Kplus A = (image A I)ᗮ := by
  ext y
  rw [mem_image_orthogonal hA.dense, mem_eigen, conj_I]
  refine exists_congr fun h => ?_
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]

/-- Step 1. `K₋ = Nᗮ`. -/
theorem Kminus_eq (hA : Symmetric A) : Kminus A = (image A (-I))ᗮ := by
  ext y
  rw [mem_image_orthogonal hA.dense, mem_eigen, _root_.map_neg, conj_I, neg_neg]
  refine exists_congr fun h => ?_
  rw [neg_smul, eq_neg_iff_add_eq_zero]

theorem isClosed_M (hA : Symmetric A) (hc : A.IsClosed) :
    _root_.IsClosed (image A I : Set E) := (cayley_transform.1 A hA hc).1

theorem isClosed_N (hA : Symmetric A) (hc : A.IsClosed) :
    _root_.IsClosed (image A (-I) : Set E) := (cayley_transform.1 A hA hc).2.1

/-- As `M` is closed, `H = M ⊕ K₊`. -/
theorem compl_M (hA : Symmetric A) (hc : A.IsClosed) : IsCompl (image A I) (Kplus A) := by
  have : CompleteSpace (image A I) := (isClosed_M hA hc).completeSpace_coe
  rw [Kplus_eq hA]
  exact Submodule.isCompl_orthogonal _

theorem compl_N (hA : Symmetric A) (hc : A.IsClosed) : IsCompl (image A (-I)) (Kminus A) := by
  have : CompleteSpace (image A (-I)) := (isClosed_N hA hc).completeSpace_coe
  rw [Kminus_eq hA]
  exact Submodule.isCompl_orthogonal _

/-- Step 2. Existence of the decomposition of `D(A*)`. -/
theorem exists_decomposition (hA : Symmetric A) (hc : A.IsClosed) (y : E) (hy : y ∈ A†.domain) :
    ∃ (x : A.domain) (u : Kplus A) (v : Kminus A), y = x + u + v := by
  -- `(A* + i) y = (A + i) x + k`
  obtain ⟨m, hm, k, hk, e⟩ := Submodule.mem_sup.1
    ((compl_M hA hc).sup_eq_top ▸ Submodule.mem_top : A† ⟨y, hy⟩ + I • y ∈ image A I ⊔ Kplus A)
  obtain ⟨x, rfl⟩ := mem_image.1 hm
  have hu : ((2 * I)⁻¹ : ℂ) • k ∈ Kplus A := (Kplus A).smul_mem _ hk
  -- `v = y - x - u` satisfies `(A* + i) v = 0`
  have h1 : (y, A† ⟨y, hy⟩) ∈ A†.graph := A†.mem_graph ⟨y, hy⟩
  have h2 : ((x : E), A x) ∈ A†.graph := le_graph_of_le (symmetric_iff.1 hA).2 (A.mem_graph x)
  have h3 : (((2 * I)⁻¹ : ℂ) • k, I • ((2 * I)⁻¹ : ℂ) • k) ∈ A†.graph := hu
  have h4 := A†.graph.sub_mem (A†.graph.sub_mem h1 h2) h3
  have hv : y - x - ((2 * I)⁻¹ : ℂ) • k ∈ Kminus A := by
    change (_, (-I) • (y - x - ((2 * I)⁻¹ : ℂ) • k)) ∈ A†.graph
    convert h4 using 2
    change _ = A† ⟨y, hy⟩ - A x - I • ((2 * I)⁻¹ : ℂ) • k
    have hk2 : k = (2 * I) • ((2 * I)⁻¹ : ℂ) • k :=
      (smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) k).symm
    have e' : A† ⟨y, hy⟩ = A x + I • (x : E) + (2 * I) • ((2 * I)⁻¹ : ℂ) • k - I • y := by
      rw [← hk2, e, add_sub_cancel_right]
    rw [e']
    module
  exact ⟨x, ⟨_, hu⟩, ⟨_, hv⟩, by change y = _ + _ + (_ - _ - _); abel⟩

/-- Step 2. Uniqueness: apply `A* + i` to `x + u + v = 0`; the two terms are perpendicular. -/
theorem unique_decomposition (hA : Symmetric A) (x : A.domain) (u : Kplus A) (v : Kminus A)
    (h : (x : E) + u + v = 0) : x = 0 ∧ u = 0 ∧ v = 0 := by
  have h2 : ((x : E), A x) ∈ A†.graph := le_graph_of_le (symmetric_iff.1 hA).2 (A.mem_graph x)
  have h3 : ((u : E), I • (u : E)) ∈ A†.graph := u.2
  have h4 : ((v : E), (-I) • (v : E)) ∈ A†.graph := v.2
  have h5 := A†.graph.add_mem (A†.graph.add_mem h2 h3) h4
  have h6 : A x + I • (u : E) + (-I) • (v : E) = 0 := graph_fst_eq_zero_snd _ h5 h
  have h7 : (A x + I • (x : E)) + (2 * I) • (u : E) = 0 := by
    have : (v : E) = -((x : E) + u) := (neg_eq_of_add_eq_zero_right h).symm
    rw [this] at h6
    rw [← h6]; module
  have hperp : ⟪A x + I • (x : E), (2 * I) • (u : E)⟫ = 0 := by
    have hu : (u : E) ∈ (image A I)ᗮ := Kplus_eq hA ▸ u.2
    have hu' : ⟪A x + I • (x : E), (u : E)⟫ = 0 := hu _ ⟨x, rfl⟩
    rw [inner_smul_right, hu', mul_zero]
  have hx0 : A x + I • (x : E) = 0 := by
    rw [add_eq_zero_iff_eq_neg'.1 h7, inner_neg_right, neg_eq_zero, inner_self_eq_zero] at hperp
    exact hperp
  have hu0 : u = 0 := by
    rw [hx0, zero_add] at h7
    exact Subtype.ext ((smul_eq_zero.1 h7).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  have hx : x = 0 := injective_plus hA (hx0.trans (_root_.map_zero _).symm)
  refine ⟨hx, hu0, Subtype.ext ?_⟩
  rw [hx, hu0] at h
  simpa using h

/-- `U` completes the Cayley transform `V` of `A` by `W`. -/
def Completes (hA : Symmetric A) (W : Kplus A ≃ₗᵢ[ℂ] Kminus A) (U : E ≃ₗᵢ[ℂ] E) : Prop :=
  ∀ (y : image A I) (u : Kplus A), U (y + u) = (cayley hA y : E) + W u

/-- Step 3. A unitary map that extends `V` maps `K₊` onto `K₋`. -/
theorem exists_W (hA : Symmetric A) (U : E ≃ₗᵢ[ℂ] E)
    (hU : ∀ y : image A I, U y = cayley hA y) : ∃ W, Completes hA W U := by
  have h1 : (image A I).map U.toLinearEquiv.toLinearMap = image A (-I) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hU ⟨y, hy⟩).symm ▸ (cayley hA ⟨y, hy⟩).2
    · intro hz
      obtain ⟨y, hy⟩ := (cayley hA).surjective ⟨z, hz⟩
      exact ⟨y, y.2, (hU y).trans (congrArg Subtype.val hy)⟩
  have h2 : (Kplus A).map U.toLinearEquiv.toLinearMap = Kminus A := by
    rw [Kplus_eq hA, Kminus_eq hA, ← h1]
    exact Submodule.map_orthogonal_equiv _ U
  let W : Kplus A ≃ₗᵢ[ℂ] Kminus A :=
    { toLinearEquiv := U.toLinearEquiv.ofSubmodules (Kplus A) (Kminus A) h2
      norm_map' := fun u => U.norm_map u }
  refine ⟨W, fun y u => ?_⟩
  rw [_root_.map_add, hU]
  rfl

/-- Step 3. Each `W` gives the unitary map `V' (y + u) = V y + W u`. -/
theorem exists_U (hA : Symmetric A) (hc : A.IsClosed) (W : Kplus A ≃ₗᵢ[ℂ] Kminus A) :
    ∃ U, Completes hA W U := by
  let eM := Submodule.prodEquivOfIsCompl _ _ (compl_M hA hc)
  let eN := Submodule.prodEquivOfIsCompl _ _ (compl_N hA hc)
  let T : E ≃ₗ[ℂ] E := eM.symm.trans
    (((cayley hA).toLinearEquiv.prodCongr W.toLinearEquiv).trans eN)
  have hT : ∀ (y : image A I) (u : Kplus A), T (y + u) = (cayley hA y : E) + W u := by
    intro y u
    have : eM.symm ((y : E) + u) = (y, u) := (LinearEquiv.symm_apply_eq _).2 rfl
    change eN (((cayley hA).toLinearEquiv.prodCongr W.toLinearEquiv) (eM.symm ((y : E) + u))) = _
    rw [this]
    rfl
  refine ⟨{ toLinearEquiv := T, norm_map' := fun z => ?_ }, hT⟩
  obtain ⟨⟨y, u⟩, rfl⟩ := eM.surjective z
  change ‖T ((y : E) + u)‖ = ‖(y : E) + u‖
  have o1 : ⟪(y : E), (u : E)⟫ = 0 := (Kplus_eq hA ▸ u.2 : (u : E) ∈ (image A I)ᗮ) _ y.2
  have o2 : ⟪(cayley hA y : E), (W u : E)⟫ = 0 :=
    (Kminus_eq hA ▸ (W u).2 : (W u : E) ∈ (image A (-I))ᗮ) _ (cayley hA y).2
  rw [hT, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), o1, o2]
  have n1 : ‖(cayley hA y : E)‖ = ‖(y : E)‖ := (cayley hA).norm_map y
  have n2 : ‖(W u : E)‖ = ‖(u : E)‖ := W.norm_map u
  rw [n1, n2]

/-- Step 3. If `U` completes `V` by `W` and is the Cayley transform of `B`, then `B = A_W`. -/
theorem graph_eq (hA : Symmetric A) (hc : A.IsClosed) {W : Kplus A ≃ₗᵢ[ℂ] Kminus A}
    {U : E ≃ₗᵢ[ℂ] E} (hU : Completes hA W U) {B : E →ₗ.[ℂ] E} (hB : IsCayley B ⊤ ⊤ (onTop U)) :
    B.graph = graphW A W := by
  have hC := cayley_spec hA
  -- the vectors of `D(B)` are `(y - V y) + (u - W u)`, and `B` maps them as `A_W` does
  have key : ∀ (y : image A I) (u : Kplus A),
      ((y : E) - cayley hA y + ((u : E) - W u),
        I • ((y : E) + cayley hA y) + I • ((u : E) + W u)) ∈ B.graph := by
    intro y u
    have h := Basics.mem_graph.2 (hB.apply ⟨(y : E) + u, trivial⟩)
    rw [onTop_apply, hU] at h
    change (((y : E) + u) - (cayley hA y + W u), I • (((y : E) + u) + (cayley hA y + W u))) ∈
      B.graph at h
    convert h using 2
    · abel
    · module
  ext ⟨a, b⟩
  rw [mem_graphW]
  constructor
  · intro hab
    obtain ⟨ha, rfl⟩ := Basics.mem_graph.1 hab
    obtain ⟨⟨z, _⟩, hz⟩ : a ∈ Set.range (fun y : (⊤ : Submodule ℂ E) => (y : E) - onTop U y) :=
      hB.range ▸ ha
    obtain ⟨⟨y, u⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ (compl_M hA hc)).surjective z
    obtain ⟨hd, e⟩ := hC.apply y
    have h := key y u
    have ea : (y : E) - cayley hA y + ((u : E) - W u) = a := by
      rw [← hz]
      change _ = ((y : E) + u) - U ((y : E) + u)
      rw [hU]; abel
    refine ⟨⟨_, hd⟩, u, ea, ?_⟩
    rw [e]
    exact mem_graph_snd_inj B h hab ea
  · rintro ⟨x, u, rfl, rfl⟩
    obtain ⟨y, hy⟩ : (x : E) ∈ Set.range (fun y : image A I => (y : E) - cayley hA y) :=
      hC.range ▸ x.2
    obtain ⟨hd, e⟩ := hC.apply y
    have hx : (⟨_, hd⟩ : A.domain) = x := Subtype.ext hy
    rw [hx] at e
    have h := key y u
    rwa [← e, show (y : E) - cayley hA y = x from hy] at h

theorem eq_extW (hA : Symmetric A) (hc : A.IsClosed) {W : Kplus A ≃ₗᵢ[ℂ] Kminus A}
    {U : E ≃ₗᵢ[ℂ] E} (hU : Completes hA W U) {B : E →ₗ.[ℂ] E} (hB : IsCayley B ⊤ ⊤ (onTop U)) :
    extW A W = B := by
  refine eq_of_eq_graph ?_
  have h := graph_eq hA hc hU hB
  rw [extW, Submodule.toLinearPMap_graph_eq, h]
  rw [← h]
  exact fun p hp h0 => graph_fst_eq_zero_snd B hp h0

theorem Completes.apply {hA : Symmetric A} {W : Kplus A ≃ₗᵢ[ℂ] Kminus A} {U : E ≃ₗᵢ[ℂ] E}
    (hU : Completes hA W U) (y : image A I) : U y = cayley hA y := by
  have h := hU y 0
  simpa using h

/-- Step 3. `V'` belongs to a self-adjoint operator, because the image of `1 - V'` contains
`D(A)`. -/
theorem exists_B (hA : Symmetric A) {W : Kplus A ≃ₗᵢ[ℂ] Kminus A}
    {U : E ≃ₗᵢ[ℂ] E} (hU : Completes hA W U) :
    ∃ B : E →ₗ.[ℂ] E, IsSelfAdjoint B ∧ A ≤ B ∧ IsCayley B ⊤ ⊤ (onTop U) := by
  have hC := cayley_spec hA
  have hd : DenseRange fun y : (⊤ : Submodule ℂ E) => (y : E) - onTop U y := by
    refine hA.dense.mono ?_
    rw [← hC.range]
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨y, trivial⟩, congrArg ((y : E) - ·) (hU.apply y)⟩
  obtain ⟨B, hB, hBU⟩ := exists_of_unitary U fun y hy =>
    congrArg Subtype.val (fixed_eq_zero (onTop U) hd ⟨y, trivial⟩ hy)
  exact ⟨B, hB, hC.le hBU fun y => ⟨trivial, hU.apply y⟩, hBU⟩

/-- Step 3. `A_W` is a self-adjoint extension of `A`. -/
theorem extW_spec (hA : Symmetric A) (hc : A.IsClosed) (W : Kplus A ≃ₗᵢ[ℂ] Kminus A) :
    IsSelfAdjoint (extW A W) ∧ A ≤ extW A W ∧ (extW A W).graph = graphW A W := by
  obtain ⟨U, hU⟩ := exists_U hA hc W
  obtain ⟨B, hB, hAB, hBU⟩ := exists_B hA hU
  rw [eq_extW hA hc hU hBU]
  exact ⟨hB, hAB, graph_eq hA hc hU hBU⟩

/-- Step 3. Every self-adjoint extension is an `A_W`. -/
theorem exists_extW (hA : Symmetric A) (hc : A.IsClosed) {B : E →ₗ.[ℂ] E} (hB : IsSelfAdjoint B)
    (hAB : A ≤ B) : ∃ W, extW A W = B := by
  obtain ⟨U, hU⟩ := exists_unitary hB
  obtain ⟨W, hW⟩ := exists_W hA U fun y => ((cayley_spec hA).extends hU hAB y).2
  exact ⟨W, eq_extW hA hc hW hU⟩

/-- Step 3. Different `W` give different operators. -/
theorem extW_injective (hA : Symmetric A) (hc : A.IsClosed) : Function.Injective (extW A) := by
  intro W W' h
  obtain ⟨U, hU⟩ := exists_U hA hc W
  obtain ⟨U', hU'⟩ := exists_U hA hc W'
  obtain ⟨B, -, -, hB⟩ := exists_B hA hU
  obtain ⟨B', -, -, hB'⟩ := exists_B hA hU'
  rw [eq_extW hA hc hU hB, eq_extW hA hc hU' hB'] at h
  subst h
  refine LinearIsometryEquiv.ext fun u => Subtype.ext ?_
  have e : (U' u : E) = U u := (hB.extends hB' le_rfl ⟨u, trivial⟩).2
  have h1 := hU 0 u
  have h2 := hU' 0 u
  simp only [Submodule.coe_zero, zero_add, _root_.map_zero] at h1 h2
  rw [← h1, ← h2, e]

/-- Step 4. A closed subspace is everything if its complement is zero. -/
theorem eq_top_iff_orthogonal {M : Submodule ℂ E} (hM : _root_.IsClosed (M : Set E)) :
    M = ⊤ ↔ Mᗮ = ⊥ := by
  rw [← Submodule.topologicalClosure_eq_top_iff, hM.submodule_topologicalClosure_eq]

end Steps

/-- **ana.unbounded.deficiency.proof.** Parts (a), (b), (c) for every closed symmetric operator in
a complex Hilbert space. -/
theorem deficiency (A : E →ₗ.[ℂ] E) (hA : Symmetric A) (hc : A.IsClosed) :
    -- (a)
    (∀ y ∈ A†.domain, ∃! p : A.domain × Kplus A × Kminus A, y = (p.1 : E) + p.2.1 + p.2.2) ∧
    -- (b)
    ((∀ W : Kplus A ≃ₗᵢ[ℂ] Kminus A,
        ((extW A W).domain : Set E) = {y | ∃ (x : A.domain) (u : Kplus A), y = (x : E) + u - W u} ∧
        (∀ (x : A.domain) (u : Kplus A), ∃ h : (x : E) + u - W u ∈ (extW A W).domain,
          extW A W ⟨_, h⟩ = A x + I • (u : E) + I • (W u : E)) ∧
        IsSelfAdjoint (extW A W) ∧ A ≤ extW A W) ∧
      Set.BijOn (extW A) Set.univ {B | IsSelfAdjoint B ∧ A ≤ B}) ∧
    -- (c)
    (IsSelfAdjoint A ↔ Module.rank ℂ (Kplus A) = 0 ∧ Module.rank ℂ (Kminus A) = 0) ∧
    (FiniteDimensional ℂ (Kplus A) → FiniteDimensional ℂ (Kminus A) →
      ((∃ B : E →ₗ.[ℂ] E, IsSelfAdjoint B ∧ A ≤ B) ↔
        Module.finrank ℂ (Kplus A) = Module.finrank ℂ (Kminus A))) ∧
    (¬(FiniteDimensional ℂ (Kplus A) ↔ FiniteDimensional ℂ (Kminus A)) →
      ¬∃ B : E →ₗ.[ℂ] E, IsSelfAdjoint B ∧ A ≤ B) := by
  refine ⟨fun y hy => ?_, ⟨fun W => ?_, fun W _ => ?_, (extW_injective hA hc).injOn, ?_⟩,
    ?_, fun _ _ => ⟨?_, fun h => ?_⟩, fun hn => ?_⟩
  · obtain ⟨x, u, v, h⟩ := exists_decomposition hA hc y hy
    refine ⟨(x, u, v), h, ?_⟩
    rintro ⟨x', u', v'⟩ (h' : y = (x' : E) + u' + v')
    have h0 : ((x' - x : A.domain) : E) + (u' - u : Kplus A) + (v' - v : Kminus A) = 0 := by
      change ((x' : E) - x) + ((u' : E) - u) + ((v' : E) - v) = 0
      rw [show ((x' : E) - x) + ((u' : E) - u) + ((v' : E) - v) =
        ((x' : E) + u' + v') - ((x : E) + u + v) by abel, ← h', ← h, sub_self]
    obtain ⟨h1, h2, h3⟩ := unique_decomposition hA _ _ _ h0
    rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3]
  · obtain ⟨h1, h2, h3⟩ := extW_spec hA hc W
    have hm : ∀ (x : A.domain) (u : Kplus A), ∃ h : (x : E) + u - W u ∈ (extW A W).domain,
        extW A W ⟨_, h⟩ = A x + I • (u : E) + I • (W u : E) := by
      intro x u
      refine Basics.mem_graph.1 ?_
      rw [h3, mem_graphW]
      exact ⟨x, u, by abel, by rw [smul_add, add_assoc]⟩
    refine ⟨?_, hm, h1, h2⟩
    ext y
    constructor
    · intro hy
      obtain ⟨x, u, e, -⟩ := mem_graphW.1 (h3 ▸ (extW A W).mem_graph ⟨y, hy⟩)
      exact ⟨x, u, (show (x : E) + (u - W u) = y from e).symm.trans (by abel)⟩
    · rintro ⟨x, u, rfl⟩
      exact (hm x u).1
  · exact ⟨(extW_spec hA hc W).1, (extW_spec hA hc W).2.1⟩
  · rintro B ⟨hB, hAB⟩
    obtain ⟨W, hW⟩ := exists_extW hA hc hB hAB
    exact ⟨W, trivial, hW⟩
  · rw [isSelfAdjoint_iff_top hA, eq_top_iff_orthogonal (isClosed_M hA hc),
      eq_top_iff_orthogonal (isClosed_N hA hc), ← Kplus_eq hA, ← Kminus_eq hA]
    exact and_congr Submodule.rank_eq_zero.symm Submodule.rank_eq_zero.symm
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨W, -⟩ := exists_extW hA hc hB hAB
    exact W.toLinearEquiv.finrank_eq
  · have W := (stdOrthonormalBasis ℂ (Kplus A)).equiv (stdOrthonormalBasis ℂ (Kminus A))
      (finCongr h)
    exact ⟨_, (extW_spec hA hc W).1, (extW_spec hA hc W).2.1⟩
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨W, -⟩ := exists_extW hA hc hB hAB
    exact hn ⟨fun _ => W.toLinearEquiv.finiteDimensional,
      fun _ => W.symm.toLinearEquiv.finiteDimensional⟩

end Arche.Lessons.Unbounded.Deficiency
