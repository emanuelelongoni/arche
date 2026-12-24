import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! The structure of an isometry of a Hilbert space (Wold). -/

namespace Arche.Lessons.CStarAlgebras.Wold

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `L = {x : V* x = 0}`. -/
noncomputable def lost (V : H →L[ℂ] H) : Submodule ℂ H := LinearMap.ker (star V).toLinearMap

/-- `V^n(L)`. -/
noncomputable def layer (V : H →L[ℂ] H) (n : ℕ) : Submodule ℂ H :=
  (lost V).map (V ^ n).toLinearMap

/-- `V^n(H)`. -/
noncomputable def image (V : H →L[ℂ] H) (n : ℕ) : Submodule ℂ H := LinearMap.range (V ^ n).toLinearMap

/-- The unitary part, the intersection of all `V^n(H)`. -/
noncomputable def unitaryPart (V : H →L[ℂ] H) : Submodule ℂ H := ⨅ n, image V n

/-- The shift part, the closed sum of all `V^n(L)`. -/
noncomputable def shiftPart (V : H →L[ℂ] H) : Submodule ℂ H := (⨆ n, layer V n).topologicalClosure

theorem mem_lost {V : H →L[ℂ] H} {x : H} : x ∈ lost V ↔ star V x = 0 := Iff.rfl

omit [CompleteSpace H] in
theorem mem_unitaryPart {V : H →L[ℂ] H} {x : H} :
    x ∈ unitaryPart V ↔ ∀ n, ∃ y, (V ^ n) y = x := by
  simp only [unitaryPart, Submodule.mem_iInf]; rfl

variable {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖)

omit [CompleteSpace H] in
theorem pow_norm (hV : ∀ x, ‖V x‖ = ‖x‖) (n : ℕ) (x : H) : ‖(V ^ n) x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ']; exact (hV _).trans ih

omit [CompleteSpace H] in
theorem inner_pow (hV : ∀ x, ‖V x‖ = ‖x‖) (n : ℕ) (x y : H) :
    inner ℂ ((V ^ n) x) ((V ^ n) y) = inner ℂ x y :=
  LinearIsometry.inner_map_map ⟨(V ^ n).toLinearMap, pow_norm hV n⟩ x y

include hV

theorem star_mul : star V * V = 1 := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  change inner ℂ (adjoint V (V x)) y = inner ℂ x y
  rw [adjoint_inner_left]
  simpa using inner_pow hV 1 x y

theorem star_apply (x : H) : star V (V x) = x := DFunLike.congr_fun (star_mul hV) x

omit hV in
/-- `L` is the orthogonal complement of `V(H)`. -/
theorem lost_eq : lost V = (LinearMap.range V.toLinearMap)ᗮ := by
  ext x
  rw [mem_lost, Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨y, rfl⟩
    change inner ℂ (V y) x = 0
    rw [← adjoint_inner_right]
    exact (congrArg (inner ℂ y) h).trans (inner_zero_right _)
  · intro h
    refine ext_inner_left ℂ fun y => ?_
    rw [inner_zero_right]
    exact (adjoint_inner_right V y x).trans (h _ ⟨y, rfl⟩)

/-- The image of an isometry is complete. -/
theorem image_closed (n : ℕ) : IsClosed (image V n : Set H) := by
  have h : Isometry (V ^ n) := AddMonoidHomClass.isometry_of_norm _ (pow_norm hV n)
  exact h.isClosedEmbedding.isClosed_range

/-- Step 1. `V^k(L)` is perpendicular to `V^n(H)` for `k < n`. -/
theorem layer_perp_image {k n : ℕ} (h : k < n) {x y : H} (hx : x ∈ layer V k)
    (hy : y ∈ image V n) : inner ℂ x y = 0 := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  change inner ℂ ((V ^ k) l) ((V ^ (k + d + 1)) z) = 0
  rw [add_assoc, pow_add, pow_succ']
  change inner ℂ ((V ^ k) l) ((V ^ k) (V ((V ^ d) z))) = 0
  rw [inner_pow hV, ← adjoint_inner_left]
  exact (congrArg (fun u => inner ℂ u ((V ^ d) z)) hl).trans (inner_zero_left _)

theorem layer_perp {m n : ℕ} (h : m ≠ n) {x y : H} (hx : x ∈ layer V m) (hy : y ∈ layer V n) :
    inner ℂ x y = 0 := by
  have sub : ∀ (n : ℕ) (y : H), y ∈ layer V n → y ∈ image V n := by
    rintro n _ ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
  rcases h.lt_or_gt with h | h
  · exact layer_perp_image hV h hx (sub n y hy)
  · rw [← inner_conj_symm, layer_perp_image hV h hy (sub m x hx), map_zero]

/-- Step 1. The space is the sum of `L, V(L), …, V^{n-1}(L)` and `V^n(H)`. -/
theorem split (n : ℕ) (x : H) :
    ∃ l : ℕ → lost V, ∃ y, x = ∑ k ∈ Finset.range n, (V ^ k) (l k) + (V ^ n) y := by
  induction n with
  | zero => exact ⟨0, x, by simp⟩
  | succ n ih =>
    obtain ⟨l, y, e⟩ := ih
    -- split `y` along `H = L ⊕ V(H)`
    have cl : IsClosed (LinearMap.range V.toLinearMap : Set H) := by
      simpa [image] using image_closed hV 1
    have : CompleteSpace (LinearMap.range V.toLinearMap) := cl.completeSpace_coe
    obtain ⟨_, ⟨w, rfl⟩, z, hz, e'⟩ :=
      (LinearMap.range V.toLinearMap).exists_add_mem_mem_orthogonal y
    rw [← lost_eq] at hz
    refine ⟨Function.update l n ⟨z, hz⟩, w, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    have : ∑ k ∈ Finset.range n, (V ^ k) (Function.update l n ⟨z, hz⟩ k : H) =
        ∑ k ∈ Finset.range n, (V ^ k) (l k : H) :=
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_range.mp hk).ne]
    rw [this, e, e', map_add, pow_succ]
    change _ = _ + (V ^ n) z + (V ^ n) (V w)
    change _ + ((V ^ n) (V w) + _) = _
    abel

/-- Step 2. The orthogonal complement of the sum of the layers is the unitary part. -/
theorem layers_perp : (⨆ n, layer V n)ᗮ = unitaryPart V := by
  ext x
  rw [mem_unitaryPart, Submodule.mem_orthogonal]
  constructor
  · intro h n
    obtain ⟨l, y, e⟩ := split hV n x
    set s := ∑ k ∈ Finset.range n, (V ^ k) (l k : H)
    have mem : s ∈ ⨆ n, layer V n := Submodule.sum_mem _ fun k _ =>
      (le_iSup (layer V) k) ⟨l k, (l k).2, rfl⟩
    have sy : inner ℂ s ((V ^ n) y) = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun k hk => layer_perp_image hV (Finset.mem_range.mp hk)
        ⟨l k, (l k).2, rfl⟩ ⟨y, rfl⟩
    have s0 : s = 0 := by
      have := h s mem
      rwa [e, inner_add_right, sy, add_zero, inner_self_eq_zero] at this
    exact ⟨y, by rw [e, s0, zero_add]⟩
  · intro h u hu
    induction hu using Submodule.iSup_induction' with
    | mem n u hu =>
      obtain ⟨y, hy⟩ := h (n + 1)
      exact layer_perp_image hV n.lt_succ_self hu ⟨y, hy⟩
    | zero => exact inner_zero_left _
    | add u v _ _ a b => rw [inner_add_left, a, b, add_zero]

/-- Step 2. The orthogonal complement of the shift part is the unitary part. -/
theorem shiftPart_perp : (shiftPart V)ᗮ = unitaryPart V := by
  rw [shiftPart, Submodule.orthogonal_closure, layers_perp hV]

theorem unitaryPart_perp : (unitaryPart V)ᗮ = shiftPart V := by
  rw [← layers_perp hV, Submodule.orthogonal_orthogonal_eq_closure, shiftPart]

omit [CompleteSpace H] hV in
/-- Step 3. `V` maps the unitary part into itself. -/
theorem unitary_map {x : H} (hx : x ∈ unitaryPart V) : V x ∈ unitaryPart V := by
  rw [mem_unitaryPart] at hx ⊢
  intro n
  obtain ⟨y, rfl⟩ := hx n
  exact ⟨V y, DFunLike.congr_fun ((pow_succ V n).symm.trans (pow_succ' V n)) y⟩

theorem unitary_star {x : H} (hx : x ∈ unitaryPart V) :
    star V x ∈ unitaryPart V ∧ V (star V x) = x := by
  have h := mem_unitaryPart.mp hx
  have step (n : ℕ) (y : H) : star V ((V ^ (n + 1)) y) = (V ^ n) y := by
    rw [pow_succ']; exact star_apply hV _
  constructor
  · rw [mem_unitaryPart]
    intro n
    obtain ⟨y, rfl⟩ := h (n + 1)
    exact ⟨y, (step n y).symm⟩
  · obtain ⟨y, rfl⟩ := h 1
    rw [step 0 y, pow_one]; rfl

/-- Step 4. The orthogonal complement of the unitary part is mapped to itself. -/
theorem shift_map {x : H} (hx : x ∈ shiftPart V) : V x ∈ shiftPart V := by
  rw [← unitaryPart_perp hV, Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [← adjoint_inner_left]
  exact hx _ (unitary_star hV hu).1

theorem shift_star {x : H} (hx : x ∈ shiftPart V) : star V x ∈ shiftPart V := by
  rw [← unitaryPart_perp hV, Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  exact (adjoint_inner_right V u x).trans (hx _ (unitary_map hu))

omit hV in
/-- The isometry `l ↦ V^n l` from `L`. -/
noncomputable def layerMap (hV : ∀ x, ‖V x‖ = ‖x‖) (n : ℕ) : lost V →ₗᵢ[ℂ] H where
  toLinearMap := (V ^ n).toLinearMap ∘ₗ (lost V).subtype
  norm_map' x := pow_norm hV n x

omit hV in
theorem layerFamily (hV : ∀ x, ‖V x‖ = ‖x‖) :
    OrthogonalFamily ℂ (fun _ : ℕ => lost V) (layerMap hV) := fun _ _ h v w =>
  layer_perp hV h ⟨v, v.2, rfl⟩ ⟨w, w.2, rfl⟩

omit hV in
theorem lost_complete : CompleteSpace (lost V) :=
  (isClosed_singleton.preimage (star V).continuous : IsClosed (lost V : Set H)).completeSpace_coe

omit hV in
/-- `(l₀, l₁, …) ↦ ∑ V^n lₙ` on the square summable sequences in `L`. -/
noncomputable def sequences (hV : ∀ x, ‖V x‖ = ‖x‖) : lp (fun _ : ℕ => lost V) 2 →ₗᵢ[ℂ] H :=
  (layerFamily hV).linearIsometry

theorem sequences_range : LinearMap.range (sequences hV).toLinearMap = shiftPart V := by
  have := lost_complete (V := V)
  refine (layerFamily hV).range_linearIsometry.trans ?_
  rw [shiftPart]
  congr 1
  refine iSup_congr fun n => ?_
  ext x
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨l, l.2, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩

omit hV [CompleteSpace H] in
theorem memℓp_iff {E : Type*} [NormedAddCommGroup E] (l : ℕ → E) :
    Memℓp l 2 ↔ Summable fun n => ‖l n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- Step 4. A square summable sequence in `L` gives an element of the shift part. -/
theorem sum_mem {l : ℕ → lost V} (hl : Summable fun n => ‖l n‖ ^ 2) :
    ∃ x ∈ shiftPart V, HasSum (fun n => (V ^ n) (l n : H)) x := by
  refine ⟨sequences hV ⟨l, (memℓp_iff l).mpr hl⟩, ?_, ?_⟩
  · rw [← sequences_range hV]; exact ⟨_, rfl⟩
  · exact (layerFamily hV).hasSum_linearIsometry ⟨l, (memℓp_iff l).mpr hl⟩

/-- Step 4. Every element of the shift part has exactly one sequence of components. -/
theorem components {x : H} (hx : x ∈ shiftPart V) :
    ∃! l : ℕ → lost V, (Summable fun n => ‖l n‖ ^ 2) ∧ HasSum (fun n => (V ^ n) (l n : H)) x := by
  rw [← sequences_range hV] at hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a, ⟨(memℓp_iff _).mp a.2, (layerFamily hV).hasSum_linearIsometry a⟩, ?_⟩
  rintro l ⟨hl, hs⟩
  have : sequences hV ⟨l, (memℓp_iff l).mpr hl⟩ = sequences hV a :=
    ((layerFamily hV).hasSum_linearIsometry ⟨l, (memℓp_iff l).mpr hl⟩).unique hs
  exact congrArg (fun b : lp (fun _ : ℕ => lost V) 2 => (b : ℕ → lost V))
    ((sequences hV).injective this)

omit hV in
/-- `(0, l₀, l₁, …)`. -/
def push {E : Type*} [Zero E] (l : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => l n

omit hV in
/-- Step 4. `V` acts as the shift of the sequences. -/
theorem shifts {l : ℕ → lost V} {x : H} (hs : HasSum (fun n => (V ^ n) (l n : H)) x) :
    HasSum (fun n => (V ^ n) ((push l n : lost V) : H)) (V x) := by
  have h := hs.mapL V
  rw [← hasSum_nat_add_iff' 1]
  simpa [push, pow_succ', ← mul_apply] using h

/-- `V` is unitary if and only if `L = 0`. -/
theorem unitary_iff : V ∈ unitary (H →L[ℂ] H) ↔ lost V = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have e : V (star V x) = x := DFunLike.congr_fun h.2 x
    rw [mem_lost.mp hx, map_zero] at e
    exact e.symm
  · intro h
    refine ⟨star_mul hV, ?_⟩
    ext x
    obtain ⟨l, y, e⟩ := split hV 1 x
    have l0 : (l 0 : H) = 0 := by
      exact (Submodule.mem_bot ℂ).mp (h ▸ (l 0).2 : (l 0 : H) ∈ (⊥ : Submodule ℂ H))
    have e' : x = V y := by simpa [l0] using e
    change V (star V x) = x
    rw [e', star_apply hV]

/-- A unit vector of `L` generates an orthonormal family. -/
theorem orbit {l : H} (hl : l ∈ lost V) (h1 : ‖l‖ = 1) : Orthonormal ℂ fun n : ℕ => (V ^ n) l :=
  ⟨fun n => (pow_norm hV n l).trans h1, fun _ _ h => layer_perp hV h ⟨l, hl, rfl⟩ ⟨l, hl, rfl⟩⟩

omit hV in
/-- ana.cstar.wold.proof. All assertions of the statement; the closed subspaces `unitaryPart V` and
`shiftPart V` are orthogonal complements of each other. -/
theorem wold (V : H →L[ℂ] H) (hV : ∀ x, ‖V x‖ = ‖x‖) :
    star V * V = 1 ∧ lost V = (LinearMap.range V.toLinearMap)ᗮ ∧
    -- the finite decompositions
    (∀ m n, m ≠ n → layer V m ⟂ layer V n) ∧
    (∀ n x, ∃ l : ℕ → lost V, ∃ y, x = ∑ k ∈ Finset.range n, (V ^ k) (l k) + (V ^ n) y) ∧
    -- the decomposition into two parts
    ((shiftPart V)ᗮ = unitaryPart V ∧ (unitaryPart V)ᗮ = shiftPart V ∧
      ∀ x, ∃ u ∈ unitaryPart V, ∃ s ∈ shiftPart V, x = u + s) ∧
    (∀ x ∈ unitaryPart V, V x ∈ unitaryPart V ∧ star V x ∈ unitaryPart V ∧
      star V (V x) = x ∧ V (star V x) = x) ∧
    (∀ x ∈ shiftPart V, V x ∈ shiftPart V ∧ star V x ∈ shiftPart V) ∧
    -- the shift part as a space of sequences
    (∀ l : ℕ → lost V, (Summable fun n => ‖l n‖ ^ 2) →
      ∃ x ∈ shiftPart V, HasSum (fun n => (V ^ n) (l n : H)) x) ∧
    (∀ x ∈ shiftPart V, ∃! l : ℕ → lost V,
      (Summable fun n => ‖l n‖ ^ 2) ∧ HasSum (fun n => (V ^ n) (l n : H)) x) ∧
    (∀ (l : ℕ → lost V) (x : H), HasSum (fun n => (V ^ n) (l n : H)) x →
      HasSum (fun n => (V ^ n) ((push l n : lost V) : H)) (V x)) ∧
    -- the last two assertions
    (V ∈ unitary (H →L[ℂ] H) ↔ lost V = ⊥) ∧
    (∀ l ∈ lost V, ‖l‖ = 1 → (Orthonormal ℂ fun n : ℕ => (V ^ n) l) ∧
      ∀ n, V ((V ^ n) l) = (V ^ (n + 1)) l) := by
  refine ⟨star_mul hV, lost_eq, fun m n h => ?_, split hV,
    ⟨shiftPart_perp hV, unitaryPart_perp hV, fun x => ?_⟩,
    fun x hx => ⟨unitary_map hx, (unitary_star hV hx).1, star_apply hV x,
      (unitary_star hV hx).2⟩,
    fun x hx => ⟨shift_map hV hx, shift_star hV hx⟩, fun l hl => sum_mem hV hl,
    fun x hx => components hV hx, fun l x hs => shifts hs, unitary_iff hV,
    fun l hl h1 => ⟨orbit hV hl h1, fun n => by rw [pow_succ']; rfl⟩⟩
  · rw [Submodule.isOrtho_iff_inner_eq]
    exact fun x hx y hy => layer_perp hV h hx hy
  · have : CompleteSpace (shiftPart V) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨s, hs, u, hu, e⟩ := (shiftPart V).exists_add_mem_mem_orthogonal x
    exact ⟨u, shiftPart_perp hV ▸ hu, s, hs, e.trans (add_comm _ _)⟩

end Arche.Lessons.CStarAlgebras.Wold
