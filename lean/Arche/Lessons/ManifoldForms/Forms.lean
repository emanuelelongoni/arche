import Arche.Lessons.ManifoldForms.Fields
import Arche.Lessons.Manifolds.Partition

/-! The derivative of forms on a manifold, with or without boundary (`geo.manifolds.forms.proof`).
Steps 1 and 2 are in `Space.lean`, Step 3 is here, Step 4 is in `Fields.lean`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open ContinuousAlternatingMap (constOfIsEmpty ofSubsingleton compContinuousLinearMap_apply)
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Forms
open Wedge Charts Space Fields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {k l : ℕ}

variable [IsManifold I ∞ M]

/-! ### Step 3, part (c) -/

/-- The derivative in degree `0`, the product rule and `dd = 0`. -/
def Rules (d : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1)) : Prop :=
  (∀ h hh p, (d 0 (fn h hh)).1 p = lin (grad I h p)) ∧
  (∀ k l (a : Ω I M k) (b : Ω I M l) p, (d (k + l) (mul a b)).1 p =
    castΛ (deg k l) (wedge ((d k a).1 p) (b.1 p)) +
      (-1 : ℝ) ^ k • wedge (l := l + 1) (a.1 p) ((d l b).1 p)) ∧
  ∀ k (a : Ω I M k), d (k + 1) (d k a) = 0

theorem rules : Rules (I := I) (M := M) dL := ⟨d_fn, fun _ _ => d_mul, fun _ => d_d⟩

lemma wedge_zero_left (b : Λ E l) : wedge (0 : Λ E k) b = 0 := by
  have := wedge_smul_left 0 (0 : Λ E k) b; rwa [zero_smul, zero_smul] at this
lemma wedge_zero_right (a : Λ E k) : wedge a (0 : Λ E l) = 0 := by
  have := wedge_smul_right 0 a (0 : Λ E l); rwa [zero_smul, zero_smul] at this
lemma cast_zero {p q : ℕ} (h : p = q) : castΛ h (0 : Λ E p) = 0 := by subst h; rfl

lemma num_word (c : ℝ) : num E c = c • word (Fin.elim0 : Fin 0 → E →L[ℝ] ℝ) := by
  ext v
  rw [smul_apply, word_apply, Matrix.det_fin_zero, smul_eq_mul, mul_one]; rfl

lemma lin_word (ξ : E →L[ℝ] ℝ) : lin ξ = word fun _ : Fin 1 => ξ := by
  ext v
  rw [word_apply, Matrix.det_fin_one]; rfl

lemma cancel (a b : Λ E k) : a + (-1 : ℝ) • b = 0 ↔ a = b := by
  constructor
  · intro h; ext v
    have := DFunLike.congr_fun h v
    change a v + (-1 : ℝ) * b v = 0 at this
    linarith
  · rintro rfl; ext v
    change a v + (-1 : ℝ) * a v = 0
    ring

/-- A function as the second factor multiplies. -/
lemma wedge_num (a : Λ E k) (c : ℝ) : wedge a (num E c) = c • a := by
  rw [num_word, wedge_smul_right]
  congr 1
  let b := Module.finBasis ℝ E
  have key : ∀ f : Fin k → E →L[ℝ] ℝ, wedge (word f) (word (Fin.elim0 : Fin 0 → E →L[ℝ] ℝ)) = word f := by
    intro f; rw [word_wedge]; congr 1; exact Fin.append_elim0 f
  let S : Λ E k →ₗ[ℝ] Λ E k :=
    { toFun := fun a => wedge a (word (Fin.elim0 : Fin 0 → E →L[ℝ] ℝ))
      map_add' := fun a b => wedge_add_left a b _
      map_smul' := fun c a => wedge_smul_left c a _ }
  change S a = a
  conv_lhs => rw [span_words b a]
  conv_rhs => rw [span_words b a]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul]; exact congrArg _ (key _)

variable [T2Space M] [SecondCountableTopology M]

/-- A smooth function that is `1` near `p` with support in `V`. -/
lemma cut (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {V : Set M} {p : M} (hV : V ∈ 𝓝 p) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ᶠ q in 𝓝 p, χ q = 1) ∧ tsupport χ ⊆ V := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨A, hA, cA, hAV⟩ := exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.2 hV))
  obtain ⟨χ, h1, -, h2, h3⟩ := (Manifolds.Partition.partitionOfUnity.{_, _, _, 0} I).2 A (interior V) cA
    isOpen_interior hAV
  exact ⟨χ, h1, by filter_upwards [hA] with q hq using h2 q hq, h3.trans interior_subset⟩

section unique
variable {δ : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1)} (hδ : Rules δ)
include hδ

/-- The value at `p` of the derivative of a form that vanishes near `p` is `0`. -/
lemma local_zero (w : Ω I M k) {p : M} (hw : ∀ᶠ q in 𝓝 p, w.1 q = 0) : (δ k w).1 p = 0 := by
  obtain ⟨χ, h1, h2, h3⟩ := cut I hw
  have e : mul w (fn χ h1) = 0 := by
    refine Subtype.ext (funext fun q => ?_)
    change wedge (w.1 q) (num E (χ q)) = 0
    rw [wedge_num]
    by_cases hq : χ q = 0
    · rw [hq, zero_smul]
    · rw [show w.1 q = 0 from h3 (subset_tsupport χ hq), smul_zero]
  have h4 := hδ.2.1 k 0 w (fn χ h1) p
  rw [e] at h4
  have h5 : (δ (k + 0) (0 : Ω I M (k + 0))).1 p = 0 := by rw [map_zero]; rfl
  rw [h5, hw.self_of_nhds, wedge_zero_left, smul_zero] at h4
  have h6 : castΛ (deg k 0) (wedge ((δ k w).1 p) (num E (χ p))) = (δ k w).1 p := by
    rw [wedge_num, h2.self_of_nhds, one_smul]; rfl
  exact h6.symm.trans ((add_zero _).symm.trans h4.symm)

lemma local_eq (w w' : Ω I M k) {p : M} (hw : ∀ᶠ q in 𝓝 p, w.1 q = w'.1 q) :
    (δ k w).1 p = (δ k w').1 p := by
  have h := local_zero hδ (w + (-1 : ℝ) • w') (p := p) (by
    filter_upwards [hw] with q hq
    change w.1 q + (-1 : ℝ) • w'.1 q = 0
    exact (cancel _ _).2 hq)
  rw [map_add, map_smul] at h
  change (δ k w).1 p + (-1 : ℝ) • (δ k w').1 p = 0 at h
  exact (cancel _ _).1 h
end unique

/-- The product of the derivatives of functions. -/
def prodd : ∀ {k : ℕ} (_ : Fin k → {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h}), Ω I M k
  | 0, _ => fn (fun _ => 1) contMDiff_const
  | k + 1, x => mul (prodd fun i : Fin k => x i.castSucc)
      (dL 0 (fn (x (Fin.last k)).1 (x (Fin.last k)).2))

lemma prodd_apply (x : Fin k → {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h}) (p : M) :
    (prodd x).1 p = word fun i => grad I (x i).1 p := by
  induction k with
  | zero =>
    change num E 1 = _
    rw [num_word, one_smul]; congr 1; exact Subsingleton.elim _ _
  | succ k ih =>
    change wedge ((prodd fun i : Fin k => x i.castSucc).1 p) ((dL 0 (fn _ _)).1 p) = _
    rw [ih, d_fn, lin_word, word_wedge]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.append_right (n := 1) _ _ 0
    · exact Fin.append_left (n := 1) _ _ j

/-- `d'(dx_1 ∧ ⋯ ∧ dx_k) = 0`. -/
lemma closed_prodd {δ : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1)} (hδ : Rules δ)
    (x : Fin k → {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h}) : δ k (prodd x) = 0 := by
  induction k with
  | zero =>
    refine Subtype.ext (funext fun p => (hδ.1 _ _ p).trans ?_)
    have : grad I (fun _ : M => (1 : ℝ)) p = 0 := mfderiv_const
    rw [this]; ext v; rfl
  | succ k ih =>
    have e : dL 0 (fn (I := I) (x (Fin.last k)).1 (x (Fin.last k)).2) = δ 0 (fn _ (x (Fin.last k)).2) :=
      Subtype.ext (funext fun p => (d_fn _ _ p).trans (hδ.1 _ _ p).symm)
    refine Subtype.ext (funext fun p => (hδ.2.1 k 1 _ _ p).trans ?_)
    rw [ih, e, hδ.2.2 0]
    change castΛ _ (wedge 0 _) + (-1 : ℝ) ^ k • wedge (l := 2) _ 0 = 0
    rw [wedge_zero_left, wedge_zero_right, cast_zero, smul_zero, add_zero]

/-- Near `p` every form is a sum of products `dx_{i_1} ∧ ⋯ ∧ dx_{i_k} h` of functions on `M`. -/
lemma near_sum (w : Ω I M k) (p : M) : ∃ (n : ℕ)
    (x : Fin n → Fin k → {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h})
    (h : Fin n → {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h}),
    ∀ᶠ q in 𝓝 p, w.1 q = (∑ s, mul (prodd (x s)) (fn (h s).1 (h s).2) : Ω I M (k + 0)).1 q := by
  classical
  let φ := chartAt H p
  have hφ : φ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source H p
  obtain ⟨χ, c1, c2, c3⟩ := cut I (φ.open_source.mem_nhds hp)
  have ext0 (h : M → ℝ) (hh : ∀ q ∈ φ.source, ContMDiffAt I 𝓘(ℝ) ∞ h q) :
      ContMDiff I 𝓘(ℝ) ∞ fun q => χ q * h q := by
    refine contMDiff_of_tsupport fun q hq => ?_
    have : q ∈ φ.source := c3 (closure_mono (support_mul_subset_left χ h) hq)
    exact (c1 q).mul (hh q this)
  let b := Module.finBasis ℝ E
  let κ := Fin (Module.finrank ℝ E)
  let X (i : κ) : {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h} :=
    ⟨fun q => χ q * LinearMap.toContinuousLinearMap (b.coord i) (φ.extend I q), ext0 _ fun q hq =>
      (LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.contMDiffAt.comp q
        (φ.contMDiffAt_extend hφ hq)⟩
  let h (s : Fin k → κ) : {h : M → ℝ // ContMDiff I 𝓘(ℝ) ∞ h} :=
    ⟨fun q => χ q * ((k.factorial : ℝ)⁻¹ * read I φ w.1 (φ.extend I q) fun i => b (s i)),
      ext0 _ fun q hq => by
        have h1 := smooth_apply (sm w φ hφ _ (image_mem hq)) (contDiffWithinAt_const (c := fun i => b (s i)))
        have h2 := (contMDiffWithinAt_iff_contDiffWithinAt.2 (contDiffWithinAt_const (c :=
          (k.factorial : ℝ)⁻¹) |>.mul h1)).comp q
          (φ.contMDiffAt_extend hφ hq).contMDiffWithinAt (s := univ) (fun y _ => in_range)
        rwa [contMDiffWithinAt_univ] at h2⟩
  let e := (Fintype.equivFin (Fin k → κ)).symm
  refine ⟨_, fun s i => X (e s i), fun s => h (e s), ?_⟩
  filter_upwards [φ.open_source.mem_nhds hp, c2.eventually_nhds] with q hq c4
  have hX (i : κ) : grad I (X i).1 q =
      (LinearMap.toContinuousLinearMap (b.coord i)).comp (dc I φ q) := by
    have e1 : (X i).1 =ᶠ[𝓝 q] fun q => LinearMap.toContinuousLinearMap (b.coord i) (φ.extend I q) := by
      filter_upwards [c4] with r hr
      change χ r * _ = _; rw [hr, one_mul]
    have e2 := mfderiv_comp q (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt
      (φ.mdifferentiableAt_extend (one_atlas hφ) hq)
    unfold grad
    rw [e1.mfderiv_eq]
    refine e2.trans ?_
    rw [ContinuousLinearMap.mfderiv_eq]; rfl
  have h1 : (∑ s, mul (prodd fun i => X (e s i)) (fn (h (e s)).1 (h (e s)).2) : Ω I M (k + 0)).1 q =
      ∑ s, (h (e s)).1 q • word fun i => grad I (X (e s i)).1 q := by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    change wedge _ (num E _) = _
    rw [wedge_num, prodd_apply]
  rw [h1, ← read_back hφ hq w.1]
  conv_lhs => rw [span_words b (read I φ w.1 (φ.extend I q))]
  rw [e.sum_comp fun s => (h s).1 q • word fun i => grad I (X (s i)).1 q]
  ext v
  simp only [compContinuousLinearMap_apply, sum_apply, smul_apply, word_apply, hX]
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = (χ q * _) • _
  rw [c4.self_of_nhds, one_mul]
  rfl

/-- Step 3, part (c). -/
theorem partC (δ : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1)) (hδ : Rules δ) : δ = dL := by
  funext k
  refine LinearMap.ext fun w => Subtype.ext (funext fun p => ?_)
  obtain ⟨n, x, h, hw⟩ := near_sum w p
  let w' : Ω I M k := (∑ s, mul (prodd (x s)) (fn (h s).1 (h s).2) : Ω I M (k + 0))
  have key : ∀ {δ : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1)}, Rules δ → (δ k w).1 p =
      ∑ s, (-1 : ℝ) ^ k • wedge (l := 1) ((prodd (x s)).1 p) (lin (grad I (h s).1 p)) := by
    intro δ hδ
    rw [local_eq hδ w w' hw]
    change (δ (k + 0) (∑ s, mul (prodd (x s)) (fn (h s).1 (h s).2))).1 p = _
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => (hδ.2.1 k 0 _ _ p).trans ?_
    rw [closed_prodd hδ, hδ.1]
    change castΛ _ (wedge 0 _) + _ = _
    rw [wedge_zero_left, cast_zero, zero_add]
  rw [key hδ, key rules]

/-- `geo.manifolds.forms.proof`. `M` is a manifold with or without boundary, modelled on `E` with
the corners `I`; `T_pM` is Mathlib's tangent space. (a) There is exactly one family of linear maps
that is the derivative on open sets in every chart. (b) It is the derivative on functions and
satisfies the product rule, `dd = 0` and `d f^* = f^* d` for the smooth maps `f` into `M`. (c) The
first three properties determine it. (d) The formula with the bracket. -/
theorem certificate :
    (∃! d : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1), InCharts d) ∧
    ∀ d : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1), InCharts d →
      Rules d ∧
      (∀ {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] (J : ModelWithCorners ℝ F H') [TopologicalSpace N] [ChartedSpace H' N]
        [IsManifold J ∞ N] (d' : ∀ k, Ω J N k →ₗ[ℝ] Ω J N (k + 1)), InCharts d' →
        ∀ (f : N → M) (hf : ContMDiff J I ∞ f) k (w : Ω I M k), d' k (pb f hf w) = pb f hf (d k w)) ∧
      (∀ δ : ∀ k, Ω I M k →ₗ[ℝ] Ω I M (k + 1), Rules δ → δ = d) ∧
      ∀ (w : Ω I M 1) (X Y : (p : M) → TangentSpace I p), SmoothField I X → SmoothField I Y → ∀ p : M,
        (d 1 w).1 p ![(X p : E), (Y p : E)] =
          grad I (fun q => w.1 q fun _ => Y q) p (X p) - grad I (fun q => w.1 q fun _ => X q) p (Y p) -
            w.1 p fun _ => VectorField.mlieBracket I X Y p := by
  refine ⟨partA, fun d hd => ?_⟩
  obtain rfl : d = dL := partA.unique hd fun φ hφ k w x hx => read_d hφ (sm w) hx
  refine ⟨rules, ?_, partC, fun w X Y hX hY => partD w hX hY⟩
  intro F H' N _ _ _ _ J _ _ _ d' hd' f hf k w
  obtain rfl : d' = dL := partA.unique hd' fun φ hφ k w x hx => read_d hφ (sm w) hx
  exact d_pb f hf w

end Arche.Lessons.ManifoldForms.Forms
