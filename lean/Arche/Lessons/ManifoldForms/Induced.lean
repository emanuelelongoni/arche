import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Arche.Lessons.ManifoldForms.Boundary

/-! The orientation of the boundary: the definitions of `geo.manifolds.stokes` and the comparison
of signs in Step 2 of `geo.manifolds.stokes.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Induced
open Wedge Charts Space Forms Integral HalfSpace Orient Boundary

/-- The matrix of a list of vectors. -/
def mat {m : ℕ} (v : Fin m → E m) : Matrix (Fin m) (Fin m) ℝ := .of fun i j => (v j) i

lemma mat_e {m : ℕ} (T : E m →L[ℝ] E m) : (mat fun j => T (e j)).det = T.det := by
  have h := det_rule (word fun i : Fin m => (EuclideanSpace.proj i : E m →L[ℝ] ℝ)) T
  rw [word_apply, word_apply] at h
  have h1 : (Matrix.of fun i j => (EuclideanSpace.proj i : E m →L[ℝ] ℝ) (e j)) = 1 := by
    ext i j; simp [e, Matrix.one_apply]
  rw [h1, Matrix.det_one, mul_one] at h
  exact h

lemma mat_comp {m : ℕ} (T : E m →L[ℝ] E m) (v : Fin m → E m) :
    (mat fun j => T (v j)).det = T.det * (mat v).det := by
  rw [← mat_e T, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  have h : v j = ∑ k, (v j) k • e k := by
    ext l; simp [e, Pi.single_apply]
  change (T (v j)) i = ∑ k, (T (e k)) i * (v j) k
  conv_lhs => rw [h, map_sum]
  simp [mul_comm]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (J n) ∞ M]

/-- A basis of the tangent space is positive. -/
def PosBasis (O : Orientation (J n) M) (p : M) (v : Fin (n + 1) → E (n + 1)) : Prop :=
  ∃ κ ∈ O.Pos, p ∈ κ.φ.source ∧ 0 < (mat fun j => κ.Df p (v j)).det

/-- The vector `u` at the boundary point `p` points out of `M`: in a chart onto an open subset of
`{0 ≤ x_1}` its first coordinate is negative. -/
def Out (p : M) (u : E (n + 1)) : Prop :=
  ∃ φ ∈ maximalAtlas (J n) ∞ M, p ∈ φ.source ∧ (dc (J n) φ p u) 0 < 0

lemma posBasis_iff {O : Orientation (J n) M} {κ : SChart (J n) M} (hκ : κ ∈ O.Pos) {p : M}
    (hp : p ∈ κ.φ.source) (v : Fin (n + 1) → E (n + 1)) :
    PosBasis O p v ↔ 0 < (mat fun j => κ.Df p (v j)).det := by
  refine ⟨fun ⟨κ', h1, h2, h3⟩ => ?_, fun h => ⟨κ, hκ, hp, h⟩⟩
  have h4 : (fun j => κ.Df p (v j)) = fun j => ((κ.Df p).comp (κ'.Di p)) (κ'.Df p (v j)) :=
    funext fun j => congrArg (κ.Df p) (DFunLike.congr_fun (κ'.Di_Df h2) (v j)).symm
  rw [h4, mat_comp]
  exact mul_pos (O.agree κ' h1 κ hκ p h2 hp) h3

section
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N] {f : N → M}
  (hf : IsBoundary (n := n) f)
include hf

lemma mem_f (q : N) {φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    (hφ : φ ∈ maximalAtlas (J n) ∞ M) (h : f q ∈ φ.source) : (φ.extend (J n) (f q)) 0 = 0 :=
  (mem_bd hφ h).1 (hf.range ▸ mem_range_self q)

lemma exists_out (q : N) : ∃ u, Out (n := n) (f q) u := by
  have hφ : chartAt (EuclideanHalfSpace (n + 1)) (f q) ∈ maximalAtlas (J n) ∞ M := chart_mem_maximalAtlas _
  refine ⟨ic (J n) (chartAt (EuclideanHalfSpace (n + 1)) (f q)) ((chartAt (EuclideanHalfSpace (n + 1)) (f q)).extend (J n) (f q)) (-e 0), _, hφ,
    mem_chart_source _ _, ?_⟩
  rw [dc_ic_apply hφ (mem_chart_source _ _)]
  simp [e]

lemma out_neg {q : N} {u : E (n + 1)} (hu : Out (f q) u)
    {φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))} (hφ : φ ∈ maximalAtlas (J n) ∞ M)
    (h : f q ∈ φ.source) : (dc (J n) φ (f q) u) 0 < 0 := by
  obtain ⟨φ', h1, h2, h3⟩ := hu
  obtain ⟨c, c0, hc⟩ := flat_sign h1 hφ h2 h (mem_f hf q h1 h2)
  rw [hc]; exact mul_neg_of_pos_of_neg c0 h3

/-- The first vector points out and the others are tangent to the boundary. -/
lemma sign {O : Orientation (J n) M} {κ : SChart (J n) M} (hκ : κ ∈ O.Pos) {q : N}
    (hq : f q ∈ κ.φ.source) {u : E (n + 1)} (hu : Out (f q) u) (v : Fin n → E n) :
    PosBasis O (f q) (Fin.cons u fun j => D (𝓡 n) (J n) f q (v j)) ↔
      0 < -κ.ε * (mat fun j => (side hf κ).Df q (v j)).det := by
  rw [posBasis_iff hκ hq, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_,
    add_zero]
  · have h1 : (mat fun j => κ.Df (f q) ((Fin.cons u fun j => D (𝓡 n) (J n) f q (v j) :
        Fin (n + 1) → E (n + 1)) j)) 0 0 = κ.ε * (dc (J n) κ.φ (f q) u) 0 := rfl
    have h2 : (mat fun j => κ.Df (f q) ((Fin.cons u fun j => D (𝓡 n) (J n) f q (v j) :
        Fin (n + 1) → E (n + 1)) j)).submatrix Fin.succ (Fin.succAbove 0) =
        mat fun j => (side hf κ).Df q (v j) := by ext i j; rfl
    rw [h1, h2]
    have h3 := out_neg hf hu κ.mem hq
    set a := (dc (J n) κ.φ (f q) u) 0
    set b := (mat fun j => (side hf κ).Df q (v j)).det
    have h4 : (-1 : ℝ) ^ ((0 : Fin (n + 1)) : ℕ) * (κ.ε * a) * b = (-a) * (-κ.ε * b) := by simp; ring
    rw [h4]
    exact mul_pos_iff_of_pos_left (by linarith)
  · have h1 : (mat fun j => κ.Df (f q) ((Fin.cons u fun j => D (𝓡 n) (J n) f q (v j) :
        Fin (n + 1) → E (n + 1)) j)) 0 j.succ = 0 := D_zero hf κ hq (v j)
    rw [h1]; simp

/-- The chart `ψ` of the boundary is positive: an outward vector and the tangent vectors of the
coordinates are a positive basis. -/
def Positive (_ : IsBoundary (n := n) f) (O : Orientation (J n) M) (ψ : SChart (𝓡 n) N) : Prop :=
  ∀ q ∈ ψ.φ.source, ∀ u, Out (f q) u →
    PosBasis O (f q) (Fin.cons u fun j => D (𝓡 n) (J n) f q (ψ.Di q (e j)))

omit hf in
lemma eps (hn : n ≠ 0) (κ : SChart (J n) M) : κ.ε = 1 :=
  κ.sign.resolve_right fun h => hn (by omega)

lemma positive_iff (hn : n ≠ 0) {O : Orientation (J n) M} (ψ : SChart (𝓡 n) N) :
    Positive hf O ψ ↔ ∀ κ ∈ O.Pos, ∀ q ∈ ψ.φ.source, f q ∈ κ.φ.source →
      0 < -((side hf κ).Df q |>.comp (ψ.Di q)).det := by
  have key {κ : SChart (J n) M} (hκ : κ ∈ O.Pos) {q : N} (hq : f q ∈ κ.φ.source) {u} (hu : Out (f q) u) :=
    sign hf hκ hq hu fun j => ψ.Di q (e j)
  have h2 (κ : SChart (J n) M) (q : N) : -κ.ε * (mat fun j => (side hf κ).Df q (ψ.Di q (e j))).det =
      -((side hf κ).Df q |>.comp (ψ.Di q)).det := by
    rw [eps hn, ← mat_e ((side hf κ).Df q |>.comp (ψ.Di q))]
    change -1 * (mat fun j => (side hf κ).Df q (ψ.Di q (e j))).det = -(mat fun j => (side hf κ).Df q (ψ.Di q (e j))).det
    ring
  constructor
  · intro h κ hκ q hq hq'
    obtain ⟨u, hu⟩ := exists_out hf q
    rw [← h2]; exact (key hκ hq' hu).1 (h q hq u hu)
  · intro h q hq u hu
    obtain ⟨κ, hκ, hq'⟩ := O.cover (f q)
    exact (key hκ hq' hu).2 (by rw [h2]; exact h κ hκ q hq hq')

/-- The determinant of a change of charts through the side coordinates. -/
lemma through (κ : SChart (J n) M) (ψ ψ' : SChart (𝓡 n) N) {q : N} (h' : q ∈ ψ'.φ.source) :
    ((side hf κ).Df q |>.comp (ψ.Di q)).det =
      ((side hf κ).Df q |>.comp (ψ'.Di q)).det * ((ψ'.Df q).comp (ψ.Di q)).det := by
  have h : ((side hf κ).Df q).comp (ψ.Di q) =
      (((side hf κ).Df q).comp (ψ'.Di q)).comp ((ψ'.Df q).comp (ψ.Di q)) := by
    ext1 v
    exact congrArg ((side hf κ).Df q) (DFunLike.congr_fun (ψ'.Di_Df h') (ψ.Di q v)).symm
  rw [h]
  exact LinearMap.det_comp _ _

/-- Functions on `M` that are the coordinates of a chart near a point. -/
lemma coords [T2Space M] [SecondCountableTopology M] (κ : SChart (J n) M) {p : M} (hp : p ∈ κ.φ.source) :
    ∃ X : Fin (n + 1) → {h : M → ℝ // ContMDiff (J n) 𝓘(ℝ) ∞ h},
      ∀ᶠ r in 𝓝 p, ∀ i, grad (J n) (X i).1 r = (EuclideanSpace.proj i : E (n + 1) →L[ℝ] ℝ).comp (κ.Df r) := by
  obtain ⟨χ, c1, c2, c3⟩ := cut (J n) (κ.φ.open_source.mem_nhds hp)
  refine ⟨fun i => ⟨fun q => χ q * (EuclideanSpace.proj i : E (n + 1) →L[ℝ] ℝ) (κ.f q), ?_⟩, ?_⟩
  · refine contMDiff_of_tsupport fun q hq => ?_
    have hq' : q ∈ κ.φ.source := c3 (closure_mono (support_mul_subset_left χ _) hq)
    exact (c1 q).mul ((EuclideanSpace.proj i : E (n + 1) →L[ℝ] ℝ).contMDiff.contMDiffAt.comp q
      (f_smooth κ hq'))
  · filter_upwards [c2.eventually_nhds, κ.φ.open_source.mem_nhds hp] with r h1 h2 i
    have e1 : (fun q => χ q * (EuclideanSpace.proj i : E (n + 1) →L[ℝ] ℝ) (κ.f q)) =ᶠ[𝓝 r]
        fun q => (EuclideanSpace.proj i : E (n + 1) →L[ℝ] ℝ) (κ.f q) := by
      filter_upwards [h1] with s hs
      rw [hs, one_mul]
    have e2 := (EuclideanSpace.proj i : E (n + 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp r (κ.f_deriv h2)
    unfold grad
    rw [e1.mfderiv_eq]
    exact e2.mfderiv

/-- The determinant is continuous along the boundary. -/
lemma det_cont [IsManifold (𝓡 n) ∞ N] [T2Space M] [SecondCountableTopology M] (κ : SChart (J n) M)
    (ψ : SChart (𝓡 n) N) {q : N} (h1 : f q ∈ κ.φ.source) (h2 : q ∈ ψ.φ.source) :
    ContinuousAt (fun r => ((side hf κ).Df r |>.comp (ψ.Di r)).det) q := by
  obtain ⟨X, hX⟩ := coords hf κ h1
  let w := pb f hf.smooth (prodd fun i : Fin n => X i.succ)
  have c1 : ContinuousOn (ψ.coeff w.1 ∘ ψ.f) ψ.φ.source :=
    (coeff_cont ψ (sm w)).comp (f_cont ψ) fun r hr => ψ.f_mem hr
  refine (c1.continuousAt (ψ.φ.open_source.mem_nhds h2)).congr ?_
  filter_upwards [ψ.φ.open_source.mem_nhds h2, hf.smooth.continuous.continuousAt.eventually hX] with r h3 h4
  have h5 : (ψ.coeff w.1 ∘ ψ.f) r = (prodd fun i : Fin n => X i.succ).1 (f r)
      fun j => D (𝓡 n) (J n) f r (ψ.Di r (e j)) := by
    unfold SChart.coeff; rw [comp_apply, ψ.inv_f h3]; rfl
  rw [h5, prodd_apply, word_apply, ← mat_e]
  congr 1
  ext i j
  change grad (J n) (X i.succ).1 (f r) _ = _
  rw [h4]; rfl

/-- A chart at a point can be shrunk and reflected so that it is positive. -/
lemma exists_positive [IsManifold (𝓡 n) ∞ N] [T2Space M] [SecondCountableTopology M] (hn : n ≠ 0)
    (O : Orientation (J n) M) (q : N) : ∃ ψ : SChart (𝓡 n) N, Positive hf O ψ ∧ q ∈ ψ.φ.source := by
  obtain ⟨κ, hκ, h1⟩ := O.cover (f q)
  let χ : SChart (𝓡 n) N := ⟨chartAt (E n) q, chart_mem_maximalAtlas q, 1, Or.inl rfl⟩
  have h2 : q ∈ χ.φ.source := mem_chart_source _ q
  let s (r : N) := ((side hf κ).Df r |>.comp (χ.Di r)).det
  have hs : s q ≠ 0 := by
    intro h0
    have h3 : ((side hf κ).Df q |>.comp (χ.Di q)).comp ((χ.Df q).comp ((side hf κ).Di q)) = .id ℝ (E n) := by
      ext1 v
      have h4 := DFunLike.congr_fun (χ.Di_Df h2) ((side hf κ).Di q v)
      exact (congrArg ((side hf κ).Df q) h4).trans (DFunLike.congr_fun ((side hf κ).Df_Di q h1) v)
    have h4 := congrArg ContinuousLinearMap.det h3
    rw [show ContinuousLinearMap.det (ContinuousLinearMap.comp _ _) = _ * _ from LinearMap.det_comp _ _] at h4
    rw [show LinearMap.det (((side hf κ).Df q).comp (χ.Di q) : E n →L[ℝ] E n).toLinearMap = 0 from h0, zero_mul] at h4
    have h5 : (ContinuousLinearMap.id ℝ (E n)).det = 1 := LinearMap.det_id
    rw [h5] at h4; exact zero_ne_one h4
  -- the reflection
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E n ≃L[ℝ] E n, s q * (ρ.symm : E n →L[ℝ] E n).det < 0 := by
    rcases lt_or_gt_of_ne hs with h | h
    · exact ⟨.refl ℝ _, by
        rw [show ((ContinuousLinearEquiv.refl ℝ (E n)).symm : E n →L[ℝ] E n).det = 1 from LinearMap.det_id, mul_one]
        exact h⟩
    · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let K := (Submodule.span ℝ {(e i0 : E n)})ᗮ
      refine ⟨K.reflection.toContinuousLinearEquiv, ?_⟩
      have h3 : (K.reflection.toContinuousLinearEquiv.symm : E n →L[ℝ] E n).det = -1 := by
        change LinearMap.det K.reflection.symm.toLinearMap = -1
        rw [Submodule.reflection_symm, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton (by intro h0; simpa [e] using congrArg (fun x : E n => x i0) h0), pow_one]
      rw [h3]; linarith
  obtain ⟨V, hV1, oV, qV⟩ := eventually_nhds_iff.1 (((det_cont hf κ χ h1 h2).mul_const _).eventually_lt_const hρ)
  let V' := V ∩ f ⁻¹' κ.φ.source
  have oV' : IsOpen V' := oV.inter (κ.φ.open_source.preimage hf.smooth.continuous)
  let φ0 : OpenPartialHomeomorph N (E n) := χ.φ.restr V'
  have m0 : φ0 ∈ maximalAtlas (𝓡 n) ∞ N := restr_mem_maximalAtlas _ χ.mem oV'
  have hφ0 : φ0.source = χ.φ.source ∩ V' := χ.φ.restr_source' _ oV'
  let φ1 := φ0.trans ρ.toHomeomorph.toOpenPartialHomeomorph
  have s1 : φ1.source = φ0.source := by ext x; simp [φ1]
  have m1 : φ1 ∈ maximalAtlas (𝓡 n) ∞ N := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · rw [s1]
      exact ρ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas m0)
    · refine (contMDiffOn_symm_of_mem_maximalAtlas m0).comp ρ.symm.contDiff.contMDiff.contMDiffOn fun x hx => ?_
      simpa [φ1] using hx
  let ψ : SChart (𝓡 n) N := ⟨φ1, m1, 1, Or.inl rfl⟩
  have Dfψ {r : N} (hr : r ∈ φ0.source) : ψ.Df r = (ρ : E n →L[ℝ] E n).comp (χ.Df r) := by
    have a1 := χ.f_deriv (p := r) (by rw [hφ0] at hr; exact hr.1)
    have a2 := (ρ : E n →L[ℝ] E n).hasFDerivAt.hasMFDerivAt.comp r a1
    have a3 : ψ.f = (ρ : E n →L[ℝ] E n) ∘ χ.f := by
      funext x
      change (1 : ℝ) • ρ (χ.φ x) = ρ ((1 : ℝ) • χ.φ x)
      rw [one_smul, one_smul]
    have a4 := ψ.f_deriv (p := r) (by rw [← s1] at hr; exact hr)
    rw [a3] at a4
    exact hasMFDerivAt_unique a4 a2
  refine ⟨ψ, ?_, by change q ∈ φ1.source; rw [s1, hφ0]; exact ⟨h2, qV, h1⟩⟩
  -- the sign is the same at all points of the small domain, and in all charts of `M`
  intro r hr u hu
  have hr0 : r ∈ φ0.source := by rw [← s1]; exact hr
  have hr1 : r ∈ χ.φ.source ∩ V' := by rw [← hφ0]; exact hr0
  rw [sign hf hκ hr1.2.2 hu fun j => ψ.Di r (e j), eps hn]
  have b1 : (mat fun j => (side hf κ).Df r (ψ.Di r (e j))).det = ((side hf κ).Df r |>.comp (ψ.Di r)).det :=
    mat_e ((side hf κ).Df r |>.comp (ψ.Di r))
  have b2 : ψ.Di r = (χ.Di r).comp (ρ.symm : E n →L[ℝ] E n) := by
    ext1 v
    have c1 : ψ.Df r (χ.Di r (ρ.symm v)) = v := by
      rw [Dfψ hr0]
      change ρ (χ.Df r (χ.Di r (ρ.symm v))) = v
      rw [show χ.Df r (χ.Di r (ρ.symm v)) = ρ.symm v from DFunLike.congr_fun (χ.Df_Di hr1.1) _,
        ρ.apply_symm_apply]
    have c2 := DFunLike.congr_fun (ψ.Di_Df hr) (χ.Di r (ρ.symm v))
    change ψ.Di r (ψ.Df r (χ.Di r (ρ.symm v))) = _ at c2
    rw [c1] at c2; exact c2
  have b3 : ((side hf κ).Df r |>.comp (ψ.Di r)).det = s r * (ρ.symm : E n →L[ℝ] E n).det := by
    rw [b2, ← ContinuousLinearMap.comp_assoc]; exact LinearMap.det_comp _ _
  have b4 : s r * (ρ.symm : E n →L[ℝ] E n).det < 0 := hV1 r hr1.2.1
  rw [b1, b3]; linarith

/-- The orientation of the boundary, for `m ≥ 2`. -/
def bd [IsManifold (𝓡 n) ∞ N] [T2Space M] [SecondCountableTopology M] (hn : n ≠ 0)
    (O : Orientation (J n) M) : Orientation (𝓡 n) N where
  Pos := {ψ | Positive hf O ψ}
  cover := exists_positive hf hn O
  agree := fun ψ h ψ' h' q hq hq' => by
    obtain ⟨κ, hκ, h1⟩ := O.cover (f q)
    have a := (positive_iff hf hn ψ).1 h κ hκ q hq h1
    have b := (positive_iff hf hn ψ').1 h' κ hκ q hq' h1
    rw [through hf κ ψ ψ' hq'] at a
    by_contra c
    nlinarith [not_lt.1 c]
  maximal := fun ψ h => (positive_iff hf hn ψ).2 fun κ hκ q hq h1 => by
    obtain ⟨ψ', h', hq'⟩ := exists_positive hf hn O q
    have b := (positive_iff hf hn ψ').1 h' κ hκ q hq' h1
    rw [through hf κ ψ ψ' hq']
    nlinarith [mul_pos b (h ψ' h' q hq hq')]
end

end Arche.Lessons.ManifoldForms.Induced
