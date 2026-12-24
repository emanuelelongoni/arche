import Arche.Lessons.ManifoldForms.Induced

/-! Stokes' theorem on manifolds: Step 2 of `geo.manifolds.stokes.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Pieces
open Wedge Charts Space Forms Integral HalfSpace Orient Boundary Induced

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (J n) ∞ M]

lemma d_sum {α : Type*} (S : Finset α) (W : α → M → Λ (E (n + 1)) n) (h : ∀ a, Smooth (J n) (W a)) :
    d (J n) (fun p => ∑ a ∈ S, W a p) = fun p => ∑ a ∈ S, d (J n) (W a) p := by
  classical
  let w (a : α) : Ω (J n) M n := ⟨W a, mem_Ω.2 (h a)⟩
  have h1 : (fun p => ∑ a ∈ S, W a p) = (∑ a ∈ S, w a).1 := by
    funext p; rw [Submodule.coe_sum, Finset.sum_apply]
  have h2 : d (J n) (∑ a ∈ S, w a).1 = (dL n (∑ a ∈ S, w a)).1 := rfl
  rw [h1, h2, map_sum]
  funext p; rw [Submodule.coe_sum, Finset.sum_apply]; rfl

/-- The derivative does not enlarge the support. -/
lemma d_supp {w : M → Λ (E (n + 1)) n} : tsupport (d (J n) w) ⊆ tsupport w := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport w)
  by_contra h
  refine hp ?_
  unfold d dAt
  have h1 : read (J n) (chartAt _ p) w =ᶠ[𝓝[R n] ((chartAt _ p).extend (J n) p)] fun _ => 0 := by
    filter_upwards [near (I := J n) (mem_chart_source _ p) (notMem_tsupport_iff_eventuallyEq.1 h)] with x hx
    unfold Charts.read; rw [hx.2]; rfl
  have h4 (x) : extDerivWithin (fun _ => (0 : Λ (E (n + 1)) n)) (R n) x =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ (fun _ => (0 : Λ (E (n + 1)) n)) (R n) x) := rfl
  rw [h1.extDerivWithin_eq_of_mem in_range, h4, fderivWithin_const_apply,
    show ContinuousAlternatingMap.alternatizeUncurryFin (0 : E (n + 1) →L[ℝ] Λ (E (n + 1)) n) = 0 from
      map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E (n + 1)) ℝ)]
  rfl

/-- Step 2, the first reduction: the integral of `dw` is the sum over the pieces. -/
lemma pieces {O : Orientation (J n) M} (C : Cut O) {w : M → Λ (E (n + 1)) n} (hw : Smooth (J n) w)
    (hc : HasCompactSupport w) {S : Finset C.ι} (hS : ∀ i ∉ S, (fun p => C.ρ i p • w p) = 0) :
    C.int (d (J n) w) = ∑ i ∈ S, (C.chart i).int (d (J n) fun p => C.ρ i p • w p) := by
  have s1 (i : C.ι) := smooth_fmul (C.smooth i) hw
  have c1 (i : C.ι) : HasCompactSupport fun p => C.ρ i p • w p :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right (C.ρ i) w)
  have c2 (i : C.ι) := (c1 i).of_isClosed_subset (isClosed_tsupport _) d_supp
  have t1 (i : C.ι) : tsupport (fun p => C.ρ i p • w p) ⊆ (C.chart i).φ.source :=
    (tsupport_smul_subset_left (C.ρ i) w).trans (C.sub i)
  have e : w = fun p => ∑ i ∈ S, C.ρ i p • w p := funext fun p => (sum_pieces C hS p).symm
  conv_lhs => rw [e, d_sum S _ s1, int_sum C S _ (fun i _ => d_smooth (s1 i)) fun i _ => c2 i]
  exact Finset.sum_congr rfl fun i _ =>
    (one_chart C (C.pos i) (d_smooth (s1 i)) (c2 i) (d_supp.trans (t1 i))).symm

/-- A chart without the sign. -/
def plain (κ : SChart (J n) M) : SChart (J n) M := ⟨κ.φ, κ.mem, 1, Or.inl rfl⟩

/-- For `m = 1` a chart onto a subset of `{x ≤ 0}` changes the sign of the integral. -/
lemma int_plain (κ : SChart (J n) M) (w : M → Λ (E (n + 1)) (n + 1)) (hs : tsupport w ⊆ κ.φ.source) :
    κ.int w = κ.ε * (plain κ).int w := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have h (κ : SChart (J n) M) : κ.int w = 0 := by
      have : κ.coeff w = 0 := funext fun x => hM.elim (κ.inv x)
      unfold SChart.int; rw [this]; simp
    rw [h, h, mul_zero]
  have h := (change (plain κ) κ.weak (σ := κ.ε) (w := w) (κ.sign.imp_right And.left) (fun p hp _ => ?_)
    (fun p hp => hs (subset_tsupport w hp)) (fun p hp => hs (subset_tsupport w hp))).1
  · rwa [κ.weak_int] at h
  · have h1 : (κ.weak.Df p).comp ((plain κ).Di p) = κ.ε • .id ℝ (E (n + 1)) := by
      change (κ.ε • dc (J n) κ.φ p).comp ((1 : ℝ) • ic (J n) κ.φ _) = _
      rw [one_smul, ContinuousLinearMap.smul_comp]; exact congrArg _ (dc_ic κ.mem hp)
    have h2 : (κ.ε • ContinuousLinearMap.id ℝ (E (n + 1))).det = κ.ε ^ (n + 1) := by
      change LinearMap.det (κ.ε • (LinearMap.id : E (n + 1) →ₗ[ℝ] E (n + 1))) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; simp
    rw [h1, h2]
    rcases κ.sign with h3 | ⟨h3, h4⟩
    · rw [h3]; simp
    · obtain rfl : n = 0 := by omega
      rw [h3]; norm_num

/-- Without a boundary the integral of a derivative is `0`. -/
theorem no_boundary {O : Orientation (J n) M} (C : Cut O) (hM : (J n).boundary M = ∅)
    {w : M → Λ (E (n + 1)) n} (hw : Smooth (J n) w) (hc : HasCompactSupport w) :
    C.int (d (J n) w) = 0 := by
  obtain ⟨S, hS⟩ := finite_pieces C hc
  rw [pieces C hw hc hS]
  refine Finset.sum_eq_zero fun i _ => ?_
  have s1 := smooth_fmul (C.smooth i) hw
  have t1 := ((piece_supp C i w).trans inter_subset_left).trans (C.sub i)
  rw [int_plain _ _ (d_supp.trans t1), piece (plain (C.chart i)) rfl s1 (piece_compact C i hc) t1]
  have h0 (y : E n) : ext0 (plain (C.chart i)).φ (fun p => C.ρ i p • w p) (edge y.ofLp) = 0 := by
    refine ext0_out (plain (C.chart i)) rfl _ fun hy => ?_
    have h1 := (plain (C.chart i)).inv_mem hy
    have h2 : (plain (C.chart i)).inv (edge y.ofLp) ∈ (J n).boundary M := by
      rw [mem_bd (plain (C.chart i)).mem h1]
      have h3 : ((plain (C.chart i)).f ((plain (C.chart i)).inv (edge y.ofLp))) 0 = 0 := by
        rw [(plain (C.chart i)).f_inv hy]; rfl
      exact (one_mul _).symm.trans h3
    rw [hM] at h2; exact h2
  simp [h0]

section
variable [T2Space M] [SecondCountableTopology M] {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N]
  [IsManifold (𝓡 n) ∞ N] {f : N → M} (hf : IsBoundary (n := n) f)
include hf

lemma closed_emb : Topology.IsClosedEmbedding f :=
  ⟨hf.emb, by rw [hf.range]; exact ModelWithCorners.isClosed_boundary (n := ∞) (by simp)⟩

lemma pull_supp {k : ℕ} (w : M → Λ (E (n + 1)) k) :
    tsupport (pull (𝓡 n) (J n) f w) ⊆ f ⁻¹' tsupport w := by
  refine closure_minimal (fun q hq => subset_tsupport w fun h => hq ?_)
    ((isClosed_tsupport w).preimage hf.smooth.continuous)
  unfold pull; rw [h]; rfl

lemma pull_compact {k : ℕ} {w : M → Λ (E (n + 1)) k} (hc : HasCompactSupport w) :
    HasCompactSupport (pull (𝓡 n) (J n) f w) :=
  ((closed_emb hf).isCompact_preimage hc.isCompact).of_isClosed_subset (isClosed_tsupport _) (pull_supp hf w)

/-- Step 2, which is (b), for `m ≥ 2`. -/
theorem stokes (hn : n ≠ 0) {O : Orientation (J n) M} (C : Cut O) (C' : Cut (bd hf hn O))
    {w : M → Λ (E (n + 1)) n} (hw : Smooth (J n) w) (hc : HasCompactSupport w) :
    C.int (d (J n) w) = C'.int (pull (𝓡 n) (J n) f w) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · have h1 : (J n).boundary M = ∅ := by rw [← hf.range]; exact range_eq_empty f
    rw [no_boundary C h1 hw hc]
    symm
    exact finsum_eq_zero_of_forall_eq_zero fun i => by
      rw [show (fun p => C'.ρ i p • pull (𝓡 n) (J n) f w p) = 0 from funext fun p => hN.elim p, int_zero]
  obtain ⟨S, hS⟩ := finite_pieces C hc
  have s1 (i : C.ι) := smooth_fmul (C.smooth i) hw
  have t1 (i : C.ι) := ((piece_supp C i w).trans inter_subset_left).trans (C.sub i)
  have key (i : C.ι) : (C.chart i).int (d (J n) fun p => C.ρ i p • w p) =
      C'.int (pull (𝓡 n) (J n) f fun p => C.ρ i p • w p) := by
    rw [piece (C.chart i) (eps hn _) (s1 i) (piece_compact C i hc) (t1 i),
      ← side_int hf (C.chart i) (eps hn _), weak_sum C' (side hf (C.chart i)) (σ := -1) (Or.inr rfl)
        (fun ψ hψ q hq hq' => ?_) (pull_smooth hf.smooth (s1 i)) (pull_compact hf (piece_compact C i hc))
        ((pull_supp hf _).trans (preimage_mono (t1 i)))]
    · ring
    · rw [neg_one_mul]
      exact (positive_iff hf hn ψ).1 hψ _ (C.pos i) q hq hq'
  rw [pieces C hw hc hS, Finset.sum_congr rfl fun i _ => key i,
    ← int_sum C' S _ (fun i _ => pull_smooth hf.smooth (s1 i)) fun i _ => pull_compact hf (piece_compact C i hc)]
  refine congrArg _ (funext fun q => ?_)
  have h := congrArg (fun a : Λ (E (n + 1)) n => a.compContinuousLinearMap (D (𝓡 n) (J n) f q))
    (sum_pieces C hS (f q))
  refine Eq.trans ?_ h
  ext v
  change (∑ i ∈ S, (C.ρ i (f q) • w (f q)).compContinuousLinearMap _) v = (∑ i ∈ S, C.ρ i (f q) • w (f q)) _
  simp only [sum_apply]
  rfl
end

open Classical in
/-- For `m = 1`: the sign of a boundary point is `1` if the positive direction leads out of `M`,
and `-1` otherwise. (The remaining entries of the list exist only for `m ≥ 2`.) -/
def sgn (O : Orientation (J n) M) (p : M) : ℝ :=
  if ∃ u, Out (n := n) p u ∧ PosBasis O p (fun _ => u) then 1 else -1

section one
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (J 0) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (E 0) N]
  {f : N → M} (hf : IsBoundary (n := 0) f)
include hf

lemma sgn_eq {O : Orientation (J 0) M} {κ : SChart (J 0) M} (hκ : κ ∈ O.Pos) {q : N}
    (hq : f q ∈ κ.φ.source) : sgn O (f q) = -κ.ε := by
  have key {u} (hu : Out (n := 0) (f q) u) : PosBasis O (f q) (fun _ => u) ↔ 0 < -κ.ε := by
    have := sign hf hκ hq hu (fun _ => 0)
    rw [Matrix.det_fin_zero, mul_one] at this
    rw [← this]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  unfold sgn
  rcases κ.sign with h | ⟨h, -⟩
  · rw [ite_eq_right, h]
    rintro ⟨u, hu, hp⟩
    have := (key hu).1 hp; rw [h] at this; linarith
  · rw [ite_eq_left, h, neg_neg]
    obtain ⟨u, hu⟩ := exists_out hf q
    exact ⟨u, hu, (key hu).2 (by rw [h]; norm_num)⟩

/-- Step 2, which is (b), for `m = 1`. -/
theorem stokes_one {O : Orientation (J 0) M} (C : Cut O) {w : M → Λ (E (0 + 1)) 0}
    (hw : Smooth (J 0) w) (hc : HasCompactSupport w) :
    C.int (d (J 0) w) = ∑ᶠ q : N, sgn O (f q) * w (f q) (fun _ => 0) := by
  obtain ⟨S, hS⟩ := finite_pieces C hc
  have s1 (i : C.ι) := smooth_fmul (C.smooth i) hw
  have t1 (i : C.ι) := ((piece_supp C i w).trans inter_subset_left).trans (C.sub i)
  let F (q : N) (i : C.ι) : ℝ := sgn O (f q) * (C.ρ i (f q) * w (f q) (fun _ => 0))
  have out (i : C.ι) (q : N) (h : f q ∉ (C.chart i).φ.source) : F q i = 0 := by
    have : C.ρ i (f q) = 0 := by
      by_contra h1; exact h (C.sub i (subset_tsupport _ h1))
    simp [F, this]
  have uni (i : C.ι) {q r : N} (h1 : f q ∈ (C.chart i).φ.source) (h2 : f r ∈ (C.chart i).φ.source) : q = r :=
    (side hf (C.chart i)).inj h1 h2 (Subsingleton.elim _ _)
  have fin (i : C.ι) : (support fun q => F q i).Finite :=
    Set.Subsingleton.finite fun q hq r hr => uni i
      (by by_contra h; exact hq (out i q h)) (by by_contra h; exact hr (out i r h))
  have key (i : C.ι) : (C.chart i).int (d (J 0) fun p => C.ρ i p • w p) = ∑ᶠ q, F q i := by
    rw [int_plain _ _ (d_supp.trans (t1 i)),
      piece (plain (C.chart i)) rfl (s1 i) (piece_compact C i hc) (t1 i),
      volume_euclideanSpace_eq_dirac, integral_dirac]
    by_cases h : ∃ q, f q ∈ (C.chart i).φ.source
    · obtain ⟨q, hq⟩ := h
      rw [finsum_eq_single _ q fun r hr => out i r fun h => hr (uni i h hq)]
      have e1 : edge ((0 : E 0).ofLp) = (plain (C.chart i)).f (f q) := by
        rw [← edge_tail (f_zero hf (plain (C.chart i)) hq)]
        congr 1; exact Subsingleton.elim _ _
      rw [e1, ext0_edge hf (plain (C.chart i)) rfl _ hq]
      change _ = sgn O (f q) * _
      rw [sgn_eq hf (C.pos i) hq]
      change _ * -(C.ρ i (f q) * w (f q) _) = _
      have e2 (v : Fin 0 → E (0 + 1)) : w (f q) v = w (f q) (fun _ => 0) := congrArg _ (Subsingleton.elim _ _)
      rw [e2]; ring
    · rw [ext0_out (plain (C.chart i)) rfl _ fun hy => ?_]
      · rw [finsum_eq_zero_of_forall_eq_zero fun q => out i q fun hq => h ⟨q, hq⟩]
        simp
      · obtain ⟨q, h1, -⟩ := edge_src hf (plain (C.chart i)) hy
        exact h ⟨q, h1⟩
  rw [pieces C hw hc hS, Finset.sum_congr rfl fun i _ => key i, ← finsum_sum_comm S F fun i _ => fin i]
  refine finsum_congr fun q => ?_
  change ∑ i ∈ S, sgn O (f q) * _ = _
  rw [← Finset.mul_sum]
  congr 1
  have h := congrArg (fun a : Λ (E (0 + 1)) 0 => a fun _ => 0) (sum_pieces C hS (f q))
  refine Eq.trans ?_ h
  simp only [sum_apply]
  rfl
end one

end Arche.Lessons.ManifoldForms.Pieces
