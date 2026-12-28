import Arche.Lessons.Next.N14Fixed.FittingNorm
import Arche.Lessons.Next.N14Fixed.Shared
import Arche.Lessons.Operator.Coprime

/-! # What the eigenvalues promise for a map

`F` is a map of a real normed space of finite dimension, differentiable at its fixed point `p` with
the derivative `A`. -/

namespace Arche.Lessons.Next.N14Fixed.Eigenvalues

open Filter Topology Polynomial
open Arche.Lessons.Next.N14Fixed.Shared Arche.Lessons.Next.N14Fixed.FittingNorm
open Arche.Lessons.Operator

/-! ## Facts on complex eigenvalues of a real map -/

section Eig
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

theorem finite_eig (T : Module.End ℝ V) : {z : ℂ | Eig T z}.Finite :=
  (T.charpoly.rootSet_finite ℂ).subset fun _ hz =>
    mem_rootSet.2 ⟨(LinearMap.charpoly_monic T).ne_zero, hz⟩

theorem exists_eig [Nontrivial V] (T : Module.End ℝ V) : ∃ z, Eig T z :=
  IsAlgClosed.exists_aeval_eq_zero ℂ T.charpoly fun h => by
    have := Polynomial.natDegree_eq_of_degree_eq_some h
    rw [LinearMap.charpoly_natDegree] at this
    exact Module.finrank_pos.ne' this

/-- The complex matrix of a real linear map in a fixed basis. -/
private noncomputable def cm (V : Type*) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] :
    Module.End ℝ V →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp (LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ V)).toAlgHom

private theorem eig_iff (T : Module.End ℝ V) (z : ℂ) : Eig T z ↔ z ∈ spectrum ℂ (cm V T) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Eig,
    ← LinearMap.charpoly_toMatrix T (Module.finBasis ℝ V),
    show cm V T = (LinearMap.toMatrix (Module.finBasis ℝ V) (Module.finBasis ℝ V) T).map
      (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map, IsRoot, eval_map_algebraMap]

/-- The eigenvalues of `T` are zeros of each polynomial that annihilates `T`. -/
theorem root_of_eig (T : Module.End ℝ V) (p : ℝ[X]) (hp : aeval T p = 0) {z : ℂ} (hz : Eig T z) :
    aeval z p = 0 := by
  rw [eig_iff] at hz
  have h1 : aeval (cm V T) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, hp, map_zero]
  have h2 := spectrum.subset_polynomial_aeval (cm V T) (p.map (algebraMap ℝ ℂ)) ⟨z, hz, rfl⟩
  have : Nontrivial (Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    simp at hz
  rw [h1, spectrum.zero_eq] at h2
  simpa [eval_map_algebraMap] using h2

/-- The eigenvalues of the inverse are the inverses of the eigenvalues. -/
theorem eig_inv (T S : Module.End ℝ V) (hTS : T * S = 1) (hST : S * T = 1) {z : ℂ} (hz : Eig S z) :
    z ≠ 0 ∧ Eig T z⁻¹ := by
  rw [eig_iff] at hz ⊢
  let u : (Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ)ˣ :=
    ⟨cm V T, cm V S, by rw [← map_mul, hTS, map_one], by rw [← map_mul, hST, map_one]⟩
  exact ⟨spectrum.ne_zero_of_mem_of_unit (a := u⁻¹) hz, (spectrum.inv₀_mem_iff (a := u)).2 hz⟩

omit [Module.Finite ℝ V] in
/-- An injective map if `0` is no zero of an annihilating polynomial. -/
theorem injective_of_root (T : Module.End ℝ V) (p : ℝ[X]) (hp : aeval T p = 0)
    (h : aeval (0 : ℂ) p ≠ 0) : Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : aeval T p v = p.eval 0 • v := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp [hv, Module.algebraMap_end_apply, Polynomial.coeff_zero_eq_eval_zero]
  rw [hp, LinearMap.zero_apply] at h1
  refine (smul_eq_zero.1 h1.symm).resolve_left fun h0 => h ?_
  rw [← map_zero (algebraMap ℝ ℂ), aeval_algebraMap_apply, coe_aeval_eq_eval, h0]

end Eig

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The error of the linear approximation, in any norm -/

omit [FiniteDimensional ℝ E] in
theorem remainder {G : E → E} {A : E →L[ℝ] E} (hG : HasFDerivAt G A 0) (h0 : G 0 = 0)
    (N : Seminorm ℝ E) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (h1 : ∀ x, ‖x‖ ≤ c * N x)
    (h2 : ∀ x, N x ≤ C * ‖x‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x, N x < r → N (G x - A x) ≤ ε * N x := by
  have h := (hasFDerivAt_iff_isLittleO.1 hG).def (show 0 < ε / (c * C) by positivity)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / c, by positivity, fun x hx => ?_⟩
  have hx' : ‖x‖ < δ := (h1 x).trans_lt (by rwa [lt_div_iff₀' hc] at hx)
  have h3 := h (y := x) (by simpa using hx')
  simp only [h0, sub_zero] at h3
  calc N (G x - A x) ≤ C * ‖G x - A x‖ := h2 _
    _ ≤ C * (ε / (c * C) * (c * N x)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hC.le
        exact mul_le_mul_of_nonneg_left (h1 x) (by positivity)
    _ = ε * N x := by field_simp

/-! ## Step 1 -/

theorem step1 [Nontrivial E] {G : E → E} {A : E →L[ℝ] E} (hG : HasFDerivAt G A 0) (h0 : G 0 = 0)
    {s : ℝ} (hs1 : s < 1) (hs : ∀ z, Eig (A : E →ₗ[ℝ] E) z → ‖z‖ < s) :
    ∃ δ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖x‖ < δ → ∀ k : ℕ, ‖G^[k] x‖ ≤ C * s ^ k * ‖x‖ := by
  have hs0 : 0 < s := by
    obtain ⟨z, hz⟩ := exists_eig (A : E →ₗ[ℝ] E)
    exact (norm_nonneg z).trans_lt (hs z hz)
  obtain ⟨t, ⟨ht, ht0⟩, hts⟩ : ∃ t, ((∀ z ∈ {z : ℂ | Eig (A : E →ₗ[ℝ] E) z}, ‖z‖ < t) ∧ 0 < t) ∧
      t < s := by
    refine (((eventually_all_finite (finite_eig _)).2 fun z hz => ?_).and ?_ |>.and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] s, t < s)).exists
    · exact mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hs z hz))
    · exact mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs0)
  obtain ⟨N, C, hC1, -, hA, hN, -⟩ := exists_norm (A : E →ₗ[ℝ] E) ht0 ht
  have hC0 : 0 < C := by linarith
  obtain ⟨r, hr, hR⟩ := remainder hG h0 N one_pos hC0 (fun x => by simpa using (hN x).1)
    (fun x => (hN x).2) (sub_pos.2 hts)
  have hstep (x : E) (hx : N x < r) : N (G x) ≤ s * N x := by
    calc N (G x) = N (A x + (G x - A x)) := by rw [add_sub_cancel]
      _ ≤ N (A x) + N (G x - A x) := map_add_le_add _ _ _
      _ ≤ t * N x + (s - t) * N x := add_le_add (hA x) (hR x hx)
      _ = s * N x := by ring
  have hit (x : E) (hx : N x < r) (k : ℕ) : N (G^[k] x) ≤ s ^ k * N x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have h1 : s ^ k * N x ≤ N x :=
        mul_le_of_le_one_left (apply_nonneg _ _) (pow_le_one₀ hs0.le hs1.le)
      calc _ ≤ s * N (G^[k] x) := hstep _ ((ih.trans h1).trans_lt hx)
        _ ≤ s * (s ^ k * N x) := mul_le_mul_of_nonneg_left ih hs0.le
        _ = _ := by ring
  refine ⟨r / C, by positivity, C, hC1, fun x hx k => ?_⟩
  have hx' : N x < r := (hN x).2.trans_lt (by rwa [lt_div_iff₀' hC0] at hx)
  calc ‖G^[k] x‖ ≤ s ^ k * N x := (hN _).1.trans (hit x hx' k)
    _ ≤ s ^ k * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hN x).2 (by positivity)
    _ = _ := by ring

/-! ## Step 2 -/

omit [FiniteDimensional ℝ E] in
/-- The part of the space that belongs to the factor `p` of the characteristic polynomial: the
eigenvalues of `A` on it are zeros of `p`. -/
theorem eig_on_ker (A : Module.End ℝ E) (p : ℝ[X]) :
    aeval (A.restrict (Coprime.stable A p)) p = 0 := by
  ext y
  exact (Coprime.intertwine (A.restrict (Coprime.stable A p)) A (Coprime.piece A p).subtype
    (fun _ => rfl) p y).trans y.2

theorem step2 (A : Module.End ℝ E) (hμ : ∃ z, Eig A z ∧ 1 < ‖z‖) :
    ∃ V W : Submodule ℝ E, V ≠ ⊥ ∧ IsCompl V W ∧ ((∀ z, Eig A z → 1 < ‖z‖) → W = ⊥) ∧
      ∃ (hV : ∀ x ∈ V, A x ∈ V) (hW : ∀ x ∈ W, A x ∈ W) (a b : ℝ), 1 < b ∧ b < a ∧
      ∃ (N : Seminorm ℝ V) (M : Seminorm ℝ W) (C : ℝ), 1 ≤ C ∧
        (∀ v, ‖v‖ ≤ N v ∧ N v ≤ C * ‖v‖) ∧ (∀ w, ‖w‖ ≤ M w ∧ M w ≤ C * ‖w‖) ∧
        (∀ v : V, a * N v ≤ N (A.restrict hV v)) ∧ ∀ w : W, M (A.restrict hW w) ≤ b * M w := by
  -- the numbers
  obtain ⟨a, ha, ha1⟩ : ∃ a, (∀ z ∈ {z : ℂ | Eig A z}, 1 < ‖z‖ → a < ‖z‖) ∧ 1 < a := by
    refine (((eventually_all_finite (finite_eig A)).2 fun z _ => ?_).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t)).exists
    by_cases h : 1 < ‖z‖
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t ht _ using ht
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨b, hb1, hba⟩ := exists_between ha1
  have hb0 : 0 < b := by linarith
  -- the factors: `f` has the zeros outside the unit circle, `g` the others
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g : ℝ[X], A.charpoly = f * g ∧
      (∀ z : ℂ, aeval z f = 0 → 1 < ‖z‖) ∧ ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ 1 := by
    have hsc (c : ℝ) (z : ℂ) (p : ℝ[X]) : aeval z (p.comp (C c * X)) = aeval (c * z) p := by
      rw [aeval_comp]; simp
    have hback : (A.charpoly.comp (C b * X)).comp (C b⁻¹ * X) = A.charpoly := by
      rw [comp_assoc]
      have : (C b * X : ℝ[X]).comp (C b⁻¹ * X) = X := by
        rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hb0.ne', C_1, one_mul]
      rw [this, comp_X]
    have hne : A.charpoly.comp (C b * X) ≠ 0 := fun h => by
      rw [h, zero_comp] at hback
      exact (LinearMap.charpoly_monic A).ne_zero hback.symm
    obtain ⟨p, q, hpq, hp, hq⟩ := Arche.Lessons.HyperbolicDynamics.Splitting.factor _ hne
      (fun z hz h1 => by
        rw [hsc] at hz
        have h2 : ‖(b : ℂ) * z‖ = b := by rw [norm_mul, h1]; simp [abs_of_pos hb0]
        have := ha _ hz (by rw [h2]; exact hb1)
        rw [h2] at this
        linarith)
    have e : A.charpoly = q.comp (C b⁻¹ * X) * p.comp (C b⁻¹ * X) := by
      rw [← mul_comp, mul_comm q p, ← hpq, hback]
    have hn (z : ℂ) : ‖((b⁻¹ : ℝ) : ℂ) * z‖ = b⁻¹ * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb0)]
    refine ⟨_, _, e, fun z hz => ?_, fun z hz => ?_⟩
    · rw [hsc] at hz
      have := hq _ hz
      rw [hn, inv_mul_eq_div, one_lt_div hb0] at this
      linarith
    · by_contra hcon
      have h1 := ha z (show aeval z A.charpoly = 0 by rw [e, map_mul, hz, mul_zero])
        (not_le.1 hcon)
      rw [hsc] at hz
      have := hp _ hz
      rw [hn, inv_mul_eq_div, div_lt_one hb0] at this
      linarith
  have hco : IsCoprime f g := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro z
    by_contra hcon
    push Not at hcon
    exact absurd (hf z hcon.1) (hg z hcon.2).not_gt
  -- the two kernels
  obtain ⟨hsup, hdis, -⟩ := Coprime.splitTwo A hco
  have htop : Coprime.piece A (f * g) = ⊤ := by
    rw [Coprime.piece, ← hfg, LinearMap.aeval_self_charpoly, LinearMap.ker_zero]
  let V := Coprime.piece A f
  let W := Coprime.piece A g
  have hc : IsCompl V W := ⟨hdis, codisjoint_iff.2 (hsup.symm.trans htop)⟩
  let AV := A.restrict (Coprime.stable A f)
  let AW := A.restrict (Coprime.stable A g)
  have eV (z) (hz : Eig AV z) : 1 < ‖z‖ := hf z (root_of_eig AV f (eig_on_ker A f) hz)
  have eW (z) (hz : Eig AW z) : ‖z‖ ≤ 1 := hg z (root_of_eig AW g (eig_on_ker A g) hz)
  have hann (p : ℝ[X]) : aeval (A.restrict (Coprime.stable A p)) A.charpoly = 0 := by
    ext y
    refine (Coprime.intertwine (A.restrict (Coprime.stable A p)) A (Coprime.piece A p).subtype
      (fun _ => rfl) A.charpoly y).trans ?_
    rw [LinearMap.aeval_self_charpoly]; rfl
  refine ⟨V, W, fun hbot => ?_, hc, fun hall => ?_, Coprime.stable A f, Coprime.stable A g, a, b,
    hb1, hba, ?_⟩
  · -- otherwise `g(A) = 0`, and all eigenvalues are zeros of `g`
    obtain ⟨z, hz, hz1⟩ := hμ
    have hW : W = ⊤ := by simpa [hbot] using hc.sup_eq_top
    exact absurd (hg z (root_of_eig A g (LinearMap.ker_eq_top.1 hW) hz)) (not_le.2 hz1)
  · by_contra hW
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨z, hz⟩ := exists_eig AW
    exact absurd (hall z (root_of_eig AW _ (hann g) hz)) (not_lt.2 (eW z hz))
  · have ha0 : 0 < a := by linarith
    -- the inverse on `V`
    have hinj : Function.Injective AV := injective_of_root AV f (eig_on_ker A f) fun h => by
      have := hf 0 h
      rw [norm_zero] at this
      linarith
    let e : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo AV hinj
    have he (v) : e v = AV v := rfl
    let S : Module.End ℝ V := e.symm.toLinearMap
    have hS (z) (hz : Eig S z) : ‖z‖ < a⁻¹ := by
      obtain ⟨hz0, h1⟩ := eig_inv AV S
        (LinearMap.ext fun v => e.apply_symm_apply v) (LinearMap.ext fun v => e.symm_apply_apply v) hz
      have h2 := ha _ (root_of_eig AV _ (hann f) h1) (eV _ h1)
      rw [norm_inv] at h2
      exact (lt_inv_comm₀ ha0 (norm_pos_iff.2 hz0)).1 h2
    obtain ⟨N, C, hC, -, hN, hNe, -⟩ := exists_norm S (inv_pos.2 ha0) hS
    obtain ⟨M, C', hC', -, hM, hMe, -⟩ := exists_norm AW hb0 fun z hz => (eW z hz).trans_lt hb1
    refine ⟨N, M, max C C', le_max_of_le_left hC, fun v => ⟨(hNe v).1, (hNe v).2.trans ?_⟩,
      fun w => ⟨(hMe w).1, (hMe w).2.trans ?_⟩, fun v => ?_, hM⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · have h1 := hN (AV v)
      rw [show S (AV v) = v from e.symm_apply_apply v] at h1
      calc a * N v ≤ a * (a⁻¹ * N (AV v)) := mul_le_mul_of_nonneg_left h1 ha0.le
        _ = N (AV v) := by rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]

/-! ## Steps 3 and 4 -/

/-- Steps 3 and 4: in the norm `N = max (|v|, |w|)` a point whose part in `V` is not zero and is the
larger one leaves the ball of radius `r`. -/
theorem step34 {G : E → E} {A : E →L[ℝ] E} (hG : HasFDerivAt G A 0) (h0 : G 0 = 0)
    (hμ : ∃ z, Eig (A : E →ₗ[ℝ] E) z ∧ 1 < ‖z‖) :
    ∃ V W : Submodule ℝ E, V ≠ ⊥ ∧ IsCompl V W ∧
      ((∀ z, Eig (A : E →ₗ[ℝ] E) z → 1 < ‖z‖) → W = ⊥) ∧
      ∃ (N : Seminorm ℝ E) (C r : ℝ), 0 < C ∧ 0 < r ∧ (∀ x, N x ≤ C * ‖x‖) ∧
        ∀ v ∈ V, v ≠ 0 → ∃ k : ℕ, r ≤ N (G^[k] v) := by
  obtain ⟨V, W, hVne, hc, hWbot, hV, hW, a, b, hb1, hba, N, M, C, hC1, hN, hM, hNA, hMA⟩ :=
    step2 (A : E →ₗ[ℝ] E) hμ
  let P : E →L[ℝ] V := LinearMap.toContinuousLinearMap (V.projectionOnto W hc)
  let Q : E →L[ℝ] W := LinearMap.toContinuousLinearMap (W.projectionOnto V hc.symm)
  have hPQ (x : E) : (P x : E) + Q x = x := Submodule.projection_add_projection_eq_self hc x
  have hPV (v : V) : P v = v := Submodule.projectionOnto_apply_left hc v
  have hPW (w : W) : P w = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hc).2 w.2
  have hQW (w : W) : Q w = w := Submodule.projectionOnto_apply_left hc.symm w
  have hQV (v : V) : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).2 v.2
  have hAx (x : E) : A x = ((A : E →ₗ[ℝ] E).restrict hV (P x) : E) +
      ((A : E →ₗ[ℝ] E).restrict hW (Q x) : E) := by
    conv_lhs => rw [← hPQ x, map_add]
    rfl
  have hPA (x : E) : P (A x) = (A : E →ₗ[ℝ] E).restrict hV (P x) := by
    rw [hAx, map_add, hPV, hPW, add_zero]
  have hQA (x : E) : Q (A x) = (A : E →ₗ[ℝ] E).restrict hW (Q x) := by
    rw [hAx, map_add, hQV, hQW, zero_add]
  let L : Seminorm ℝ E := N.comp (P : E →ₗ[ℝ] V) ⊔ M.comp (Q : E →ₗ[ℝ] W)
  have hL (x : E) : L x = max (N (P x)) (M (Q x)) := rfl
  have hNL (x : E) : N (P x) ≤ L x := le_max_left _ _
  have hML (x : E) : M (Q x) ≤ L x := le_max_right _ _
  have hC0 : 0 < C := by linarith
  have hD : 0 < C * (‖P‖ + ‖Q‖ + 1) := by positivity
  have hLC (x : E) : L x ≤ C * (‖P‖ + ‖Q‖ + 1) * ‖x‖ := by
    rw [mul_assoc]
    refine max_le ((hN _).2.trans ?_) ((hM _).2.trans ?_) <;>
      refine mul_le_mul_of_nonneg_left ?_ hC0.le
    · refine P.le_of_opNorm_le ?_ x
      linarith [norm_nonneg Q]
    · refine Q.le_of_opNorm_le ?_ x
      linarith [norm_nonneg P]
  have hLc (x : E) : ‖x‖ ≤ 2 * L x := by
    calc ‖x‖ = ‖(P x : E) + Q x‖ := by rw [hPQ]
      _ ≤ ‖P x‖ + ‖Q x‖ := norm_add_le _ _
      _ ≤ L x + L x := add_le_add ((hN _).1.trans (hNL x)) ((hM _).1.trans (hML x))
      _ = _ := by ring
  -- Step 3
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ a - b ∧ ε < a - 1 :=
    ⟨(a - b) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨r, hr, hR⟩ := remainder hG h0 L two_pos hD hLc hLC hε0
  have h3 (x : E) (hx : L x < r) (hwv : M (Q x) ≤ N (P x)) :
      M (Q (G x)) ≤ N (P (G x)) ∧ (a - ε) * N (P x) ≤ N (P (G x)) := by
    have hLx : L x = N (P x) := max_eq_left hwv
    have hRx := hR x hx
    rw [hLx] at hRx
    have e1 : P (G x) = (A : E →ₗ[ℝ] E).restrict hV (P x) + P (G x - A x) := by
      rw [← hPA, ← map_add, add_sub_cancel]
    have e2 : Q (G x) = (A : E →ₗ[ℝ] E).restrict hW (Q x) + Q (G x - A x) := by
      rw [← hQA, ← map_add, add_sub_cancel]
    have h1 : (a - ε) * N (P x) ≤ N (P (G x)) := by
      have h4 := hNA (P x)
      have h5 := (hNL (G x - A x)).trans hRx
      have h6 : N ((A : E →ₗ[ℝ] E).restrict hV (P x)) ≤ N (P (G x)) + N (P (G x - A x)) := by
        rw [eq_sub_of_add_eq e1.symm]; exact map_sub_le_add _ _ _
      linarith
    refine ⟨le_trans ?_ h1, h1⟩
    have h4 := (hMA (Q x)).trans (mul_le_mul_of_nonneg_left hwv (by linarith : (0 : ℝ) ≤ b))
    have h5 := (hML (G x - A x)).trans hRx
    have h6 : M (Q (G x)) ≤ _ + _ := e2 ▸ map_add_le_add M _ _
    have h7 : (b + ε) * N (P x) ≤ (a - ε) * N (P x) :=
      mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
    linarith
  -- Step 4
  refine ⟨V, W, hVne, hc, hWbot, L, _, r, hD, hr, hLC, fun v hv hv0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hgrow (k : ℕ) : M (Q (G^[k] v)) ≤ N (P (G^[k] v)) ∧
      (a - ε) ^ k * N (P v) ≤ N (P (G^[k] v)) := by
    induction k with
    | zero =>
      refine ⟨?_, by simp⟩
      rw [Function.iterate_zero_apply, show Q v = 0 from hQV ⟨v, hv⟩, map_zero]
      exact apply_nonneg _ _
    | succ k ih =>
      have := h3 _ (hcon k) ih.1
      rw [Function.iterate_succ_apply', pow_succ']
      refine ⟨this.1, le_trans ?_ this.2⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by linarith)
  have hpos : 0 < N (P v) := by
    rw [show P v = ⟨v, hv⟩ from hPV ⟨v, hv⟩]
    exact (norm_pos_iff.2 fun h => hv0 (congrArg Subtype.val h)).trans_le (hN _).1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / N (P v)) (show 1 < a - ε by linarith)
  rw [div_lt_iff₀ hpos] at hk
  exact absurd (hcon k) (not_lt.2 ((hk.le.trans (hgrow k).2).trans (hNL _)))

/-! ## The theorem -/

/-- `top.fixed.eigenvalues.proof`: parts (a), (b) and (c), for a map `F` of a real normed space `E`
of finite dimension at least one that is differentiable at its fixed point `p`. -/
theorem eigenvalues [Nontrivial E] {F : E → E} {p : E} {A : E →L[ℝ] E} (hp : F p = p)
    (hF : HasFDerivAt F A p) :
    (∀ s : ℝ, s < 1 → (∀ z, Eig (A : E →ₗ[ℝ] E) z → ‖z‖ < s) →
      (∃ δ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖x - p‖ < δ → ∀ k : ℕ,
        ‖F^[k] x - p‖ ≤ C * s ^ k * ‖x - p‖) ∧ Stable F p ∧ Attracting F p) ∧
    ((∃ z, Eig (A : E →ₗ[ℝ] E) z ∧ 1 < ‖z‖) →
      ¬ Stable F p ∧ ∃ ρ > 0, ∀ ε > 0, ∃ x, ‖x - p‖ < ε ∧ ∃ k : ℕ, ρ ≤ ‖F^[k] x - p‖) ∧
    ((∀ z, Eig (A : E →ₗ[ℝ] E) z → 1 < ‖z‖) → Repelling F p) := by
  -- we may assume `p = 0`
  let G : E → E := fun x => F (p + x) - p
  have h0 : G 0 = 0 := by simp [G, hp]
  have hG : HasFDerivAt G A 0 := by
    have h1 : HasFDerivAt (fun x : E => p + x) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id 0).const_add p
    have h2 : HasFDerivAt F A (p + 0) := by rwa [add_zero]
    exact (h2.comp (0 : E) h1).sub_const p
  have hit (k : ℕ) (x : E) : F^[k] x - p = G^[k] (x - p) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp [G]
  refine ⟨fun s hs1 hs => ?_, fun hμ => ?_, fun hall => ?_⟩
  · obtain ⟨δ, hδ, C, hC, h⟩ := step1 hG h0 hs1 hs
    have hs0 : 0 < s := by
      obtain ⟨z, hz⟩ := exists_eig (A : E →ₗ[ℝ] E)
      exact (norm_nonneg z).trans_lt (hs z hz)
    have hC0 : 0 < C := by linarith
    have h' : ∀ x, ‖x - p‖ < δ → ∀ k : ℕ, ‖F^[k] x - p‖ ≤ C * s ^ k * ‖x - p‖ :=
      fun x hx k => by rw [hit]; exact h _ hx k
    refine ⟨⟨δ, hδ, C, hC, h'⟩, fun ε hε => ⟨min δ (ε / C), by positivity, fun x hx n => ?_⟩,
      δ, hδ, fun x hx => ?_⟩
    · rw [dist_eq_norm] at hx ⊢
      have h1 : C * ‖x - p‖ < ε := by
        have := hx.trans_le (min_le_right _ _)
        rwa [lt_div_iff₀' hC0] at this
      refine (h' x (hx.trans_le (min_le_left _ _)) n).trans_lt (lt_of_le_of_lt ?_ h1)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right hC0.le (pow_le_one₀ hs0.le hs1.le)
    · rw [dist_eq_norm] at hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (h' x hx) ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).const_mul C).mul_const
        ‖x - p‖
  · obtain ⟨V, -, hV, -, -, N, C, r, hC, hr, hN, h⟩ := step34 hG h0 hμ
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hb : ∀ ε > 0, ∃ x, ‖x - p‖ < ε ∧ ∃ k : ℕ, r / C ≤ ‖F^[k] x - p‖ := by
      intro ε hε
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have ht : 0 < ε / (2 * ‖v‖) := by positivity
      obtain ⟨k, hk⟩ := h ((ε / (2 * ‖v‖)) • v) (V.smul_mem _ hv) (smul_ne_zero ht.ne' hv0)
      refine ⟨p + (ε / (2 * ‖v‖)) • v, ?_, k, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          show ε / (2 * ‖v‖) * ‖v‖ = ε / 2 by field_simp]
        linarith
      · rw [hit, add_sub_cancel_left, div_le_iff₀' hC]
        exact hk.trans (hN _)
    refine ⟨fun hst => ?_, r / C, by positivity, hb⟩
    obtain ⟨δ, hδ, hst⟩ := hst (r / C) (by positivity)
    obtain ⟨x, hx, k, hk⟩ := hb δ hδ
    have := hst x (by rwa [dist_eq_norm]) k
    rw [dist_eq_norm] at this
    linarith
  · obtain ⟨z, hz⟩ := exists_eig (A : E →ₗ[ℝ] E)
    obtain ⟨V, W, -, hc, hW, N, C, r, hC, hr, hN, h⟩ := step34 hG h0 ⟨z, hz, hall z hz⟩
    have hV : V = ⊤ := by simpa [hW hall] using hc.sup_eq_top
    refine ⟨r / C, by positivity, fun x hx hxr => ?_⟩
    rw [dist_eq_norm, lt_div_iff₀' hC] at hxr
    obtain ⟨k, hk⟩ := h (x - p) (hV ▸ Submodule.mem_top) (sub_ne_zero.2 hx)
    refine ⟨k, Nat.one_le_iff_ne_zero.2 ?_, ?_⟩
    · rintro rfl
      exact absurd ((hN _).trans_lt hxr) (not_lt.2 hk)
    · rw [dist_eq_norm, hit, div_le_iff₀' hC]
      exact hk.trans (hN _)

/-- If all eigenvalues are inside the unit circle, a number `s` as in part (a) exists. -/
theorem asymptotically_stable [Nontrivial E] {F : E → E} {p : E} {A : E →L[ℝ] E} (hp : F p = p)
    (hF : HasFDerivAt F A p) (h : ∀ z, Eig (A : E →ₗ[ℝ] E) z → ‖z‖ < 1) :
    Stable F p ∧ Attracting F p := by
  obtain ⟨s, hs, hs1⟩ : ∃ s, (∀ z ∈ {z : ℂ | Eig (A : E →ₗ[ℝ] E) z}, ‖z‖ < s) ∧ s < 1 :=
    (((eventually_all_finite (finite_eig _)).2 fun z hz =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (h z hz))).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1)).exists
  exact ((eigenvalues hp hF).1 s hs1 hs).2

end Arche.Lessons.Next.N14Fixed.Eigenvalues
