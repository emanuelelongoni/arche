import Arche.Lessons.Loops.Sphere
import Arche.Lessons.Loops.Degree
import Arche.Lessons.VectorBundles.Cocycles

/-! `top.bundles.k-sphere.proof`, steps 1 and 2: loops of invertible complex matrices.

A homotopy of the first column is carried to the whole matrix, and every loop in `GL_k(ℂ)` is
homotopic to the diagonal matrix with the entries `1, …, 1, z^d`. -/

noncomputable section
open Matrix Set Topology unitInterval
namespace Arche.Lessons.KTheory.Column
open VectorBundles.Cocycles

variable {k m : ℕ}

/-! ### Step 1: changing one column -/

/-- The norm `|v|` of `ℂ^k`. -/
def nrm (v : Fin k → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin k))‖

lemma continuous_nrm : Continuous (nrm : (Fin k → ℂ) → ℝ) :=
  (PiLp.continuous_toLp 2 _).norm

lemma nrm_pos {v : Fin k → ℂ} (h : v ≠ 0) : 0 < nrm v :=
  norm_pos_iff.2 fun e => h (by simpa using congrArg WithLp.ofLp e)

lemma nrm_smul (c : ℂ) (v : Fin k → ℂ) : nrm (c • v) = ‖c‖ * nrm v := by
  rw [nrm, WithLp.toLp_smul, norm_smul, nrm]

lemma nrm_neg (v : Fin k → ℂ) : nrm (-v) = nrm v := by
  rw [nrm, WithLp.toLp_neg, norm_neg, nrm]

lemma star_dot_self (v : Fin k → ℂ) : star v ⬝ᵥ v = ((nrm v ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin k))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [dotProduct_comm]
  exact h.trans (by simp [nrm])

lemma norm_star_dot (v x : Fin k → ℂ) : ‖star v ⬝ᵥ x‖ ≤ nrm v * nrm x := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin k)) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rwa [dotProduct_comm]

/-- The matrix `U(v, w) = 1 + (w - v) v^* / |v|²`. -/
def U (v w : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  1 + (((nrm v ^ 2 : ℝ) : ℂ))⁻¹ • vecMulVec (w - v) (star v)

lemma U_mulVec (v w x : Fin k → ℂ) :
    U v w *ᵥ x = x + ((((nrm v ^ 2 : ℝ) : ℂ))⁻¹ * (star v ⬝ᵥ x)) • (w - v) := by
  rw [U, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, mul_smul]
  simp

lemma U_self (v : Fin k → ℂ) : U v v = 1 := by simp [U]

/-- `U(v, w) v = w`. -/
lemma U_col {v : Fin k → ℂ} (h : v ≠ 0) (w : Fin k → ℂ) : U v w *ᵥ v = w := by
  have h0 : ((nrm v ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (nrm_pos h) 2).ne'
  rw [U_mulVec, star_dot_self, inv_mul_cancel₀ h0, one_smul, add_sub_cancel]

/-- `U(v, w)` is invertible if `|w - v| < |v|`. -/
lemma U_unit {v w : Fin k → ℂ} (h : nrm (w - v) < nrm v) : IsUnit (U v w) := by
  rw [← mulVec_injective_iff_isUnit]
  have hv : 0 < nrm v := (norm_nonneg _).trans_lt h
  have key : ∀ x, U v w *ᵥ x = 0 → x = 0 := fun x hx => by
    rw [U_mulVec] at hx
    by_contra h0
    have hx0 := nrm_pos h0
    have e : nrm x = ‖(((nrm v ^ 2 : ℝ) : ℂ))⁻¹ * (star v ⬝ᵥ x)‖ * nrm (w - v) := by
      rw [← nrm_smul]
      exact (congrArg nrm (eq_neg_of_add_eq_zero_left hx)).trans (nrm_neg _)
    have h1 : ‖(((nrm v ^ 2 : ℝ) : ℂ))⁻¹ * (star v ⬝ᵥ x)‖ ≤ nrm x / nrm v := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_star_dot v x) (by positivity)).trans_eq ?_
      field_simp
    have h2 : nrm x ≤ nrm x / nrm v * nrm (w - v) :=
      e.le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h3 : nrm x / nrm v * nrm (w - v) < nrm x / nrm v * nrm v :=
      mul_lt_mul_of_pos_left h (by positivity)
    rw [div_mul_cancel₀ _ hv.ne'] at h3
    exact absurd h2 (not_le.2 h3)
  intro x y hxy
  exact sub_eq_zero.1 (key _ (by rw [mulVec_sub]; exact sub_eq_zero.2 hxy))

lemma continuous_U {Z : Type*} [TopologicalSpace Z] {v w : Z → Fin k → ℂ} (hv : Continuous v)
    (hw : Continuous w) (h : ∀ z, v z ≠ 0) : Continuous fun z => U (v z) (w z) := by
  have h0 : ∀ z, ((nrm (v z) ^ 2 : ℝ) : ℂ) ≠ 0 := fun z => by
    exact_mod_cast (pow_pos (nrm_pos (h z)) 2).ne'
  exact continuous_const.add (((Complex.continuous_ofReal.comp
    ((continuous_nrm.comp hv).pow 2)).inv₀ h0).smul ((hw.sub hv).matrix_vecMulVec hv.star))

lemma mul_col (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : (A * B).col 0 = A *ᵥ B.col 0 := by
  ext i; simp [Matrix.mul_apply, mulVec, dotProduct]

/-- `top.bundles.k-sphere.proof`, step 1, for loops, and more generally over a compact space `Z`:
a homotopy `v_t` of the first column of `g` without zeros is the first column of a homotopy `g_t`.
Here `M i` is the homotopy that follows `v_t` up to the time `t_i = i/r` and is then constant; on
`[t_i, t_{i+1}]` the matrix is `U(v_{t_i}, v_t) g_{t_i}`. -/
theorem change_column {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g : C(Z, GL (Fin (m + 1)) ℂ)) (V : C(I × Z, Fin (m + 1) → ℂ)) (hV : ∀ p, V p ≠ 0)
    (h0 : ∀ z, V (0, z) = (g z).1.col 0) :
    ∃ G : C(I × Z, GL (Fin (m + 1)) ℂ), (∀ z, G (0, z) = g z) ∧ ∀ p, (G p).1.col 0 = V p := by
  -- the minimum `δ` of `|v_t(z)|`
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ p, δ ≤ nrm (V p) := by
    rcases isEmpty_or_nonempty (I × Z) with h | h
    · exact ⟨1, one_pos, fun p => h.elim p⟩
    · obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (continuous_nrm.comp V.continuous).continuousOn
      exact ⟨_, nrm_pos (hV p), fun q => hp (mem_univ q)⟩
  -- uniform continuity in `t`
  obtain ⟨ε, hε, hu⟩ : ∃ ε > 0, ∀ s t : I, dist s t < ε → ∀ z, nrm (V (s, z) - V (t, z)) < δ := by
    let N : C(I, C(Z, Fin (m + 1) → ℂ)) := V.curry
    have hN := CompactSpace.uniformContinuous_of_continuous N.continuous
    let T : C(Fin (m + 1) → ℂ, EuclideanSpace ℂ (Fin (m + 1))) := ⟨_, PiLp.continuous_toLp 2 _⟩
    have hT : Continuous fun s : I => T.comp (N s) := (ContinuousMap.continuous_postcomp T).comp N.continuous
    obtain ⟨ε, hε, h⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hT) δ hδ
    refine ⟨ε, hε, fun s t hst z => ?_⟩
    refine (ContinuousMap.dist_apply_le_dist z).trans_lt (h hst) |> fun h => ?_
    rwa [dist_eq_norm] at h
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  -- the times `t_i`, and `min t t_i`
  let τ : ℕ → I := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (r + 1))
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτr : τ (r + 1) = 1 := by
    have : ((r + 1 : ℕ) : ℝ) / (r + 1) = 1 := by push_cast; exact div_self (by positivity)
    simp only [τ, this]; exact projIcc_right (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have hτ : ∀ i (t : I), dist (min t (τ (i + 1))) (min t (τ i)) < ε := fun i t => by
    have e1 : dist (min t (τ (i + 1))) (min t (τ i)) ≤ dist (τ (i + 1)) (τ i) := by
      change |min (t : ℝ) (τ (i + 1)) - min (t : ℝ) (τ i)| ≤ |(τ (i + 1) : ℝ) - τ i|
      simpa using abs_min_sub_min_le_max (t : ℝ) (τ (i + 1)) t (τ i)
    have e2 : dist (τ (i + 1)) (τ i) ≤ |((i + 1 : ℕ) : ℝ) / (r + 1) - i / (r + 1)| :=
      abs_projIcc_sub_projIcc (α := ℝ) zero_le_one
    have e3 : ((i + 1 : ℕ) : ℝ) / (r + 1) - i / (r + 1) = 1 / (r + 1) := by push_cast; ring
    rw [e3, abs_of_pos (by positivity)] at e2
    exact (e1.trans e2).trans_lt hr
  let W : ℕ → I × Z → Fin (m + 1) → ℂ := fun i p => V (min p.1 (τ i), p.2)
  have hW : ∀ i, Continuous (W i) := fun i => V.continuous.comp
    ((continuous_fst.min continuous_const).prodMk continuous_snd)
  -- one interval after the other
  have main : ∀ i, ∃ M : I × Z → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, Continuous M ∧
      (∀ p, IsUnit (M p)) ∧ (∀ z, M (0, z) = (g z).1) ∧ ∀ p, (M p).col 0 = W i p := by
    intro i
    induction i with
    | zero =>
      refine ⟨fun p => (g p.2).1, Units.continuous_val.comp (g.continuous.comp continuous_snd),
        fun p => (g p.2).isUnit, fun z => rfl, fun p => ?_⟩
      have : min p.1 (τ 0) = 0 := by rw [hτ0]; exact min_eq_right p.1.2.1
      simp only [W, this]; exact (h0 _).symm
    | succ i ih =>
      obtain ⟨M, hM, hMu, hM0, hMc⟩ := ih
      refine ⟨fun p => U (W i p) (W (i + 1) p) * M p,
        (continuous_U (hW _) (hW _) fun p => hV _).mul hM, fun p => (U_unit ?_).mul (hMu p),
        fun z => ?_, fun p => ?_⟩
      · exact (hu _ _ (hτ i p.1) p.2).trans_le (hmin _)
      · have h1 : ∀ i, W i (0, z) = V (0, z) := fun i => by
          simp only [W, min_eq_left (show (0 : I) ≤ τ i from (τ i).2.1)]
        change U (W i (0, z)) (W (i + 1) (0, z)) * M (0, z) = _
        rw [h1, h1, U_self, one_mul, hM0]
      · change (U (W i p) (W (i + 1) p) * M p).col 0 = _
        rw [mul_col, hMc, U_col (hV _)]
  obtain ⟨M, hM, hMu, hM0, hMc⟩ := main (r + 1)
  obtain ⟨G, hG⟩ := exists_toGL hM hMu
  refine ⟨G, fun z => Units.ext ((hG _).trans (hM0 z)), fun p => ?_⟩
  rw [hG, hMc]
  simp only [W, hτr, min_eq_left (show p.1 ≤ 1 from p.1.2.2)]

/-! ### Step 2: the normal form -/

/-- The vectors of `ℂ^k` other than `0`. -/
abbrev NZ (k : ℕ) := {v : Fin k → ℂ // v ≠ 0}

/-- The constant vector `e_1`. -/
def e₁ (m : ℕ) : NZ (m + 1) := ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0⟩

/-- The unit sphere of `ℂ^k` with `k ≥ 2`, a sphere of real dimension `2k - 1 ≥ 3`. -/
abbrev CS (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin k)) 1

lemma simply (hk : 2 ≤ k) : SimplyConnectedSpace (CS k) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℂ (Fin k)) = 2 * k := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let f : EuclideanSpace ℂ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * k)) :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin k))).reindex (finCongr hd)).repr
  let h : CS k ≃ₜ Loops.Sphere.S (2 * k) := f.toHomeomorph.subtype fun x => by
    change x ∈ Metric.sphere _ _ ↔ f x ∈ Metric.sphere _ _
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, f.norm_map]
  have := Loops.Sphere.sphereSimply (n := 2 * k) (by omega)
  exact h.toHomotopyEquiv.simplyConnectedSpace

/-- In a simply connected space every map of the circle is homotopic to a given constant map: a
homotopy of the loop with fixed ends is a homotopy of maps on the circle, and a path leads on. -/
lemma to_const {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S] (u : C(Circle, S)) (p : S) :
    u.Homotopic (ContinuousMap.const _ p) := by
  let a : Path (u 1) (u 1) := ⟨⟨fun s => u (Loops.Degree.lap s), by fun_prop⟩, by simp, by simp⟩
  obtain ⟨H⟩ := (simply_connected_iff_loops_nullhomotopic.1 ‹_›).2 (u 1) a
  obtain ⟨v, hv⟩ := Loops.Degree.descend (fun q : I × I => (q.1, Loops.Degree.lap q.2)) (by fun_prop)
    (fun ⟨t, z⟩ => by obtain ⟨s, rfl⟩ := Loops.Degree.onto z; exact ⟨(t, s), rfl⟩)
    (fun q => H q) H.continuous (by
      rintro ⟨t, s⟩ ⟨t', s'⟩ h'
      obtain ⟨rfl, hh⟩ := Prod.mk.inj h'
      exact Loops.Degree.ends (fun i => H (t, i)) ((H.target t).trans (H.source t).symm) s s' hh)
  have h1 : u.Homotopic (ContinuousMap.const _ (u 1)) := by
    refine ⟨⟨v, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨s, rfl⟩ := Loops.Degree.onto z
      exact (hv (0, s)).trans (H.apply_zero s)
    · obtain ⟨s, rfl⟩ := Loops.Degree.onto z
      exact (hv (1, s)).trans (H.apply_one s)
  let γ : Path (u 1) p := PathConnectedSpace.somePath _ _
  exact h1.trans ⟨⟨⟨fun q => γ q.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

/-- Every map from the circle to `ℂ^k ∖ {0}` with `k ≥ 2` is homotopic to the constant map `e_1`. -/
lemma vector_const (v : C(Circle, NZ (m + 2))) : v.Homotopic (ContinuousMap.const _ (e₁ (m + 1))) := by
  have hn : ∀ z, 0 < nrm (v z).1 := fun z => nrm_pos (v z).2
  have hc : Continuous fun z => nrm (v z).1 := continuous_nrm.comp (continuous_subtypeVal.comp v.continuous)
  -- the inclusion of the unit sphere, and `v / |v|`
  let ι : C(CS (m + 2), NZ (m + 2)) := ⟨fun x => ⟨WithLp.ofLp x.1, fun h => by
    have := mem_sphere_zero_iff_norm.1 x.2
    rw [show x.1 = 0 from (WithLp.ofLp_eq_zero 2).1 h] at this
    simp at this⟩, ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal).subtype_mk _⟩
  have hu : Continuous fun z => WithLp.toLp 2 (((nrm (v z).1 : ℝ) : ℂ)⁻¹ • (v z).1) :=
    (PiLp.continuous_toLp 2 _).comp (Continuous.smul
      (Continuous.inv₀ (Complex.continuous_ofReal.comp hc) fun z =>
        Complex.ofReal_ne_zero.2 (hn z).ne') (continuous_subtypeVal.comp v.continuous))
  have hs : ∀ z, WithLp.toLp 2 (((nrm (v z).1 : ℝ) : ℂ)⁻¹ • (v z).1) ∈ CS (m + 2) := fun z => by
    rw [mem_sphere_zero_iff_norm]
    change nrm _ = 1
    rw [nrm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hn z).le,
      inv_mul_cancel₀ (hn z).ne']
  let u : C(Circle, CS (m + 2)) := ⟨fun z => ⟨_, hs z⟩, hu.subtype_mk hs⟩
  -- the homotopy `v |v|^{-t}`
  have h1 : v.Homotopic (ι.comp u) := by
    refine ⟨⟨⟨fun q => ⟨((nrm (v q.2).1 ^ (-(q.1 : ℝ)) : ℝ) : ℂ) • (v q.2).1,
      smul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos (hn _) _).ne') (v q.2).2⟩, ?_⟩,
      fun z => ?_, fun z => ?_⟩⟩
    · exact ((Complex.continuous_ofReal.comp ((hc.comp continuous_snd).rpow
        (continuous_subtypeVal.comp continuous_fst).neg fun q => Or.inl (hn _).ne')).smul
        (continuous_subtypeVal.comp (v.continuous.comp continuous_snd))).subtype_mk _
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp [ι, u, Real.rpow_neg_one])
  have := simply (k := m + 2) (by omega)
  have h2 := (ContinuousMap.Homotopic.refl ι).comp (to_const u ⟨WithLp.toLp 2 (e₁ (m + 1)).1, by
    simp [e₁]⟩)
  exact h1.trans h2

/-- The block matrix `(1, c; 0, A)`. -/
def bord (c : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons 1 c) fun i => Fin.cons 0 (A i))

lemma det_bord (c : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) : (bord c A).det = A.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have : (bord c A).submatrix (Fin.succAbove 0) Fin.succ = A := by ext i j; simp [bord]
  rw [this]; simp [bord]

lemma continuous_bord {Z : Type*} [TopologicalSpace Z] {c : Z → Fin m → ℂ}
    {A : Z → Matrix (Fin m) (Fin m) ℂ} (hc : Continuous c) (hA : Continuous A) :
    Continuous fun z => bord (c z) (A z) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [bord, of_apply, Fin.cons_zero, Fin.cons_succ]
  · exact continuous_const
  · exact (continuous_apply j).comp hc
  · exact continuous_const
  · exact hA.matrix_elem i j

lemma isUnit_bord (c : Fin m → ℂ) (A : GL (Fin m) ℂ) : IsUnit (bord c A.1) := by
  rw [isUnit_iff_isUnit_det, det_bord]; exact (isUnit_iff_isUnit_det _).1 A.isUnit

/-- `A ↦ (1, 0; 0, A)`. -/
def low (m : ℕ) : C(GL (Fin m) ℂ, GL (Fin (m + 1)) ℂ) :=
  (exists_toGL (Z := GL (Fin m) ℂ) (continuous_bord continuous_const Units.continuous_val)
    (isUnit_bord 0)).choose

lemma low_val (A : GL (Fin m) ℂ) : (low m A).1 = bord 0 A.1 :=
  (exists_toGL (Z := GL (Fin m) ℂ) (continuous_bord continuous_const Units.continuous_val)
    (isUnit_bord 0)).choose_spec A

/-- The determinant as a continuous map. -/
def dt (k : ℕ) : C(GL (Fin k) ℂ, ℂˣ) := ⟨GeneralLinearGroup.det, GeneralLinearGroup.continuous_det⟩

lemma dt_val (A : GL (Fin k) ℂ) : (dt k A).1 = A.1.det := rfl

/-- `z ↦ z / |z|`. -/
def arg : C(ℂˣ, Circle) := ⟨fun z => ⟨z.1 / ‖z.1‖, mem_sphere_zero_iff_norm.2 (by simp)⟩,
  ((Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
    fun z => by simp).subtype_mk _)⟩

lemma arg_val (z : ℂˣ) : (arg z : ℂ) = z.1 / ‖z.1‖ := rfl

lemma arg_mul (a b : ℂˣ) : arg (a * b) = arg a * arg b :=
  Subtype.ext (by simp [arg_val, mul_div_mul_comm])

/-- The degree of a map `S¹ → ℂ ∖ {0}`: the degree of `f / |f|`. -/
def dg (f : C(Circle, ℂˣ)) : ℤ := Loops.Degree.degree (arg.comp f)

/-- `deg(det g)`. -/
def deg (g : C(Circle, GL (Fin k) ℂ)) : ℤ := dg ((dt k).comp g)

lemma dg_invariant {f g : C(Circle, ℂˣ)} (h : f.Homotopic g) : dg f = dg g :=
  Loops.Degree.invariant _ _ ((ContinuousMap.Homotopic.refl arg).comp h)

lemma deg_invariant {g h : C(Circle, GL (Fin k) ℂ)} (e : g.Homotopic h) : deg g = deg h :=
  dg_invariant ((ContinuousMap.Homotopic.refl (dt k)).comp e)

lemma dg_mul (f g : C(Circle, ℂˣ)) : dg (f * g) = dg f + dg g := by
  have h := Loops.Degree.compute (arg.comp (f * g))
    (a := fun s => Loops.Degree.angle (arg.comp f) s + Loops.Degree.angle (arg.comp g) s)
    (by fun_prop) fun s => by
      rw [Loops.Lifting.eadd, Loops.Degree.angle_spec, Loops.Degree.angle_spec]
      exact (arg_mul _ _).symm
  have h1 := Loops.Degree.delta (arg.comp f)
  have h2 := Loops.Degree.delta (arg.comp g)
  have : ((dg (f * g) : ℤ) : ℝ) = dg f + dg g := by
    rw [dg, ← h, dg, dg, ← h1, ← h2]; ring
  exact_mod_cast this

/-- The map `z ↦ z^d`. -/
def pw (d : ℤ) : C(Circle, ℂˣ) := ⟨fun z => Circle.toUnits z ^ d, by
  have h : Continuous (Circle.toUnits : Circle → ℂˣ) := by
    refine Units.continuous_iff.2 ⟨continuous_subtypeVal, ?_⟩
    exact ((continuous_subtypeVal (p := (· ∈ Submonoid.unitSphere ℂ))).inv₀ Circle.coe_ne_zero).congr fun z => (Units.val_inv_eq_inv_val (Circle.toUnits z)).symm
  exact h.zpow d⟩

lemma pw_val (d : ℤ) (z : Circle) : (pw d z).1 = (z : ℂ) ^ d := by simp [pw]

lemma arg_pw (d : ℤ) (z : Circle) : arg (pw d z) = z ^ d :=
  Subtype.ext (by simp [arg_val, pw_val])

lemma dg_pw (d : ℤ) : dg (pw d) = d := by
  have h := Loops.Degree.compute (arg.comp (pw d)) (a := fun s => d * (s : ℝ)) (by fun_prop) fun s => by
    change _ = arg (pw d (Loops.Degree.lap s))
    rw [arg_pw, Loops.Degree.lap, Loops.Lifting.e, Loops.Lifting.e, ← Circle.exp_zsmul]
    congr 1; simp; ring
  simp at h
  exact_mod_cast h.symm

/-- The case `k = 1`: `g |g|^{-t}` leads to `g / |g|`, and maps `S¹ → S¹` are classified by the
degree. -/
lemma units_normal (f : C(Circle, ℂˣ)) : f.Homotopic (pw (dg f)) := by
  let inc : C(Circle, ℂˣ) := pw 1
  have hi : ∀ f : C(Circle, ℂˣ), f.Homotopic (inc.comp (arg.comp f)) := fun f => by
    have hn : ∀ z, 0 < ‖(f z).1‖ := fun z => norm_pos_iff.2 (f z).ne_zero
    let F : I × Circle → ℂ := fun q => ((‖(f q.2).1‖ ^ (-(q.1 : ℝ)) : ℝ) : ℂ) * (f q.2).1
    have h0 : ∀ q, F q ≠ 0 := fun q => mul_ne_zero
      (by exact_mod_cast (Real.rpow_pos_of_pos (hn _) _).ne') (f q.2).ne_zero
    have hf : Continuous fun q : I × Circle => (f q.2).1 :=
      Units.continuous_val.comp (f.continuous.comp continuous_snd)
    have hF : Continuous F := (Complex.continuous_ofReal.comp (hf.norm.rpow
      (continuous_subtypeVal.comp continuous_fst).neg fun q => Or.inl (hn _).ne')).mul hf
    refine ⟨⟨⟨fun q => Units.mk0 (F q) (h0 q), Units.continuous_iff.2 ⟨hF, ?_⟩⟩, fun z => ?_,
      fun z => ?_⟩⟩
    · exact (hF.inv₀ h0).congr fun q => by simp
    · exact Units.ext (by simp [F])
    · refine Units.ext ?_
      change F (1, z) = (pw 1 (arg (f z))).1
      rw [pw_val]
      simp [F, arg_val, Real.rpow_neg_one, div_eq_inv_mul]
  have h := (Loops.Degree.classification (arg.comp f) (arg.comp (pw (dg f)))).2 (dg_pw (dg f)).symm
  exact (hi f).trans (((ContinuousMap.Homotopic.refl inc).comp h).trans (hi _).symm)

lemma exists_norma (m : ℕ) (d : ℤ) : ∃ g : C(Circle, GL (Fin (m + 1)) ℂ),
    ∀ z, (g z).1 = diagonal (Function.update 1 (Fin.last m) ((pw d z).1)) :=
  exists_toGL ((continuous_const.update _ (Units.continuous_val.comp (pw d).continuous)).matrix_diagonal)
    fun z => by
      rw [isUnit_iff_isUnit_det, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp

/-- The diagonal matrix with the entries `1, …, 1, z^d`. -/
def norma (m : ℕ) (d : ℤ) : C(Circle, GL (Fin (m + 1)) ℂ) := (exists_norma m d).choose

lemma norma_val (m : ℕ) (d : ℤ) (z : Circle) :
    (norma m d z).1 = diagonal (Function.update 1 (Fin.last m) ((z : ℂ) ^ d)) := by
  rw [← pw_val]
  exact (exists_norma m d).choose_spec z

lemma deg_norma (m : ℕ) (d : ℤ) : deg (norma m d) = d := by
  have : (dt (m + 1)).comp (norma m d) = pw d := by
    ext1 z
    refine Units.ext ?_
    change (norma m d z).1.det = _
    rw [norma_val, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _), pw_val]
    simp
  rw [deg, this, dg_pw]

lemma low_norma (m : ℕ) (d : ℤ) : (low (m + 1)).comp (norma m d) = norma (m + 1) d := by
  ext1 z
  refine Units.ext ?_
  change (low (m + 1) (norma m d z)).1 = _
  rw [low_val, norma_val, norma_val]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [bord]
  · simp [bord, diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
  · simp [bord]
  · by_cases hij : i = j
    · subst hij
      by_cases hi : i = Fin.last m
      · subst hi; simp [bord, ← Fin.succ_last]
      · simp [bord, ← Fin.succ_last, hi, Fin.succ_inj]
    · simp [bord, hij, Fin.succ_inj]

/-- `top.bundles.k-sphere.proof`, step 2: a map `g : S¹ → GL_k(ℂ)` with `k ≥ 1` is homotopic to the
diagonal matrix with the entries `1, …, 1, z^d`, where `d = deg(det g)`. -/
theorem normal_form : ∀ (m : ℕ) (g : C(Circle, GL (Fin (m + 1)) ℂ)), g.Homotopic (norma m (deg g))
  | 0, g => by
    -- `GL_1(ℂ)` is `ℂ ∖ {0}`
    obtain ⟨j, hj⟩ := exists_toGL (Z := ℂˣ) (k := 1)
      (A := fun c => diagonal (Function.update 1 (Fin.last 0) c.1))
      ((continuous_const.update _ Units.continuous_val).matrix_diagonal)
      fun z => by
        rw [isUnit_iff_isUnit_det, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp
    have h1 : j.comp ((dt 1).comp g) = g := by
      ext1 z
      refine Units.ext ((hj _).trans ?_)
      ext a b
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      simp [dt_val, det_unique]
    have h2 : j.comp (pw (deg g)) = norma 0 (deg g) := by
      ext1 z
      refine Units.ext ((hj _).trans ?_)
      rw [norma_val, pw_val]
    have h := (ContinuousMap.Homotopic.refl j).comp (units_normal ((dt 1).comp g))
    rw [h1] at h
    exact h2 ▸ h
  | m + 1, g => by
    -- the first column is homotopic to `e_1`
    let v : C(Circle, NZ (m + 2)) := ⟨fun z => ⟨(g z).1.col 0, fun h => by
        have hd := (isUnit_iff_isUnit_det _).1 (g z).isUnit
        rw [det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i] at hd
        exact not_isUnit_zero hd⟩,
      (continuous_pi fun i => (Units.continuous_val.comp g.continuous).matrix_elem i 0).subtype_mk _⟩
    obtain ⟨V⟩ := vector_const v
    obtain ⟨G, hG0, hG⟩ := change_column g ⟨fun p => (V p).1, continuous_subtypeVal.comp V.continuous⟩
      (fun p => (V p).2) fun z => congrArg Subtype.val (V.apply_zero z)
    -- the end of the homotopy is `(1, c; 0, A)`
    let g₁ : C(Circle, GL (Fin (m + 2)) ℂ) := ⟨fun z => G (1, z), by fun_prop⟩
    have h1 : g.Homotopic g₁ := ⟨⟨G, hG0, fun z => rfl⟩⟩
    let c : Circle → Fin (m + 1) → ℂ := fun z j => (g₁ z).1 0 j.succ
    let A : Circle → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun z => (g₁ z).1.submatrix Fin.succ Fin.succ
    have hg₁ : Continuous fun z => (g₁ z).1 := Units.continuous_val.comp g₁.continuous
    have hc : Continuous c := continuous_pi fun j => hg₁.matrix_elem 0 j.succ
    have hA : Continuous A := hg₁.matrix_submatrix _ _
    have hb : ∀ z, (g₁ z).1 = bord (c z) (A z) := fun z => by
      have hz : (g₁ z).1.col 0 = Pi.single 0 1 :=
        (hG (1, z)).trans (congrArg Subtype.val (V.apply_one z))
      ext i j
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa [bord] using congrFun hz 0
        · simpa [bord] using congrFun hz i.succ
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [bord, c, A]
    obtain ⟨g', hg'⟩ := exists_toGL hA fun z => by
      rw [isUnit_iff_isUnit_det, ← det_bord (c z), ← hb, ← isUnit_iff_isUnit_det]
      exact (g₁ z).isUnit
    -- replace `c` by `(1 - t) c`
    have h2 : g₁.Homotopic ((low (m + 1)).comp g') := by
      obtain ⟨H, hH⟩ := exists_toGL (Z := I × Circle)
        (A := fun q => bord ((1 - ((q.1 : ℝ) : ℂ)) • c q.2) (g' q.2).1)
        (continuous_bord ((continuous_const.sub (Complex.continuous_ofReal.comp
          (continuous_subtypeVal.comp continuous_fst))).smul (hc.comp continuous_snd))
          (Units.continuous_val.comp (g'.continuous.comp continuous_snd))) fun q => isUnit_bord _ _
      refine ⟨⟨H, fun z => Units.ext ((hH _).trans ?_), fun z => Units.ext ((hH _).trans ?_)⟩⟩
      · rw [hb, hg']; simp
      · change _ = (low (m + 1) (g' z)).1
        rw [low_val]; simp
    -- induction
    have h3 := (ContinuousMap.Homotopic.refl (low (m + 1))).comp (normal_form m g')
    rw [low_norma] at h3
    have h4 := h1.trans (h2.trans h3)
    -- the determinants of homotopic maps
    have h5 := deg_invariant h4
    rw [deg_norma] at h5
    rwa [← h5] at h4

/-- Maps `S¹ → GL_k(ℂ)` are homotopic if and only if their determinants have the same degree. -/
theorem homotopic_iff (g h : C(Circle, GL (Fin k) ℂ)) : g.Homotopic h ↔ deg g = deg h := by
  refine ⟨deg_invariant, fun e => ?_⟩
  cases k with
  | zero =>
    have : g = h := ContinuousMap.ext fun z => Units.ext (by ext i; exact i.elim0)
    exact this ▸ ContinuousMap.Homotopic.refl _
  | succ m => exact (normal_form m g).trans (by rw [e]; exact (normal_form m h).symm)

end Arche.Lessons.KTheory.Column
