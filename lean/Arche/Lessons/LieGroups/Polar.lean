import Mathlib
import Arche.Lessons.LieGroups.Derivative
import Arche.Lessons.LieGroups.Products
import Arche.Lessons.LieGroups.Torus
import Arche.Lessons.LieGroups.Rotations

noncomputable section
namespace Arche.Lessons.LieGroups.Polar
open Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev M (𝕜 : Type) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜

/-- The Hermitian matrices; for the real numbers these are the symmetric matrices. -/
abbrev Herm (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := {H : M 𝕜 n // H.IsHermitian}

/-- The unitary matrices; for the real numbers these are the orthogonal matrices. -/
abbrev U (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := unitaryGroup (Fin n) 𝕜

instance : FirstCountableTopology (M 𝕜 n) :=
  inferInstanceAs (FirstCountableTopology (Fin n → Fin n → 𝕜))

lemma inverse (X : M 𝕜 n) : exp X * exp (-X) = 1 ∧ exp (-X) * exp X = 1 := Derivative.inv_exp X

/-- The diagonal matrix with real entries. -/
def dg (d : Fin n → ℝ) : M 𝕜 n := diagonal fun i => (d i : 𝕜)

lemma exp_dg (d : Fin n → ℝ) : exp (dg d : M 𝕜 n) = dg fun i => Real.exp (d i) := by
  refine (Matrix.exp_diagonal _).trans ?_
  unfold dg
  congr 1; funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact (algebraMap_exp_comm (𝕂 := ℝ) (d i)).symm

/-- A unitary matrix as an invertible one. -/
def toGL : U 𝕜 n →* (M 𝕜 n)ˣ := Unitary.toUnits

lemma toGL_val (u : U 𝕜 n) : (toGL u).val = u.val := rfl
lemma toGL_inv (u : U 𝕜 n) : (toGL u)⁻¹.val = star u.val := rfl

lemma exp_conj (u : U 𝕜 n) (X : M 𝕜 n) :
    exp (u.val * X * star u.val) = u.val * exp X * star u.val :=
  Matrix.exp_units_conj (toGL u) X

/-- A Hermitian matrix has an orthonormal basis of eigenvectors. -/
lemma spectral (H : M 𝕜 n) (h : H.IsHermitian) :
    ∃ (u : U 𝕜 n) (d : Fin n → ℝ), H = u.val * dg d * star u.val :=
  ⟨h.eigenvectorUnitary, h.eigenvalues, h.spectral_theorem⟩

lemma herm (u : U 𝕜 n) (d : Fin n → ℝ) : (u.val * dg d * star u.val : M 𝕜 n).IsHermitian := by
  change (_)ᴴ = _
  have e : (dg d : M 𝕜 n)ᴴ = dg d := by
    unfold dg; rw [diagonal_conjTranspose]; congr 1; funext i; simp
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, e,
    mul_assoc]

lemma uu (u : U 𝕜 n) : star u.val * u.val = 1 := mem_unitaryGroup_iff'.mp u.2
lemma uu' (u : U 𝕜 n) : u.val * star u.val = 1 := mem_unitaryGroup_iff.mp u.2

/-- The columns of the unitary matrix are eigenvectors. -/
lemma column (u : U 𝕜 n) (d : Fin n → ℝ) (j : Fin n) :
    (u.val * dg d * star u.val) *ᵥ (u.val.col j) = (d j : 𝕜) • u.val.col j := by
  have e : u.val * dg d * star u.val * u.val = u.val * dg d := by rw [mul_assoc, uu, mul_one]
  funext i
  have := congrFun (congrFun e i) j
  rw [dg, mul_diagonal, mul_comm (u.val i j)] at this
  exact this

/-- The eigenvectors of `e^H` for `e^μ` are those of `H` for `μ`. -/
lemma eigen (H : M 𝕜 n) (h : H.IsHermitian) (μ : ℝ) (v : Fin n → 𝕜) :
    exp H *ᵥ v = (Real.exp μ : 𝕜) • v ↔ H *ᵥ v = (μ : 𝕜) • v := by
  obtain ⟨u, d, rfl⟩ := spectral H h
  have key (e : Fin n → ℝ) (c : ℝ) : (u.val * dg e * star u.val) *ᵥ v = (c : 𝕜) • v ↔
      ∀ j, (e j : 𝕜) * (star u.val *ᵥ v) j = c * (star u.val *ᵥ v) j := by
    constructor
    · intro hv j
      have := congrArg (star u.val *ᵥ ·) hv
      simp only [mulVec_mulVec, mulVec_smul] at this
      rw [← mul_assoc, ← mul_assoc, uu, one_mul, ← mulVec_mulVec] at this
      have := congrFun this j
      rwa [dg, mulVec_diagonal] at this
    · intro hv
      have w : dg e *ᵥ (star u.val *ᵥ v) = (c : 𝕜) • (star u.val *ᵥ v) := by
        funext j; rw [dg, mulVec_diagonal]; exact hv j
      rw [← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_smul, mulVec_mulVec, uu', one_mulVec]
  rw [exp_conj, exp_dg, key, key]
  refine forall_congr' fun j => ?_
  rw [mul_eq_mul_right_iff, mul_eq_mul_right_iff, RCLike.ofReal_inj, RCLike.ofReal_inj,
    Real.exp_eq_exp]

/-- Step 1: the Hermitian logarithm is unique. -/
lemma unique {H K : M 𝕜 n} (h : H.IsHermitian) (k : K.IsHermitian) (e : exp H = exp K) :
    H = K := by
  obtain ⟨u, d, hu⟩ := spectral K k
  have col (j : Fin n) : H *ᵥ u.val.col j = K *ᵥ u.val.col j := by
    have a : K *ᵥ u.val.col j = (d j : 𝕜) • u.val.col j := by rw [hu]; exact column u d j
    rw [a, ← eigen H h, e, eigen K k, a]
  have m : H * u.val = K * u.val := by
    ext i j; exact congrFun (col j) i
  calc H = H * u.val * star u.val := by rw [mul_assoc, uu', mul_one]
    _ = K * u.val * star u.val := by rw [m]
    _ = K := by rw [mul_assoc, uu', mul_one]

/-- Step 1: a positive definite matrix has a Hermitian logarithm. -/
lemma exists_log (P : M 𝕜 n) (hP : P.PosDef) : ∃ H : Herm 𝕜 n, exp H.val = P := by
  let u := hP.isHermitian.eigenvectorUnitary
  let l := hP.isHermitian.eigenvalues
  have e : P = u.val * dg l * star u.val := hP.isHermitian.spectral_theorem
  refine ⟨⟨u.val * dg (fun i => Real.log (l i)) * star u.val, herm u _⟩, ?_⟩
  rw [exp_conj, exp_dg]
  have l' : (fun i => Real.exp (Real.log (l i))) = l := funext fun i =>
    Real.exp_log (hP.eigenvalues_pos i)
  rw [l']
  exact e.symm

lemma exp_herm {H : M 𝕜 n} (h : H.IsHermitian) : (exp H).IsHermitian := h.exp

lemma herm_smul {H : M 𝕜 n} (h : H.IsHermitian) (r : ℝ) : (r • H).IsHermitian := by
  change (_)ᴴ = _; rw [conjTranspose_smul, h, star_trivial]

lemma exp_double (H : M 𝕜 n) : exp ((2 : ℝ) • H) = exp H * exp H := by
  rw [two_smul]; exact Products.exp_add' (Commute.refl H)

/-- The exponential of a matrix as an element of the group. -/
def ex (X : M 𝕜 n) : (M 𝕜 n)ˣ :=
  ⟨exp X, exp (-X), (inverse X).1, (inverse X).2⟩

lemma ex_val (X : M 𝕜 n) : (ex X).val = exp X := rfl

lemma gram (g : (M 𝕜 n)ˣ) : (g.valᴴ * g.val).PosDef :=
  .conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr g.isUnit)

lemma exp_posDef {H : M 𝕜 n} (h : H.IsHermitian) : (exp H).PosDef := by
  have e : exp H = (exp ((1 / 2 : ℝ) • H))ᴴ * exp ((1 / 2 : ℝ) • H) := by
    rw [exp_herm (herm_smul h _), ← exp_double, smul_smul]; norm_num
  rw [e]
  exact gram (ex _)

/-- Step 1: the eigenvalues of `H` are bounded in terms of `e^H` and its inverse. -/
lemma bound (u : U 𝕜 n) (d : Fin n → ℝ) (C : ℝ)
    (h1 : ‖exp (u.val * dg d * star u.val)‖ ≤ C) (h2 : ‖exp (-(u.val * dg d * star u.val))‖ ≤ C)
    (j : Fin n) : |d j| ≤ Real.log C := by
  set H := u.val * dg d * star u.val with hH
  let v := u.val.col j
  have v0 : v ≠ 0 := by
    intro h
    have := congrFun (congrFun (uu u) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have z (i : Fin n) : u.val i j = 0 := congrFun h i
    simp [z] at this
  have pv : 0 < ‖v‖ := norm_pos_iff.mpr v0
  have a : exp H *ᵥ v = (Real.exp (d j) : 𝕜) • v := (eigen H (herm u d) _ _).mpr (column u d j)
  have b1 : Real.exp (d j) ≤ C := by
    have n1 := linfty_opNorm_mulVec (exp H) v
    rw [a, norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)] at n1
    exact (le_of_mul_le_mul_right n1 pv).trans h1
  have b2 : 1 ≤ C * Real.exp (d j) := by
    have e : v = (Real.exp (d j) : 𝕜) • (exp (-H) *ᵥ v) := by
      rw [← mulVec_smul, ← a, mulVec_mulVec, (inverse H).2, one_mulVec]
    have n2 := linfty_opNorm_mulVec (exp (-H)) v
    have n3 : ‖v‖ ≤ Real.exp (d j) * (C * ‖v‖) := by
      conv_lhs => rw [e, norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (n2.trans (mul_le_mul_of_nonneg_right h2 pv.le))
        (Real.exp_pos _).le
    refine le_of_mul_le_mul_right ?_ pv
    linarith
  have C0 : 0 < C := (Real.exp_pos _).trans_le b1
  refine abs_le.mpr ⟨?_, (Real.le_log_iff_exp_le C0).mpr b1⟩
  have : Real.exp (-d j) ≤ C := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; exact b2
  linarith [(Real.le_log_iff_exp_le C0).mpr this]

lemma exp_cont : Continuous (exp : M 𝕜 n → M 𝕜 n) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (M 𝕜 n)
  exact exp_continuous

lemma unit_cont {X : Type*} [TopologicalSpace X] {f : X → (M 𝕜 n)ˣ}
    (h : Continuous fun x => (f x).val) : Continuous f :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr h

lemma ex_cont : Continuous (ex : M 𝕜 n → (M 𝕜 n)ˣ) := unit_cont exp_cont

/-- Step 1: convergent exponentials of Hermitian matrices have convergent logarithms, because a
bounded sequence has limit points and each of them is the unique logarithm. -/
lemma converge (H : ℕ → M 𝕜 n) (h : ∀ k, (H k).IsHermitian) (L : M 𝕜 n) (l : L.IsHermitian)
    (c : Tendsto (fun k => exp (H k)) atTop (𝓝 (exp L))) : Tendsto H atTop (𝓝 L) := by
  choose u d hu using fun k => spectral (H k) (h k)
  have c' : Tendsto (fun k => ex (H k)) atTop (𝓝 (ex L)) :=
    Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr c
  have ci : Tendsto (fun k => exp (-H k)) atTop (𝓝 (exp (-L))) :=
    (Units.continuous_val.tendsto _).comp c'.inv
  obtain ⟨C1, hC1⟩ := (Metric.isBounded_range_of_tendsto _ c).exists_norm_le
  obtain ⟨C2, hC2⟩ := (Metric.isBounded_range_of_tendsto _ ci).exists_norm_le
  let C := max C1 C2
  have bd (k : ℕ) (j : Fin n) : |d k j| ≤ Real.log C := by
    refine bound (u k) (d k) C ?_ ?_ j <;> rw [← hu k]
    · exact (hC1 _ ⟨k, rfl⟩).trans (le_max_left _ _)
    · exact (hC2 _ ⟨k, rfl⟩).trans (le_max_right _ _)
  let S : Set (U 𝕜 n × (Fin n → ℝ)) :=
    Set.univ ×ˢ Set.Icc (fun _ => -Real.log C) (fun _ => Real.log C)
  have cS : IsCompact S := isCompact_univ.prod isCompact_Icc
  let F : U 𝕜 n × (Fin n → ℝ) → M 𝕜 n := fun p => p.1.val * dg p.2 * star p.1.val
  have cF : Continuous F := by
    have c1 : Continuous fun p : U 𝕜 n × (Fin n → ℝ) => p.1.val :=
      continuous_subtypeVal.comp continuous_fst
    have c2 : Continuous fun p : U 𝕜 n × (Fin n → ℝ) => (dg p.2 : M 𝕜 n) :=
      Continuous.matrix_diagonal (continuous_pi fun i =>
        RCLike.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd))
    exact (c1.mul c2).mul c1.star
  have mem (k : ℕ) : H k ∈ F '' S := ⟨(u k, d k), ⟨trivial,
    fun j => (abs_le.mp (bd k j)).1, fun j => (abs_le.mp (bd k j)).2⟩, (hu k).symm⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨L', ⟨p, -, hp⟩, φ, hφ, lim⟩ := (cS.image cF).tendsto_subseq fun k => mem (ns k)
  have hL' : L'.IsHermitian := hp ▸ herm p.1 p.2
  have e : exp L' = exp L := tendsto_nhds_unique ((exp_cont.tendsto L').comp lim)
    (c.comp (hns.comp hφ.tendsto_atTop))
  exact ⟨φ, unique hL' l e ▸ lim⟩

abbrev Pos (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := {P : M 𝕜 n // P.PosDef}

instance : FirstCountableTopology (Pos 𝕜 n) :=
  (Topology.IsEmbedding.subtypeVal
    (p := fun P : M 𝕜 n => P.PosDef)).isInducing.firstCountableTopology

/-- Step 1: the exponential is a homeomorphism from the Hermitian to the positive definite
matrices. -/
def expH (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Herm 𝕜 n ≃ₜ Pos 𝕜 n where
  toFun H := ⟨exp H.val, exp_posDef H.2⟩
  invFun P := (exists_log P.val P.2).choose
  left_inv H := Subtype.ext (unique (Subtype.prop _) H.2
    (exists_log (exp H.val) (exp_posDef H.2)).choose_spec)
  right_inv P := Subtype.ext (exists_log P.val P.2).choose_spec
  continuous_toFun := (exp_cont.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    refine continuous_iff_seqContinuous.mpr fun P Q hP => ?_
    refine tendsto_subtype_rng.mpr (converge _ (fun k => Subtype.prop _) _ (Subtype.prop _) ?_)
    have s (P : Pos 𝕜 n) : exp ((exists_log P.val P.2).choose).val = P.val :=
      (exists_log P.val P.2).choose_spec
    simp only [Function.comp_apply, s]
    exact tendsto_subtype_rng.mp hP

/-- The Hermitian matrix `H` with `e^{2H} = M* M`. -/
def logPart (g : (M 𝕜 n)ˣ) : Herm 𝕜 n :=
  ⟨(1 / 2 : ℝ) • ((expH 𝕜 n).symm ⟨_, gram g⟩).val, herm_smul (Subtype.prop _) _⟩

lemma logPart_spec (g : (M 𝕜 n)ˣ) :
    exp (logPart g).val * exp (logPart g).val = g.valᴴ * g.val := by
  rw [← exp_double]
  have : (2 : ℝ) • (logPart g).val = ((expH 𝕜 n).symm ⟨_, gram g⟩).val := by
    change (2 : ℝ) • (1 / 2 : ℝ) • _ = _
    rw [smul_smul]; norm_num
  rw [this]
  exact congrArg Subtype.val ((expH 𝕜 n).apply_symm_apply ⟨_, gram g⟩)

lemma logPart_cont : Continuous (logPart : (M 𝕜 n)ˣ → Herm 𝕜 n) := by
  have c : Continuous fun g : (M 𝕜 n)ˣ => g.valᴴ * g.val :=
    Units.continuous_val.matrix_conjTranspose.mul Units.continuous_val
  have c1 : Continuous fun g : (M 𝕜 n)ˣ => (⟨_, gram g⟩ : Pos 𝕜 n) := c.subtype_mk _
  have c2 : Continuous fun g : (M 𝕜 n)ˣ => ((expH 𝕜 n).symm ⟨_, gram g⟩).val :=
    continuous_subtypeVal.comp ((expH 𝕜 n).symm.continuous.comp c1)
  exact (c2.const_smul (1 / 2 : ℝ)).subtype_mk _

/-- The unitary matrix `M e^{-H}`. -/
def unitPart (g : (M 𝕜 n)ˣ) : U 𝕜 n := ⟨g.val * exp (-(logPart g).val), by
  have h : (-(logPart g).val).IsHermitian := (logPart g).2.neg
  have i := inverse (logPart g).val
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, exp_herm h]
  calc _ = exp (-(logPart g).val) * (g.valᴴ * g.val) * exp (-(logPart g).val) := by
        simp only [mul_assoc]
    _ = (exp (-(logPart g).val) * exp (logPart g).val) *
          (exp (logPart g).val * exp (-(logPart g).val)) := by
        rw [← logPart_spec]; simp only [mul_assoc]
    _ = 1 := by rw [i.1, i.2, one_mul]⟩

/-- Step 2: `(U, H) ↦ U e^H` is a homeomorphism. -/
def polarMap (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : U 𝕜 n × Herm 𝕜 n ≃ₜ (M 𝕜 n)ˣ where
  toFun p := toGL p.1 * ex p.2.val
  invFun g := (unitPart g, logPart g)
  left_inv := by
    rintro ⟨u, H⟩
    have l : logPart (toGL u * ex H.val) = H := by
      have e := logPart_spec (toGL u * ex H.val)
      rw [Units.val_mul, toGL_val, ex_val, conjTranspose_mul, exp_herm H.2] at e
      have e2 : exp H.val * (u.val)ᴴ * (u.val * exp H.val) = exp H.val * exp H.val := by
        calc _ = exp H.val * (star u.val * u.val) * exp H.val := by
              rw [star_eq_conjTranspose]; simp only [mul_assoc]
          _ = _ := by rw [uu, mul_one]
      rw [e2, ← exp_double, ← exp_double] at e
      have := unique (herm_smul (Subtype.prop _) 2) (herm_smul H.2 2) e
      exact Subtype.ext (smul_right_injective _ (two_ne_zero (α := ℝ)) this)
    refine Prod.ext (Subtype.ext ?_) l
    change u.val * exp H.val * exp (-(logPart (toGL u * ex H.val)).val) = u.val
    rw [l, mul_assoc, (inverse _).1, mul_one]
  right_inv := by
    intro g
    refine Units.ext ?_
    change g.val * exp (-(logPart g).val) * exp (logPart g).val = g.val
    rw [mul_assoc, (inverse _).2, mul_one]
  continuous_toFun := by
    refine unit_cont ?_
    exact (continuous_subtypeVal.comp continuous_fst).mul
      (exp_cont.comp (continuous_subtypeVal.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) logPart_cont
    exact Units.continuous_val.mul (exp_cont.comp (continuous_subtypeVal.comp logPart_cont).neg)

lemma polarMap_val (u : U 𝕜 n) (H : Herm 𝕜 n) :
    (polarMap 𝕜 n (u, H)).val = u.val * exp H.val := rfl

/-- Step 3: the map `r_s(U e^H) = U e^{(1-s)H}`. -/
def retract (p : ℝ × (M 𝕜 n)ˣ) : (M 𝕜 n)ˣ :=
  polarMap 𝕜 n (((polarMap 𝕜 n).symm p.2).1,
    ⟨(1 - p.1) • ((polarMap 𝕜 n).symm p.2).2.val, herm_smul (Subtype.prop _) _⟩)

lemma retract_cont : Continuous (retract : ℝ × (M 𝕜 n)ˣ → (M 𝕜 n)ˣ) := by
  have c : Continuous fun p : ℝ × (M 𝕜 n)ˣ => (polarMap 𝕜 n).symm p.2 :=
    (polarMap 𝕜 n).symm.continuous.comp continuous_snd
  refine (polarMap 𝕜 n).continuous.comp ((continuous_fst.comp c).prodMk ?_)
  exact Continuous.subtype_mk ((continuous_const.sub continuous_fst).smul
    (continuous_subtypeVal.comp (continuous_snd.comp c))) _

lemma retract_zero (g : (M 𝕜 n)ˣ) : retract (0, g) = g := by
  have : (⟨(1 - (0 : ℝ)) • ((polarMap 𝕜 n).symm g).2.val, herm_smul (Subtype.prop _) _⟩ :
      Herm 𝕜 n) = ((polarMap 𝕜 n).symm g).2 := Subtype.ext (by simp)
  change polarMap 𝕜 n (_, ⟨(1 - (0 : ℝ)) • _, _⟩) = g
  rw [this]
  exact (polarMap 𝕜 n).apply_symm_apply g

lemma retract_one (g : (M 𝕜 n)ˣ) : retract (1, g) = toGL ((polarMap 𝕜 n).symm g).1 := by
  refine Units.ext ?_
  have e (X : M 𝕜 n) : exp ((1 - (1 : ℝ)) • X) = 1 := by rw [sub_self, zero_smul, exp_zero]
  exact (congrArg _ (e _)).trans (mul_one _)

lemma retract_unitary (s : ℝ) (u : U 𝕜 n) : retract (s, toGL u) = toGL u := by
  have e : toGL u = polarMap 𝕜 n (u, ⟨0, isHermitian_zero⟩) := by
    refine Units.ext ?_
    rw [polarMap_val, exp_zero, mul_one]; rfl
  unfold retract
  refine Units.ext ?_
  simp only [e, Homeomorph.symm_apply_apply, polarMap_val, smul_zero]

/-- The unitary group is a deformation retract of the general linear group. -/
def Retract (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Prop :=
  ∃ r : ℝ × (M 𝕜 n)ˣ → (M 𝕜 n)ˣ, Continuous r ∧ (∀ g, r (0, g) = g) ∧
    (∀ g, r (1, g) ∈ Set.range (toGL : U 𝕜 n → (M 𝕜 n)ˣ)) ∧ ∀ s (u : U 𝕜 n), r (s, toGL u) = toGL u

theorem retraction (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Retract 𝕜 n :=
  ⟨retract, retract_cont, retract_zero, fun g => ⟨_, (retract_one g).symm⟩, retract_unitary⟩

lemma toGL_cont : Continuous (toGL : U 𝕜 n → (M 𝕜 n)ˣ) := unit_cont continuous_subtypeVal

/-- Every invertible matrix is joined to its unitary factor. -/
lemma to_unitary (g : (M 𝕜 n)ˣ) : Joined g (toGL ((polarMap 𝕜 n).symm g).1) := by
  have j := (PathConnectedSpace.joined (0 : ℝ) 1).map
    (retract_cont.comp (continuous_id.prodMk (continuous_const (y := g))))
  change Joined (retract (0, g)) (retract (1, g)) at j
  rwa [retract_zero, retract_one] at j

/-- Step 4: a unitary matrix is joined to the identity, since all its angles can go to `0`. -/
lemma unitary_joined (u : U ℂ n) : Joined u 1 := by
  obtain ⟨g, z, rfl⟩ := Torus.diagonalise u
  let p : ℝ → U ℂ n := fun s => g * Torus.dia (fun i => Circle.exp (s * Complex.arg (z i))) * g⁻¹
  have c : Continuous p := by
    refine (continuous_const.mul (Torus.dia_cont.comp (continuous_pi fun i => ?_))).mul
      continuous_const
    exact Circle.exp.continuous.comp (continuous_id.mul continuous_const)
  have p1 : p 1 = g * Torus.dia z * g⁻¹ := by
    simp only [p, one_mul, Circle.exp_arg]
  have p0 : p 0 = 1 := by
    simp only [p, zero_mul, Circle.exp_zero]
    have : Torus.dia (fun _ : Fin n => (1 : Circle)) = 1 := map_one Torus.dia
    rw [this, mul_one, mul_inv_cancel]
  rw [← p1, ← p0]
  exact (PathConnectedSpace.joined (1 : ℝ) 0).map c

/-- Step 4: `GL_n(ℂ)` is path-connected. -/
theorem complex_connected (n : ℕ) : PathConnectedSpace (M ℂ n)ˣ := by
  have one (g : (M ℂ n)ˣ) : Joined g 1 := by
    have := (unitary_joined ((polarMap ℂ n).symm g).1).map toGL_cont
    rw [map_one] at this
    exact (to_unitary g).trans this
  exact ⟨⟨1⟩, fun g h => (one g).trans (one h).symm⟩

/-- Step 4: `GL_n(ℝ)` has exactly two path components for `n ≥ 1`. -/
theorem real_components (hn : 0 < n) : Nat.card (ZerothHomotopy (M ℝ n)ˣ) = 2 := by
  let e : Rotations.E n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let ρ : U ℝ n := Rotations.refl he
  have dρ : ρ.val.det = -1 := Rotations.refl_det he
  have part (u : U ℝ n) : ((polarMap ℝ n).symm (toGL u)).1 = u := by
    have h : toGL u = polarMap ℝ n (u, ⟨0, isHermitian_zero⟩) := by
      refine Units.ext ?_
      rw [polarMap_val, exp_zero, mul_one]; rfl
    rw [h, Homeomorph.symm_apply_apply]
  have o : (1 : U ℝ n).val.det = 1 := det_one
  refine Nat.card_eq_two_iff.mpr
    ⟨Quotient.mk _ (toGL 1), Quotient.mk _ (toGL ρ), fun h => ?_, Set.eq_univ_of_forall ?_⟩
  · have j : Joined (toGL (1 : U ℝ n)) (toGL ρ) := Quotient.exact h
    have j := j.map (continuous_fst.comp (polarMap ℝ n).symm.continuous)
    simp only [Function.comp_apply, part] at j
    have d := Rotations.det_joined j
    rw [o, dρ] at d; norm_num at d
  · intro x
    induction x using Quotient.inductionOn with
    | h g =>
      have key (u : U ℝ n) (d : ((polarMap ℝ n).symm g).1.val.det = u.val.det) :
          Joined g (toGL u) :=
        (to_unitary g).trans (((Rotations.joined_iff _ _).mpr d).map toGL_cont)
      rcases Rotations.det_pm ((polarMap ℝ n).symm g).1 with d | d
      · exact .inl (Quotient.sound (key 1 (d.trans o.symm)))
      · exact .inr (Quotient.sound (key ρ (d.trans dρ.symm)))

/-- grp.lie.polar.proof. The polar map is a homeomorphism over the complex and over the real
numbers, the unitary group is a deformation retract, and the path components are as stated. -/
theorem polar (n : ℕ) :
    (∃ Φ : U ℂ n × Herm ℂ n ≃ₜ (M ℂ n)ˣ, ∀ u H, (Φ (u, H)).val = u.val * exp H.val) ∧
    (∃ Φ : U ℝ n × Herm ℝ n ≃ₜ (M ℝ n)ˣ, ∀ u H, (Φ (u, H)).val = u.val * exp H.val) ∧
    Retract ℂ n ∧ Retract ℝ n ∧ PathConnectedSpace (M ℂ n)ˣ ∧
    (0 < n → Nat.card (ZerothHomotopy (M ℝ n)ˣ) = 2) :=
  ⟨⟨polarMap ℂ n, polarMap_val⟩, ⟨polarMap ℝ n, polarMap_val⟩, retraction ℂ n, retraction ℝ n,
    complex_connected n, real_components⟩

end Arche.Lessons.LieGroups.Polar
