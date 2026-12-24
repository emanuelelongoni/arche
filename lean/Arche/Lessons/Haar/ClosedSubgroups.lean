import Mathlib
noncomputable section
namespace Arche.Lessons.Haar.ClosedSubgroups
open NormedSpace Filter Set
open scoped Topology
variable {A : Type} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℚ A]
def ex (x : A) : Aˣ := (isUnit_exp x).unit
@[simp] lemma val (x : A) : (ex x).val = exp x := rfl
@[simp] lemma ex0 : ex (0 : A) = 1 := Units.ext (by simp)

lemma neg (x : A) : ex (-x) = (ex x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, val, val, ← exp_add_of_commute (Commute.refl x).neg_left]
  simp

lemma multiple (x : A) (m : ℤ) : ex (m • x) = ex x ^ m := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast]
    apply Units.ext
    rw [val, exp_nsmul, Units.val_pow_eq_pow_val, val]
  | negSucc n =>
    rw [Int.negSucc_eq, neg_smul, neg, zpow_neg, ← Nat.cast_succ, natCast_zsmul, zpow_natCast]
    congr 1
    apply Units.ext
    rw [val, exp_nsmul, Units.val_pow_eq_pow_val, val]

variable [NormedAlgebra ℝ A]
def directions (G : Subgroup Aˣ) := {X : A | ∀ t : ℝ, ex (t • X) ∈ G}
variable (G : Subgroup Aˣ) (cl : IsClosed (G : Set Aˣ))
include cl

/-- top.haar.closed-subgroups.proof, step 1 with arbitrary rescalings. -/
theorem limit {ι : Type} {l : Filter ι} [l.NeBot] {z : ι → A} {r : ι → ℝ} {X : A}
    (hz : Tendsto z l (𝓝 0)) (hr : Tendsto (fun i => r i • z i) l (𝓝 X))
    (hg : ∀ᶠ i in l, ex (z i) ∈ G) : X ∈ directions G := by
  intro t
  let m := fun i => ⌊t * r i⌋
  have err : Tendsto (fun i => Int.fract (t*r i) • z i) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hz.norm : Tendsto (fun i => ‖z i‖) l (𝓝 0))
    filter_upwards with i
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  have ht : Tendsto (fun i => m i • z i) l (𝓝 (t • X)) := by
    have e := (hr.const_smul t).sub err
    rw [sub_zero] at e
    refine e.congr' (Eventually.of_forall fun i => ?_)
    change t • (r i • z i) - (t*r i - (m i : ℝ)) • z i = m i • z i
    rw [smul_smul, sub_smul, sub_sub_cancel, Int.cast_smul_eq_zsmul]
  have ce : Continuous (ex : A → Aˣ) :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr exp_continuous
  apply cl.mem_of_tendsto ((ce.tendsto _).comp ht)
  filter_upwards [hg] with i hi
  exact show ex (m i • z i) ∈ G by rw [multiple]; exact G.zpow_mem hi _

omit cl [NormedAlgebra ℚ A] in
private lemma curve (X : A) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  have h : HasFDerivAt exp (1 : A →L[ℝ] A) ((0 : ℝ) • X) := by
    rw [zero_smul]; exact hasStrictFDerivAt_exp_zero.hasFDerivAt
  simpa [Function.comp_def] using h.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const X)

private lemma add {X Y : A} (hx : X ∈ directions G) (hy : Y ∈ directions G) :
    X+Y ∈ directions G := by
  let f := fun t : ℝ => exp (t • X) * exp (t • Y)
  have f0 : f 0 = exp (0 : A) := by simp [f]
  have df : HasDerivAt f (X+Y) 0 := by simpa [f, Pi.mul_def] using (curve X).mul (curve Y)
  let e := ContinuousLinearEquiv.refl ℝ A
  have d : HasStrictFDerivAt exp (e : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let log := d.localInverse exp e 0
  have dl : HasFDerivAt log (e.symm : A →L[ℝ] A) (f 0) := by
    rw [f0]; exact d.to_localInverse.hasFDerivAt
  have dz : HasDerivAt (log ∘ f) (X+Y) 0 := dl.comp_hasDerivAt 0 df
  have z0 : (log ∘ f) 0 = 0 := by rw [Function.comp_apply, f0]; exact d.localInverse_apply_image
  have hz := dz.continuousAt.tendsto
  rw [z0] at hz
  have slope := dz.tendsto_slope_zero
  simp only [z0, zero_add, sub_zero] at slope
  apply limit G cl (hz.mono_left nhdsWithin_le_nhds) slope
  have ft := df.continuousAt.tendsto
  rw [f0] at ft
  filter_upwards [(ft.mono_left nhdsWithin_le_nhds).eventually d.eventually_right_inverse] with t ht
  have eq : ex ((log ∘ f) t) = ex (t • X) * ex (t • Y) := Units.ext ht
  rw [eq]
  exact G.mul_mem (hx t) (hy t)

def tangent (h : IsClosed (G : Set Aˣ)) : Submodule ℝ A where
  carrier := directions G
  zero_mem' := fun t => by simp
  add_mem' := add G h
  smul_mem' := fun r X hx t => by rw [smul_smul]; exact hx _

variable [FiniteDimensional ℝ A]

/-- top.haar.closed-subgroups.proof, step 2. Differentiate conjugation. -/
theorem bracket {X Y : A} (hx : X ∈ tangent G cl) (hy : Y ∈ tangent G cl) :
    X*Y-Y*X ∈ tangent G cl := by
  let f := fun t : ℝ => exp (t • X) * Y * exp (t • (-X))
  have mem (t : ℝ) : f t ∈ tangent G cl := by
    intro s
    let g := ex (t • X)
    have eq : ex (s • f t) = g * ex (s • Y) * g⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, ← neg, val, val, val]
      unfold f
      rw [smul_neg, ← smul_mul_assoc, ← mul_smul_comm]
      simpa only [← neg, val] using exp_units_conj (ex (t • X)) (s • Y)
    rw [eq]
    exact G.mul_mem (G.mul_mem (hx t) (hy s)) (G.inv_mem (hx t))
  have df : HasDerivAt f (X*Y-Y*X) 0 := by
    simpa [f, Pi.mul_def, sub_eq_add_neg] using ((curve X).mul_const Y).mul (curve (-X))
  apply (tangent G cl).isClosed_of_finiteDimensional.mem_of_tendsto df.tendsto_slope_zero
  exact Eventually.of_forall fun t => (tangent G cl).smul_mem _ ((tangent G cl).sub_mem (mem _) (mem _))


private lemma isolated {H : Submodule ℝ A} (hc : IsCompl (tangent G cl) H) :
    ∀ᶠ y in 𝓝 (0 : A), y ∈ H → ex y ∈ G → y = 0 := by
  by_contra hf
  obtain ⟨z,hz,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  push Not at h
  let u := fun n => ‖z n‖⁻¹ • z n
  have := FiniteDimensional.proper ℝ A
  have sphere (n) : u n ∈ Metric.sphere (0 : A) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [u, norm_smul, (h n).2.2]
  obtain ⟨y,hy,φ,inc,ht⟩ := (isCompact_sphere (0 : A) 1).tendsto_subseq sphere
  have yh : y ∈ H := H.isClosed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun n => H.smul_mem _ (h (φ n)).1)
  have yg : y ∈ tangent G cl := limit G cl (r := fun n => ‖z (φ n)‖⁻¹)
    (hz.comp inc.tendsto_atTop) ht (Eventually.of_forall fun n => (h (φ n)).2.1)
  have zero := (Submodule.disjoint_def.mp hc.disjoint) y yg yh
  simp [zero] at hy


/-- top.haar.closed-subgroups.proof, step 3. The relatively open domain
is the intersection of D with the tangent subspace. -/
theorem chart :
    ∃ (D : Set A) (W : Set Aˣ) (L : Aˣ → A),
      IsOpen D ∧ 0 ∈ D ∧ IsOpen W ∧ 1 ∈ W ∧
      BijOn ex (D ∩ directions G) (W ∩ (G : Set Aˣ)) ∧
      ContinuousOn L W ∧ LeftInvOn L ex (D ∩ directions G) ∧
      RightInvOn L ex (W ∩ (G : Set Aˣ)) := by
  let S := tangent G cl
  obtain ⟨H,h⟩ := S.exists_isCompl
  let P := (S.projection H h).toContinuousLinearMap
  let Q := (H.projection S h.symm).toContinuousLinearMap
  have split (z : A) : P z + Q z = z := Submodule.projection_add_projection_eq_self h z
  let F := fun z => exp (P z) * exp (Q z)
  let idA := ContinuousLinearEquiv.refl ℝ A
  have deriv (R : A →L[ℝ] A) : HasStrictFDerivAt (exp ∘ R) R 0 := by
    have d : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (R 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    exact d.comp 0 R.hasStrictFDerivAt
  have df : HasStrictFDerivAt F (idA : A →L[ℝ] A) 0 := by
    have d := (deriv P).mul' (deriv Q)
    have e : Q + P = (idA : A →L[ℝ] A) := by
      ext z
      exact (add_comm _ _).trans (split z)
    simpa [Function.comp_def, Pi.mul_def, F, e] using d
  let B := df.toOpenPartialHomeomorph F
  have b0 : (0 : A) ∈ B.source := df.mem_toOpenPartialHomeomorph_source
  have qt : Tendsto Q (𝓝 0) (𝓝 0) := by simpa using Q.continuous.tendsto 0
  have localQ := qt.eventually (isolated G cl h)
  obtain ⟨D,hd,od,d0⟩ := mem_nhds_iff.mp
    (inter_mem (B.open_source.mem_nhds b0) localQ)
  have ds : D ⊆ B.source := fun _ hz => (hd hz).1
  let W := (Units.val : Aˣ → A) ⁻¹' (B '' D)
  let L := fun g : Aˣ => B.symm g.val
  have agrees (z : A) (hz : z ∈ directions G) : B z = (ex z).val := by
    have p : P z = z := Submodule.projection_apply_of_mem_left h hz
    have q : Q z = 0 := Submodule.projection_apply_of_mem_right h.symm hz
    change F z = exp z
    simp [F,p,q]
  have maps : MapsTo ex (D ∩ directions G) (W ∩ (G : Set Aˣ)) := by
    rintro z ⟨hz,hg⟩
    exact ⟨⟨z,hz,agrees z hg⟩, by simpa using hg 1⟩
  have left : LeftInvOn L ex (D ∩ directions G) := by
    rintro z ⟨hz,hg⟩
    unfold L
    rw [← agrees z hg, B.left_inv (ds hz)]
  have onto : SurjOn ex (D ∩ directions G) (W ∩ (G : Set Aˣ)) := by
    rintro g ⟨⟨z,hz,eq⟩,hg⟩
    have pm : P z ∈ S := Submodule.projection_apply_mem h z
    have qm : Q z ∈ H := Submodule.projection_apply_mem h.symm z
    have pg : ex (P z) ∈ G := by simpa using pm 1
    have mul : ex (P z) * ex (Q z) = g := Units.ext eq
    have qg : ex (Q z) ∈ G := by
      simpa using G.mul_mem (G.inv_mem pg) (show ex (P z) * ex (Q z) ∈ G by rwa [mul])
    have zero : Q z = 0 := (hd hz).2 qm qg
    have p := split z
    rw [zero, add_zero] at p
    rw [p] at pm
    exact ⟨z,⟨hz,pm⟩,Units.ext ((agrees z pm).symm.trans eq)⟩
  refine ⟨D,W,L,od,d0,(B.isOpen_image_of_subset_source od ds).preimage
    Units.continuous_val, ?_, ⟨maps,left.injOn,onto⟩, ?_, left, ?_⟩
  · exact ⟨0,d0,by change F 0 = 1; simp [F]⟩
  · apply B.continuousOn_symm.comp Units.continuous_val.continuousOn
    rintro g ⟨z,hz,eq⟩
    rw [← eq]
    exact B.map_source (ds hz)
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := onto hg
    exact congrArg ex (left hz)

omit cl in
open scoped Matrix.Norms.Operator in
/-- top.haar.closed-subgroups.proof, both parts for real matrices. -/
theorem matrices {n : ℕ} (K : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (closed : IsClosed (K : Set (Matrix (Fin n) (Fin n) ℝ)ˣ)) :
    ∃ S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
      (S : Set _) = directions K ∧
      (∀ X ∈ S, ∀ Y ∈ S, X*Y-Y*X ∈ S) ∧
      ∃ (D : Set (Matrix (Fin n) (Fin n) ℝ)) (W : Set (Matrix (Fin n) (Fin n) ℝ)ˣ)
        (L : (Matrix (Fin n) (Fin n) ℝ)ˣ → Matrix (Fin n) (Fin n) ℝ),
        IsOpen D ∧ 0 ∈ D ∧ IsOpen W ∧ 1 ∈ W ∧
        BijOn ex (D ∩ (S : Set _)) (W ∩ (K : Set _)) ∧
        ContinuousOn L W ∧ LeftInvOn L ex (D ∩ (S : Set _)) ∧
        RightInvOn L ex (W ∩ (K : Set _)) :=
  ⟨tangent K closed, rfl, fun _ hx _ hy => bracket K closed hx hy, chart K closed⟩

end Arche.Lessons.Haar.ClosedSubgroups
