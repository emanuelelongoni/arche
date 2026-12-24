import Arche.Lessons.Fibrations.Frames

/-! Step 1 of top.fibrations.rotation-groups.proof, continued: the Gram–Schmidt process gives
local sections of the map `A ↦ A e₁`. -/

namespace Arche.Lessons.Fibrations.FirstColumn
open Set Topology Shared Matrix InnerProductSpace Frames
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The Gram–Schmidt process depends continuously on linearly independent vectors. -/
lemma process_continuous {Y : Type*} [TopologicalSpace Y] {m : ℕ} {v : Y → Fin m → E 𝕜 m}
    (cv : ∀ j, Continuous fun y => v y j) (h : ∀ y, LinearIndependent 𝕜 (v y)) (j : Fin m) :
    Continuous fun y => gramSchmidtNormed 𝕜 (v y) j := by
  have key (j : Fin m) : Continuous fun y => gramSchmidt 𝕜 (v y) j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      simp only [gramSchmidt_def 𝕜 _ j, Submodule.starProjection_singleton]
      refine (cv j).sub (continuous_finsetSum _ fun i hi => ?_)
      have ci := ih i (Finset.mem_Iio.1 hi)
      refine Continuous.smul (Continuous.div₀ (ci.inner (𝕜 := 𝕜) (cv j))
        (RCLike.continuous_ofReal.comp (ci.norm.pow 2)) fun y => ?_) ci
      simpa using gramSchmidt_ne_zero i (h y)
  unfold gramSchmidtNormed
  refine Continuous.smul (f := fun y => ((‖gramSchmidt 𝕜 (v y) j‖ : 𝕜))⁻¹)
    (Continuous.inv₀ (RCLike.continuous_ofReal.comp (key j).norm) fun y => ?_) (key j)
  · simpa using gramSchmidt_ne_zero j (h y)

/-- The vectors `x, A₀e₂, …, A₀eₙ`. -/
def vecs (A₀ : G 𝕜 (n + 1)) (x : E 𝕜 (n + 1)) : Fin (n + 1) → E 𝕜 (n + 1) :=
  Fin.cons x fun j => col A₀.1 j.succ

/-- The points `x` for which these vectors are linearly independent. -/
def near (A₀ : G 𝕜 (n + 1)) : Set (Sph 𝕜 (n + 1)) := {x | (mat (vecs A₀ x)).det ≠ 0}

lemma vecs_continuous (A₀ : G 𝕜 (n + 1)) (j) :
    Continuous fun x : Sph 𝕜 (n + 1) => vecs A₀ x j := by
  cases j using Fin.cases
  · exact continuous_subtypeVal
  · exact continuous_const

lemma mat_continuous {Y : Type*} [TopologicalSpace Y] {m : ℕ} {v : Y → Fin m → E 𝕜 m}
    (cv : ∀ j, Continuous fun y => v y j) : Continuous fun y => mat (v y) :=
  continuous_matrix fun i j => (PiLp.continuous_apply 2 _ i).comp (cv j)

lemma near_open (A₀ : G 𝕜 (n + 1)) : IsOpen (near A₀) :=
  isOpen_ne.preimage (mat_continuous (vecs_continuous A₀)).matrix_det

lemma vecs_first (A₀ : G 𝕜 (n + 1)) : mat (vecs A₀ (first A₀)) = A₀.1 := by
  ext i j
  cases j using Fin.cases <;> rfl

lemma mem_near (A₀ : G 𝕜 (n + 1)) : first A₀ ∈ near A₀ := by
  change (mat (vecs A₀ (first A₀))).det ≠ 0
  rw [vecs_first, (mem_specialUnitaryGroup_iff.1 A₀.2).2]
  exact one_ne_zero

lemma independent {m : ℕ} {v : Fin m → E 𝕜 m} (h : (mat v).det ≠ 0) : LinearIndependent 𝕜 v := by
  have h1 : LinearIndependent 𝕜 (mat v).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero h
  exact h1.map' (WithLp.linearEquiv 2 𝕜 (Fin m → 𝕜)).symm.toLinearMap (LinearEquiv.ker _)

/-- The orthonormal frame that the Gram–Schmidt process gives. -/
def raw (A₀ : G 𝕜 (n + 1)) (x : E 𝕜 (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  mat fun j => gramSchmidtNormed 𝕜 (vecs A₀ x) j

lemma raw_unitary (A₀ : G 𝕜 (n + 1)) (x : near A₀) :
    raw A₀ x ∈ unitaryGroup (Fin (n + 1)) 𝕜 :=
  mat_unitary (gramSchmidtNormed_orthonormal (independent x.2))

/-- The numbers by which the columns are multiplied: the last one is divided by the determinant. -/
def scale (d : 𝕜) : Fin (n + 1) → 𝕜 := Function.update 1 (Fin.last n) d⁻¹

lemma scale_mem {d : 𝕜} (h : ‖d‖ = 1) : diagonal (scale (n := n) d) ∈ unitaryGroup (Fin (n + 1)) 𝕜 := by
  have h0 : d ≠ 0 := fun h' => by simp [h'] at h
  have h1 (j) : ‖scale (n := n) d j‖ = 1 := by
    by_cases hj : j = Fin.last n
    · subst hj; simp [scale, h]
    · simp [scale, hj]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext j
  rw [Pi.star_apply, RCLike.star_def, RCLike.mul_conj, h1]
  simp

lemma scale_det (d : 𝕜) : (diagonal (scale (n := n) d)).det = d⁻¹ := by
  rw [det_diagonal, scale, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

/-- Divide the last column of a unitary matrix by the determinant. -/
def special {M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hu : M ∈ unitaryGroup (Fin (n + 1)) 𝕜) :
    G 𝕜 (n + 1) :=
  ⟨M * diagonal (scale M.det), by
    have hd : ‖M.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hu)
    have h0 : M.det ≠ 0 := fun h => by simp [h] at hd
    refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem hu (scale_mem hd), ?_⟩
    rw [det_mul, scale_det, mul_inv_cancel₀ h0]⟩

/-- This does not change the first column, if there are at least two columns. -/
lemma first_special (hn : 1 ≤ n) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hu : M ∈ unitaryGroup (Fin (n + 1)) 𝕜) (i) :
    (first (special hu) : E 𝕜 (n + 1)) i = M i 0 := by
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  rw [first_apply]
  change (M * diagonal (scale M.det) : Matrix _ _ 𝕜) i 0 = _
  rw [mul_diagonal, scale, Function.update_of_ne h0, Pi.one_apply, mul_one]

/-- Each point of the sphere is a first column. -/
lemma first_surjective (hn : 1 ≤ n) (b : Sph 𝕜 (n + 1)) : ∃ A : G 𝕜 (n + 1), first A = b := by
  obtain ⟨v, hv⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := 𝕜)
    (ι := Fin (n + 1)) (E := E 𝕜 (n + 1)) (by simp) (v := fun _ => (b : E 𝕜 (n + 1))) (s := {0}) (by
      constructor
      · exact fun _ => mem_sphere_zero_iff_norm.1 b.2
      · exact fun i j h => (h (Subsingleton.elim _ _)).elim)
  refine ⟨special (mat_unitary v.orthonormal), Subtype.ext (PiLp.ext fun i => ?_)⟩
  rw [first_special hn]
  exact congrArg (fun x : E 𝕜 (n + 1) => x i) (hv 0 rfl)

/-- The section `s` over the set `near A₀`. -/
def sect (A₀ : G 𝕜 (n + 1)) (x : near A₀) : G 𝕜 (n + 1) := special (raw_unitary A₀ x)

instance {m : ℕ} : ContinuousInv (G 𝕜 m) where
  continuous_inv := continuous_subtypeVal.star.subtype_mk _

lemma sect_continuous (A₀ : G 𝕜 (n + 1)) : Continuous (sect A₀) := by
  have c : Continuous fun x : near A₀ => raw A₀ x :=
    mat_continuous fun j => process_continuous
      (v := fun x : near A₀ => vecs A₀ ((x : Sph 𝕜 (n + 1)) : E 𝕜 (n + 1)))
      (fun j => (vecs_continuous A₀ j).comp continuous_subtypeVal) (fun x => independent x.2) j
  refine Continuous.subtype_mk (c.mul (Continuous.matrix_diagonal ?_)) _
  refine continuous_const.update _ (c.matrix_det.inv₀ fun x h => ?_)
  have hd : ‖(raw A₀ x).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary (raw_unitary A₀ x))
  simp [h] at hd

/-- The first column of `s(x)` is `x`, if there are at least two columns. -/
lemma first_sect (hn : 1 ≤ n) (A₀ : G 𝕜 (n + 1)) (x : near A₀) : first (sect A₀ x) = x := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [sect, first_special hn]
  have g : gramSchmidtNormed 𝕜 (vecs A₀ x) 0 = x := by
    have : gramSchmidt 𝕜 (vecs A₀ x) 0 = x := by
      rw [gramSchmidt_def]
      have : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext i; simp
      rw [this, Finset.sum_empty, sub_zero]
      rfl
    rw [gramSchmidtNormed, this, mem_sphere_zero_iff_norm.1 x.1.2]
    simp
  exact congrArg (fun v : E 𝕜 (n + 1) => v i) g

lemma first_eq_iff {A B : G 𝕜 (n + 1)} : first A = first B ↔ first (A⁻¹ * B) = first 1 := by
  have act (C D : G 𝕜 (n + 1)) (h : first C = first D) (A : G 𝕜 (n + 1)) :
      first (A * C) = first (A * D) := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [first_mul, first_mul, h]
  constructor
  · intro h
    rw [act B A h.symm, inv_mul_cancel]
  · intro h
    have := act _ _ h A
    rwa [mul_inv_cancel_left, mul_one, eq_comm] at this

/-- top.fibrations.rotation-groups.proof, Step 1. For `n + 1 ≥ 2` the map `A ↦ A e₁` from
`SO(n+1)` or `SU(n+1)` to the sphere is locally trivial with the fibre `SO(n)` or `SU(n)`. The
homeomorphism is `(x, B) ↦ s(x) B`. -/
theorem locallyTrivial (hn : 1 ≤ n) : LocallyTrivial (G 𝕜 n) (first : G 𝕜 (n + 1) → _) where
  continuous := first_continuous
  chart b := by
    obtain ⟨A₀, rfl⟩ := first_surjective hn b
    let q : ↥(first ⁻¹' near A₀) → G 𝕜 (n + 1) := fun A => (sect A₀ ⟨first A.1, A.2⟩)⁻¹ * A.1
    have hq (A) : first (q A) = first 1 := first_eq_iff.1 (first_sect hn A₀ _)
    have cq : Continuous q :=
      ((sect_continuous A₀).comp ((first_continuous.comp continuous_subtypeVal).subtype_mk _)).inv.mul
        continuous_subtypeVal
    have hm (x : near A₀) (B : G 𝕜 n) : first (sect A₀ x * emb B) = x := by
      rw [← first_sect hn A₀ x, eq_comm, first_eq_iff, inv_mul_cancel_left, first_emb]
    have mem (z : near A₀ × G 𝕜 n) : sect A₀ z.1 * emb z.2 ∈ first ⁻¹' near A₀ := by
      rw [mem_preimage, hm]
      exact z.1.2
    let h : ↥(first ⁻¹' near A₀) ≃ₜ near A₀ × G 𝕜 n :=
      { toFun := fun A => (⟨first A.1, A.2⟩, stab.symm ⟨q A, hq A⟩)
        invFun := fun z => ⟨sect A₀ z.1 * emb z.2, mem z⟩
        left_inv := fun A => Subtype.ext (by
          have := congrArg Subtype.val (stab.apply_symm_apply ⟨q A, hq A⟩)
          change _ * emb (stab.symm _) = _
          change emb (stab.symm _) = q A at this
          rw [this, mul_inv_cancel_left])
        right_inv := fun z => by
          have e : (⟨first (sect A₀ z.1 * emb z.2), mem z⟩ : near A₀) = z.1 :=
            Subtype.ext (hm _ _)
          refine Prod.ext e ?_
          refine stab.injective ((stab.apply_symm_apply _).trans (Subtype.ext ?_))
          change (sect A₀ _)⁻¹ * (sect A₀ z.1 * emb z.2) = emb z.2
          rw [e, inv_mul_cancel_left]
        continuous_toFun := ((first_continuous.comp continuous_subtypeVal).subtype_mk _).prodMk
          (stab.symm.continuous.comp (cq.subtype_mk _))
        continuous_invFun := Continuous.subtype_mk
          (f := fun z : near A₀ × G 𝕜 n => sect A₀ z.1 * emb z.2)
          (((sect_continuous A₀).comp continuous_fst).mul (emb_continuous.comp continuous_snd)) mem }
    exact ⟨near A₀, near_open A₀, mem_near A₀, h, fun _ => rfl⟩

end
end Arche.Lessons.Fibrations.FirstColumn
