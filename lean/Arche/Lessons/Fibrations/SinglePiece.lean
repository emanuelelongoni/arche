import Arche.Lessons.Fibrations.SplitPieces
import Arche.Lessons.LieGroups.Polar

/-! Step 2 of top.fibrations.pi-n.proof, second part: a single linear piece can be moved to the
standard piece or to the standard piece with the first coordinate reversed. -/

namespace Arche.Lessons.Fibrations.SinglePiece
open Set Topology Shared Boundary Normalise AffineApproximation Pieces LinearPieces SplitPieces
open Matrix LieGroups
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ} {ι : Type*} {e : Std n} (J : Frame e)

/-- The linear map of a matrix. -/
def act : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] V n) where
  toFun M := ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] V n).comp
    (LinearMap.toContinuousLinearMap M.mulVecLin)
  map_add' M N := by
    ext v i
    simp
  map_smul' c M := by
    ext v i
    simp

lemma act_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    act M v = WithLp.toLp 2 (M *ᵥ v) := rfl

lemma act_injective {M : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit M) : Function.Injective (act M) :=
  (WithLp.toLp_injective 2).comp (mulVec_injective_of_isUnit h)

lemma act_surjective {B : (Fin n → ℝ) →L[ℝ] V n} (h : Function.Injective B) :
    ∃ M : (Matrix (Fin n) (Fin n) ℝ)ˣ, act M.val = B := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ B
  have hL : Function.Injective L := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective.comp h
  have hM : (LinearMap.toMatrix' L).mulVecLin = L := LinearMap.mulVecLin_toMatrix' L
  have hu : IsUnit (LinearMap.toMatrix' L) := by
    rw [← mulVec_injective_iff_isUnit]
    exact fun v w hvw => hL (by rw [← hM]; exact hvw)
  refine ⟨hu.unit, ContinuousLinearMap.ext fun v => ?_⟩
  exact congrArg (WithLp.toLp 2) (LinearMap.congr_fun hM v)

/-- A single piece can be moved along a path of invertible linear maps and a path of centres. -/
lemma path {i : ι} {B : I → (Fin n → ℝ) →L[ℝ] V n} {p : I → Fin n → ℝ} (cB : Continuous B)
    (cp : Continuous p) (hB : ∀ t, Function.Injective (B t)) (hp : ∀ t k, p t k ∈ Ioo (0 : ℝ) 1)
    (h₀ : Ok {i} fun _ => piece (B 0) (p 0)) (h₁ : Ok {i} fun _ => piece (B 1) (p 1)) :
    cl (loop J h₀) = cl (loop J h₁) := by
  let b : ι → I × (Fin n → I) → V n := fun _ z => piece (B z.1) (p z.1) z.2
  have cb (j) : Continuous (b j) := by
    unfold b piece
    fun_prop
  obtain ⟨c, hc, far⟩ := large {i} cb (fun _ => {z | z.2 ∈ Cube.boundary (Fin n)})
    (fun _ => (isClosed_boundary _).preimage continuous_snd)
    (fun y i hi j hj _ _ => (Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm)
    (by
      rintro j - ⟨t, x⟩ ⟨k, hk⟩ (h0 : B t (real x - p t) = 0)
      have h1 : (x k : ℝ) - p t k = 0 := congrFun (hB t (h0.trans (map_zero _).symm)) k
      have h2 := hp t k
      rcases hk with hk | hk
      · rw [show x k = 0 from hk, Icc.coe_zero] at h1
        linarith [h2.1]
      · rw [show x k = 1 from hk, Icc.coe_one] at h1
        linarith [h2.2])
  obtain ⟨alone, off⟩ := far c le_rfl
  have ok (t : I) : Ok {i} fun j x => c • b j (t, x) :=
    ⟨fun j => ((cb j).comp (Continuous.prodMk_right t)).const_smul c, fun x => alone (t, x),
      fun x hx j hj => off j hj (t, x) hx⟩
  rw [scale_cl J h₀ hc, scale_cl J h₁ hc]
  exact move J (fun j => (cb j).const_smul c) ok

/-- The standard piece in the middle of the cube. -/
def mid : Fin n → ℝ := fun _ => 1 / 2

lemma mid_mem (k : Fin n) : mid k ∈ Ioo (0 : ℝ) 1 := by
  norm_num [mid]

/-- A ball inside of the cube, as a piece. -/
lemma ballOk {i : ι} {M : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {r : ℝ}
    (h : ∀ x ∈ Cube.boundary (Fin n), r ≤ ‖act M (real x - p)‖) (hr : 0 < r) :
    Ok {i} fun _ => piece (r⁻¹ • act M) p := by
  refine ⟨fun _ => piece_continuous _ _, fun x j hj k hk _ _ =>
    (Finset.mem_singleton.1 hj).trans (Finset.mem_singleton.1 hk).symm, fun x hx j _ => ?_⟩
  change 1 ≤ ‖r⁻¹ • act M (real x - p)‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← div_eq_inv_mul, one_le_div hr]
  exact h x hx

/-- The reflection of the first coordinate. -/
def flip (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal fun k => if k = 0 then -1 else 1

lemma flip_mem : flip n ∈ unitaryGroup (Fin (n + 1)) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, flip, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

lemma flip_det : (flip n).det = -1 := by
  rw [flip, det_diagonal, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]

lemma far_border {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : ∀ v k, |(M *ᵥ v) k| = |v k|) (x : Fin (n + 1) → I) (hx : x ∈ Cube.boundary (Fin (n + 1))) :
    1 / 2 ≤ ‖act M (real x - mid)‖ := by
  obtain ⟨k, hk⟩ := hx
  refine le_trans ?_ (PiLp.norm_apply_le (act M (real x - mid)) k)
  change 1 / 2 ≤ |(M *ᵥ (real x - mid)) k|
  rw [hM]
  change 1 / 2 ≤ |(x k : ℝ) - 1 / 2|
  rcases hk with hk | hk <;> rw [hk] <;> norm_num [abs_of_pos, abs_of_neg]

lemma flip_mulVec (v : Fin (n + 1) → ℝ) (k) : (flip n *ᵥ v) k = if k = 0 then -v k else v k := by
  rw [flip, mulVec_diagonal]
  split_ifs <;> ring

lemma stdOk {i : ι} : Ok {i} fun _ => piece ((1 / 2 : ℝ)⁻¹ • act (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) mid :=
  ballOk (far_border fun v k => by rw [one_mulVec]) (by norm_num)

lemma flipOk {i : ι} : Ok {i} fun _ => piece ((1 / 2 : ℝ)⁻¹ • act (flip n)) mid :=
  ballOk (far_border fun v k => by rw [flip_mulVec]; split_ifs <;> simp) (by norm_num)

/-- The standard piece with the first coordinate reversed gives the inverse. -/
lemma flip_cl {e : Std (n + 1)} (J : Frame e) (i : ι) :
    cl (loop J (flipOk (i := i))) = (cl (loop J (stdOk (i := i))))⁻¹ := by
  refine Eq.trans (congrArg cl (GenLoop.ext _ _ fun x => ?_))
    (HomotopyGroup.inv_spec (i := (0 : Fin (n + 1)))).symm
  refine congrArg (dir J) (congrArg (vec {i}) (funext fun _ => ?_))
  refine congrArg (fun v : V (n + 1) => (1 / 2 : ℝ)⁻¹ • v)
    (congrArg (WithLp.toLp 2) (funext fun k => ?_))
  change (flip n *ᵥ (real x - mid)) k =
    ((1 : Matrix _ _ ℝ) *ᵥ (real (fun j => if j = 0 then σ (x 0) else x j) - mid)) k
  rw [flip_mulVec, one_mulVec]
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, Pi.sub_apply, real, mid, unitInterval.coe_symm_eq]
    ring
  · simp [hk, real, mid]

/-- A single piece gives the class of the standard piece or its inverse, according to the sign of
the determinant. -/
theorem single {e : Std (n + 1)} (J : Frame e) {i : ι} {B : (Fin (n + 1) → ℝ) →L[ℝ] V (n + 1)}
    {p : Fin (n + 1) → ℝ} (hB : Function.Injective B) (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1)
    (h : Ok {i} fun _ => piece B p) :
    cl (loop J h) = cl (loop J (stdOk (i := i))) ∨
      cl (loop J h) = (cl (loop J (stdOk (i := i))))⁻¹ := by
  obtain ⟨g, rfl⟩ := act_surjective hB
  -- a path of invertible matrices and the straight path of the centres
  have key (u : unitaryGroup (Fin (n + 1)) ℝ)
      (d : ((Polar.polarMap ℝ (n + 1)).symm g).1.val.det = u.val.det)
      (h' : Ok {i} fun _ => piece ((1 / 2 : ℝ)⁻¹ • act u.val) mid) :
      cl (loop J h) = cl (loop J h') := by
    obtain ⟨γ⟩ : Joined g (Polar.toGL u) := (Polar.to_unitary g).trans
      (((Rotations.joined_iff _ _).2 d).map Polar.toGL_cont)
    have c1 : Continuous fun t : I => act (γ t).val :=
      act.continuous_of_finiteDimensional.comp (Units.continuous_val.comp γ.continuous)
    have h₀ : Ok {i} fun _ => piece ((1 + ((0 : I) : ℝ)) • act (γ 0).val)
        ((1 - ((0 : I) : ℝ)) • p + ((0 : I) : ℝ) • mid) := by simpa using h
    have e1 : (1 + ((1 : I) : ℝ)) • act (γ 1).val = (1 / 2 : ℝ)⁻¹ • act u.val := by
      rw [γ.target, Polar.toGL_val]
      norm_num
    have e2 : (1 - ((1 : I) : ℝ)) • p + ((1 : I) : ℝ) • mid = mid := by simp
    have h₁ : Ok {i} fun _ => piece ((1 + ((1 : I) : ℝ)) • act (γ 1).val)
        ((1 - ((1 : I) : ℝ)) • p + ((1 : I) : ℝ) • mid) := by rwa [e1, e2]
    have := path J (B := fun t => (1 + (t : ℝ)) • act (γ t).val)
      (p := fun t => (1 - (t : ℝ)) • p + (t : ℝ) • mid) (by fun_prop) (by fun_prop)
      (fun t v w hvw => act_injective (γ t).isUnit
        (smul_right_injective _ (by linarith [t.2.1] : 1 + (t : ℝ) ≠ 0) hvw))
      (fun t k => convex_Ioo (0 : ℝ) 1 (hp k) (mid_mem k) (by linarith [t.2.2]) t.2.1 (by ring))
      h₀ h₁
    refine Eq.trans (congrArg cl (loop_congr J h h₀ fun _ x => ?_))
      (this.trans (congrArg cl (loop_congr J h₁ h' fun _ x => ?_)))
    · simp
    · rw [e1, e2]
  rcases Rotations.det_pm ((Polar.polarMap ℝ (n + 1)).symm g).1 with d | d
  · exact .inl (key 1 (d.trans det_one.symm) stdOk)
  · exact .inr ((key ⟨flip n, flip_mem⟩ (d.trans flip_det.symm) flipOk).trans (flip_cl J i))

end
end Arche.Lessons.Fibrations.SinglePiece
