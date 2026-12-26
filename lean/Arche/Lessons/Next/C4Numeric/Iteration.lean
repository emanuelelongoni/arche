import Arche.Lessons.Positive.Powers

/-!
`lin.numeric.iteration`: when the repetition `x ↦ G x + c` settles.
-/

set_option autoImplicit false

open Filter Topology Matrix
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.Iteration

variable {n : ℕ}

/-- The sequence `x` is made by the repetition `x_{k+1} = G x_k + c`. -/
def IsRep {K : Type*} [Field K] (G : Matrix (Fin n) (Fin n) K) (c : Fin n → K)
    (x : ℕ → Fin n → K) : Prop := ∀ k, x (k + 1) = G *ᵥ x k + c

section field
variable {K : Type*} [Field K]

/-- From every start there is a sequence. -/
lemma exists_rep (G : Matrix (Fin n) (Fin n) K) (c v : Fin n → K) :
    ∃ x, IsRep G c x ∧ x 0 = v :=
  ⟨fun k => Nat.rec v (fun _ y => G *ᵥ y + c) k, fun _ => rfl, rfl⟩

/-- Two walks with the same rule differ by a power of the matrix. -/
lemma rep_sub {G : Matrix (Fin n) (Fin n) K} {c : Fin n → K} {x y : ℕ → Fin n → K}
    (hx : IsRep G c x) (hy : IsRep G c y) (k : ℕ) :
    x k - y k = G ^ k *ᵥ (x 0 - y 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx, hy, add_sub_add_right_eq_sub, ← mulVec_sub, ih, mulVec_mulVec, ← pow_succ']

/-- The round `M x' = H x + b`, solved for `x'`. -/
lemma round_iff {M H : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) (b x x' : Fin n → K) :
    M *ᵥ x' = H *ᵥ x + b ↔ x' = (M⁻¹ * H) *ᵥ x + M⁻¹ *ᵥ b := by
  have hd := (isUnit_iff_isUnit_det M).mp hM
  rw [← mulVec_mulVec, ← mulVec_add]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]

/-- A point stays where it is if and only if it solves `A x = b`, where `A = M - H`. -/
lemma fixed_iff {M H : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) (b x : Fin n → K) :
    x = (M⁻¹ * H) *ᵥ x + M⁻¹ *ᵥ b ↔ (M - H) *ᵥ x = b := by
  rw [← round_iff hM, sub_mulVec, sub_eq_iff_eq_add']

end field

variable (G : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ)

/-- Step 1, first half: `1` is not an eigenvalue, so `I - G` is invertible. -/
lemma isUnit_one_sub (h : ∀ z ∈ spectrum ℂ G, ‖z‖ < 1) : IsUnit (1 - G) := by
  have : (1 : ℂ) ∉ spectrum ℂ G := fun h1 => by simpa using h 1 h1
  simpa [spectrum.mem_iff] using this

lemma tendsto_mulVec {G : Matrix (Fin n) (Fin n) ℂ}
    (h : Tendsto (fun k : ℕ => G ^ k) atTop (𝓝 0)) (v : Fin n → ℂ) :
    Tendsto (fun k : ℕ => G ^ k *ᵥ v) atTop (𝓝 0) := by
  have c : Continuous (fun B : Matrix (Fin n) (Fin n) ℂ => B *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  simpa [Function.comp_def] using (c.tendsto 0).comp h

/-- Step 1. -/
lemma step1 (h : ∀ z ∈ spectrum ℂ G, ‖z‖ < 1) {x : ℕ → Fin n → ℂ} (hx : IsRep G c x) :
    Tendsto x atTop (𝓝 ((1 - G)⁻¹ *ᵥ c)) := by
  have hd := (isUnit_iff_isUnit_det _).mp (isUnit_one_sub G h)
  set p := (1 - G)⁻¹ *ᵥ c with hp
  have fix : p = G *ᵥ p + c := by
    have : (1 - G) *ᵥ p = c := by rw [hp, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
    rwa [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at this
  have diff (k : ℕ) : x k - p = G ^ k *ᵥ (x 0 - p) :=
    rep_sub hx (y := fun _ => p) (fun _ => fix) k
  have lim := tendsto_mulVec ((Arche.Lessons.Positive.Powers.scaling G).mpr h) (x 0 - p)
  rw [← tendsto_sub_nhds_zero_iff]
  exact lim.congr fun k => (diff k).symm

/-- Step 2, last part: if `G^k z → 0` for every complex `z`, all eigenvalues are small. -/
lemma small_of_tendsto (h : ∀ v : Fin n → ℂ, Tendsto (fun k : ℕ => G ^ k *ᵥ v) atTop (𝓝 0)) :
    ∀ z ∈ spectrum ℂ G, ‖z‖ < 1 := by
  intro z hz
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
  have pw (k : ℕ) : G ^ k *ᵥ v = z ^ k • v := by
    have e := hv.pow_apply k
    rwa [← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply] at e
  have lim := ((tendsto_pi_nhds.mp (h v)) i).div_const (v i)
  simp only [pw, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi, Pi.zero_apply,
    zero_div] at lim
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp lim

/-- Step 2 for complex starts. -/
lemma step2 {L : Fin n → ℂ} (h : ∀ x, IsRep G c x → Tendsto x atTop (𝓝 L)) :
    ∀ z ∈ spectrum ℂ G, ‖z‖ < 1 := by
  refine small_of_tendsto G fun v => ?_
  obtain ⟨x, hx, x0⟩ := exists_rep G c v
  obtain ⟨y, hy, y0⟩ := exists_rep G c 0
  have := (h x hx).sub (h y hy)
  rw [sub_self] at this
  refine this.congr fun k => ?_
  rw [rep_sub hx hy, x0, y0, sub_zero]

/-- Step 2 as in the prose: for real `G`, `c` the real starts are enough. -/
lemma step2_real (G : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {L : Fin n → ℝ}
    (h : ∀ x, IsRep G c x → Tendsto x atTop (𝓝 L)) :
    ∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1 := by
  have real (v : Fin n → ℝ) : Tendsto (fun k : ℕ => G ^ k *ᵥ v) atTop (𝓝 0) := by
    obtain ⟨x, hx, x0⟩ := exists_rep G c v
    obtain ⟨y, hy, y0⟩ := exists_rep G c 0
    have := (h x hx).sub (h y hy)
    rw [sub_self] at this
    refine this.congr fun k => ?_
    rw [rep_sub hx hy, x0, y0, sub_zero]
  have cast (v : Fin n → ℝ) (k : ℕ) : (G.map Complex.ofReal) ^ k *ᵥ (fun i => (v i : ℂ))
      = fun i => (((G ^ k *ᵥ v) i : ℝ) : ℂ) := by
    have e : (G.map Complex.ofReal) ^ k = (G ^ k).map Complex.ofReal :=
      (map_pow (Complex.ofRealHom.mapMatrix) G k).symm
    ext i
    simp [e, mulVec, dotProduct]
  have creal (v : Fin n → ℝ) : Tendsto
      (fun k : ℕ => (G.map Complex.ofReal) ^ k *ᵥ (fun i => (v i : ℂ))) atTop (𝓝 0) := by
    simp only [cast]
    refine tendsto_pi_nhds.mpr fun i => ?_
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_pi_nhds.mp (real v) i)
    simpa [Function.comp_def] using this
  refine small_of_tendsto _ fun z => ?_
  have split : z = (fun i => ((z i).re : ℂ)) + Complex.I • (fun i => ((z i).im : ℂ)) := by
    ext i
    simp [mul_comm Complex.I, Complex.re_add_im]
  have := (creal fun i => (z i).re).add ((creal fun i => (z i).im).const_smul Complex.I)
  rw [smul_zero, add_zero] at this
  refine this.congr fun k => ?_
  conv_rhs => rw [split]
  rw [mulVec_add, mulVec_smul]

/-- A real sequence made by a real rule converges when all eigenvalues are small. -/
lemma step1_real (G : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (h : ∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) :
    ∃ L : Fin n → ℝ, ∀ x, IsRep G c x → Tendsto x atTop (𝓝 L) := by
  refine ⟨fun i => (((1 - G.map Complex.ofReal)⁻¹ *ᵥ fun i => (c i : ℂ)) i).re, fun x hx => ?_⟩
  have hx' : IsRep (G.map Complex.ofReal) (fun i => (c i : ℂ)) (fun k i => (x k i : ℂ)) := by
    intro k
    ext i
    simp [hx k, mulVec, dotProduct]
  refine tendsto_pi_nhds.mpr fun i => ?_
  have := (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp (step1 _ _ h hx') i)
  simpa [Function.comp_def] using this

/-- lin.numeric.iteration.proof: parts (a) and (b), and the sentence on real starts. -/
theorem iteration :
    -- (a)
    ((∃ L, ∀ x, IsRep G c x → Tendsto x atTop (𝓝 L)) ↔ ∀ z ∈ spectrum ℂ G, ‖z‖ < 1) ∧
    ((∀ z ∈ spectrum ℂ G, ‖z‖ < 1) → IsUnit (1 - G) ∧
      ∀ x, IsRep G c x → Tendsto x atTop (𝓝 ((1 - G)⁻¹ *ᵥ c))) ∧
    -- (b)
    (∀ (A M H : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ), A = M - H → IsUnit M →
      (∀ x : ℕ → Fin n → ℂ, (∀ k, M *ᵥ x (k + 1) = H *ᵥ x k + b) ↔
        IsRep (M⁻¹ * H) (M⁻¹ *ᵥ b) x) ∧
      (∀ x, x = (M⁻¹ * H) *ᵥ x + M⁻¹ *ᵥ b ↔ A *ᵥ x = b) ∧
      ((∀ z ∈ spectrum ℂ (M⁻¹ * H), ‖z‖ < 1) → IsUnit A ∧
        ∀ x : ℕ → Fin n → ℂ, (∀ k, M *ᵥ x (k + 1) = H *ᵥ x k + b) →
          Tendsto x atTop (𝓝 (A⁻¹ *ᵥ b)))) ∧
    -- real starts are enough
    (∀ (G : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      (∃ L, ∀ x, IsRep G c x → Tendsto x atTop (𝓝 L)) ↔
        ∀ z ∈ spectrum ℂ (G.map Complex.ofReal), ‖z‖ < 1) := by
  refine ⟨⟨fun ⟨_, h⟩ => step2 G c h, fun h => ⟨_, fun x hx => step1 G c h hx⟩⟩,
    fun h => ⟨isUnit_one_sub G h, fun x hx => step1 G c h hx⟩, ?_,
    fun G c => ⟨fun ⟨_, h⟩ => step2_real G c h, step1_real G c⟩⟩
  -- Step 3
  rintro A M H b rfl hM
  have form (x : ℕ → Fin n → ℂ) : (∀ k, M *ᵥ x (k + 1) = H *ᵥ x k + b) ↔
      IsRep (M⁻¹ * H) (M⁻¹ *ᵥ b) x := forall_congr' fun k => round_iff hM b (x k) (x (k + 1))
  refine ⟨form, fixed_iff hM b, fun h => ?_⟩
  have hd := (isUnit_iff_isUnit_det M).mp hM
  have fac : M - H = M * (1 - M⁻¹ * H) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_nonsing_inv _ hd, one_mul]
  refine ⟨fac ▸ hM.mul (isUnit_one_sub _ h), fun x hx => ?_⟩
  have := step1 _ _ h ((form x).mp hx)
  rwa [mulVec_mulVec, ← Matrix.mul_inv_rev, ← fac] at this

end Arche.Lessons.Next.C4Numeric.Iteration
