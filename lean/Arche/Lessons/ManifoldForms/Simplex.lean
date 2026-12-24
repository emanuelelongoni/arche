import Arche.Lessons.Forms.Stokes

/-! `geo.manifolds.de-rham.proof`, Step 1: Stokes' theorem for simplices, from the theorem for cubes.
The simplex `Δ^k` has the coordinates `t_1, …, t_k`. The rest of that proof is not formalised here. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff
namespace Arche.Lessons.ManifoldForms.Simplex
open Arche.Lessons.Forms.Stokes

variable {n k : ℕ}

/-- The simplex in the coordinates `t_1, …, t_k`. -/
def Tet (k : ℕ) : Set (X k) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

/-- The face opposite to `e_0`. -/
def e0 (x : X k) : X (k + 1) := Fin.cons (1 - ∑ i, x i) x

/-- The faces of `Δ^(n+1)`. -/
def δ : Fin (n + 2) → X n → X (n + 1) := Fin.cases e0 fun j x => ins j 0 x

/-- The map `κ` of the cube onto the simplex, `s_i = u_1 ⋯ u_i`. -/
def κ : (k : ℕ) → X k → X k
  | 0, u => u
  | k + 1, u => u 0 • e0 (κ k (Fin.tail u))

lemma κ_cons (a : ℝ) (x : X k) : κ (k + 1) (Fin.cons a x : X (k + 1)) = a • e0 (κ k x) := by
  change (Fin.cons a x : X (k + 1)) 0 • e0 (κ k (Fin.tail (Fin.cons a x : X (k + 1)))) = _
  rw [Fin.tail_cons, Fin.cons_zero]

lemma ins_zero (t : ℝ) (y : X n) : ins 0 t y = Fin.cons t y := Fin.insertNth_zero' t y
lemma ins_succ (j : Fin (n + 1)) (t a : ℝ) (x : X n) :
    ins j.succ t (Fin.cons a x : X (n + 1)) = Fin.cons a (ins j t x) := by
  refine Fin.insertNth_eq_iff.2 ⟨by simp [ins], ?_⟩
  ext i
  cases i using Fin.cases <;> simp [Fin.removeNth, ins]

lemma sum_ins (j : Fin (n + 1)) (x : X n) : ∑ i, ins j 0 x i = ∑ i, x i := by
  rw [Fin.sum_univ_succAbove _ j]; simp [ins]
lemma sum_e0 (x : X n) : ∑ i, e0 x i = 1 := by rw [Fin.sum_univ_succ]; simp [e0]

/-- `δ_(j+1) δ_0 = δ_0 δ_j`. -/
lemma swap (d : Fin (n + 2)) (x : X n) : δ d.succ (e0 x) = e0 (δ d x) := by
  cases d using Fin.cases with
  | zero =>
    change ins 0 0 (e0 x) = Fin.cons (1 - ∑ i, e0 x i) (e0 x)
    rw [ins_zero, sum_e0, sub_self]
  | succ j =>
    change ins j.succ 0 (Fin.cons _ x) = Fin.cons (1 - ∑ i, ins j 0 x i) (ins j 0 x)
    rw [ins_succ, sum_ins]

lemma δ_smul (d : Fin (n + 1)) (a : ℝ) (x : X n) : δ d.succ (a • x) = a • δ d.succ x := by
  change ins d 0 (a • x) = a • ins d 0 x
  ext i
  cases i using d.succAboveCases <;> simp [ins]

/-- A side of the cube that goes to a face of the simplex, one dimension higher. -/
lemma lift {j : Fin (n + 1)} {v : ℝ} {d : Fin (n + 2)} (h : ∀ y, κ (n + 1) (ins j v y) = δ d (κ n y))
    (y : X (n + 1)) : κ (n + 2) (ins j.succ v y) = δ d.succ (κ (n + 1) y) := by
  obtain ⟨a, x, rfl⟩ : ∃ (a : ℝ) (x : X n), y = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail y).symm⟩
  rw [ins_succ, κ_cons, κ_cons, h, δ_smul, swap]

/-- The side `u_i = 1`. -/
lemma side_one : ∀ (n : ℕ) (i : Fin (n + 1)) (y : X n), κ (n + 1) (ins i 1 y) = δ i.castSucc (κ n y) := by
  have zero : ∀ (n : ℕ) (y : X n), κ (n + 1) (ins 0 1 y) = δ 0 (κ n y) := fun n y => by
    rw [ins_zero, κ_cons, one_smul]; rfl
  intro n
  induction n with
  | zero => intro i y; rw [Fin.fin_one_eq_zero i]; exact zero 0 y
  | succ n ih =>
    intro i y
    cases i using Fin.cases with
    | zero => exact zero _ y
    | succ j => rw [lift (ih j), Fin.succ_castSucc]

/-- The side `u_k = 0`. -/
lemma side_last : ∀ (n : ℕ) (y : X n), κ (n + 1) (ins (Fin.last n) 0 y) = δ (Fin.last (n + 1)) (κ n y) := by
  intro n
  induction n with
  | zero =>
    intro y
    ext i
    rw [Fin.fin_one_eq_zero i]
    change (ins 0 0 y 0) * _ = ins 0 0 y 0
    simp [ins]
  | succ n ih => intro y; exact lift ih y

/-- If `u_i = 0`, the coordinates behind `u_i` do not count. -/
lemma late : ∀ (k : ℕ) (i : Fin k) (u v : X k), u i = 0 → v i = 0 → (∀ j < i, u j = v j) → κ k u = κ k v := by
  intro k
  induction k with
  | zero => intro i; exact i.elim0
  | succ k ih =>
    intro i u v hu hv h
    change u 0 • _ = v 0 • _
    cases i using Fin.cases with
    | zero => rw [hu, hv, zero_smul, zero_smul]
    | succ i =>
      rw [h 0 (Fin.succ_pos i), ih i (Fin.tail u) (Fin.tail v) hu hv fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj)]

lemma κ_smooth : ∀ k, ContDiff ℝ ∞ (κ k)
  | 0 => contDiff_id
  | k + 1 => by
    have h : ContDiff ℝ ∞ fun u : X (k + 1) => κ k (Fin.tail u) :=
      (κ_smooth k).comp (contDiff_pi.2 fun i =>
        (contDiff_pi.1 (contDiff_id (𝕜 := ℝ) (E := X (k + 1))) i.succ))
    have h' := contDiff_pi.1 h
    refine contDiff_pi.2 fun i => ?_
    change ContDiff ℝ ∞ fun u : X (k + 1) => u 0 * e0 (κ k (Fin.tail u)) i
    refine (contDiff_pi.1 (contDiff_id (𝕜 := ℝ) (E := X (k + 1))) 0).mul ?_
    cases i using Fin.cases with
    | zero => exact contDiff_const.sub (ContDiff.sum fun i _ => h' i)
    | succ i => exact h' i

/-- `κ` sends the cube onto the simplex. -/
lemma image : ∀ k, κ k '' box k = Tet k := by
  intro k
  induction k with
  | zero =>
    ext t
    refine ⟨fun _ => ⟨fun i => i.elim0, by simp⟩, fun _ => ⟨t, fun i => i.elim0, rfl⟩⟩
  | succ k ih =>
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := hu 0 (mem_univ _)
      have h2 : κ k (Fin.tail u) ∈ Tet k := ih ▸ ⟨_, fun i _ => hu i.succ (mem_univ _), rfl⟩
      refine ⟨fun i => mul_nonneg h1.1 ?_, ?_⟩
      · cases i using Fin.cases with
        | zero => exact sub_nonneg.2 h2.2
        | succ i => exact h2.1 i
      · change ∑ i, u 0 * e0 (κ k (Fin.tail u)) i ≤ 1
        rw [← Finset.mul_sum, sum_e0, mul_one]; exact h1.2
    · rintro ⟨h1, h2⟩
      set a := ∑ i, t i with ha
      have a0 : 0 ≤ a := Finset.sum_nonneg fun i _ => h1 i
      rcases a0.eq_or_lt with h | h
      · have t0 : t = 0 := by
          ext i; exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h1 i).1 (ha ▸ h.symm) i (Finset.mem_univ _)
        refine ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [t0]; exact zero_smul _ _
      · have hs : t 0 + ∑ i, Fin.tail t i = a := (Fin.sum_univ_succ t).symm
        have hs' : ∑ i, (a⁻¹ • Fin.tail t) i = 1 - a⁻¹ * t 0 := by
          change ∑ i, a⁻¹ * Fin.tail t i = _
          rw [← Finset.mul_sum, eq_sub_of_add_eq' hs]; field_simp
        have : a⁻¹ • Fin.tail t ∈ κ k '' box k := by
          rw [ih]
          refine ⟨fun i => mul_nonneg (inv_nonneg.2 a0) (h1 _), ?_⟩
          rw [hs']; linarith [mul_nonneg (inv_nonneg.2 a0) (h1 0)]
        obtain ⟨u, hu, hu'⟩ := this
        refine ⟨Fin.cons a u, fun i _ => ?_, ?_⟩
        · cases i using Fin.cases with
          | zero => exact ⟨a0, h2⟩
          | succ i => exact hu i (mem_univ _)
        · rw [κ_cons, hu']
          ext i
          cases i using Fin.cases with
          | zero =>
            change a * (1 - ∑ i, (a⁻¹ • Fin.tail t) i) = _
            rw [hs']; field_simp; ring
          | succ i => change a * (a⁻¹ * t i.succ) = _; field_simp

/-- The open cube. -/
def obox (k : ℕ) : Set (X k) := univ.pi fun _ => Ioo 0 1

lemma inj : ∀ k, InjOn (κ k) (obox k) := by
  intro k
  induction k with
  | zero => intro u _ v _ _; exact Subsingleton.elim _ _
  | succ k ih =>
    intro u hu v hv h
    have h0 : u 0 = v 0 := by
      have := congrArg (fun t : X (k + 1) => ∑ i, t i) h
      change ∑ i, u 0 * e0 _ i = ∑ i, v 0 * e0 _ i at this
      rwa [← Finset.mul_sum, ← Finset.mul_sum, sum_e0, sum_e0, mul_one, mul_one] at this
    have h1 : κ k (Fin.tail u) = κ k (Fin.tail v) := by
      ext i
      have := congrFun h i.succ
      change u 0 * κ k (Fin.tail u) i = v 0 * κ k (Fin.tail v) i at this
      rw [← h0] at this
      exact mul_left_cancel₀ (hu 0 (mem_univ _)).1.ne' this
    have h2 := ih (fun i _ => hu i.succ (mem_univ _)) (fun i _ => hv i.succ (mem_univ _)) h1
    ext i; cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun h2 i

/-- The shear that adds all coordinates to the first one. -/
def shear (k : ℕ) : X (k + 1) →ₗ[ℝ] X (k + 1) where
  toFun x := Fin.cons (∑ i, x i) (Fin.tail x)
  map_add' x y := by
    ext i; cases i using Fin.cases <;> simp [Finset.sum_add_distrib, Fin.tail]
  map_smul' a x := by
    ext i; cases i using Fin.cases <;> simp [Finset.mul_sum, Fin.tail]

lemma det_first (T : X (k + 1) →ₗ[ℝ] X (k + 1)) (U : X k →ₗ[ℝ] X k) (h0 : T (basis 0) 0 = 1)
    (h1 : ∀ j : Fin k, T (basis j.succ) 0 = 0) (h2 : ∀ i j : Fin k, T (basis j.succ) i.succ = U (basis j) i) :
    LinearMap.det T = LinearMap.det U := by
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have e : ∀ i j, LinearMap.toMatrix' T i j = T (basis j) i := fun i j => by
    rw [LinearMap.toMatrix'_apply]; rfl
  have e' : ∀ i j, LinearMap.toMatrix' U i j = U (basis j) i := fun i j => by
    rw [LinearMap.toMatrix'_apply]; rfl
  rw [Finset.sum_eq_zero fun j _ => by rw [e, h1]; ring, e, h0]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, e, e', Fin.succAbove_zero, h2]

lemma det_col (T : X (k + 1) →ₗ[ℝ] X (k + 1)) (h0 : T (basis 0) = basis 0)
    (h2 : ∀ i j : Fin k, T (basis j.succ) i.succ = basis j i) : LinearMap.det T = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : ∀ i j, LinearMap.toMatrix' T i j = T (basis j) i := fun i j => by
    rw [LinearMap.toMatrix'_apply]; rfl
  rw [Finset.sum_eq_zero fun j _ => by rw [e, h0]; simp [basis], e, h0]
  have : (LinearMap.toMatrix' T).submatrix (Fin.succAbove 0) Fin.succ = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, e, Fin.succAbove_zero, h2, Matrix.one_apply]
    simp [basis, Pi.single_apply]
  rw [this]; simp [basis]

lemma D_succ (u v : X (k + 1)) (i : Fin (k + 1)) : fderiv ℝ (κ (k + 1)) u v i =
    v 0 * e0 (κ k (Fin.tail u)) i + u 0 * (Fin.cons (-∑ j, fderiv ℝ (κ k) (Fin.tail u) (Fin.tail v) j)
      (fderiv ℝ (κ k) (Fin.tail u) (Fin.tail v)) : X (k + 1)) i := by
  let tl : X (k + 1) →L[ℝ] X k := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have h1 : HasFDerivAt (fun u : X (k + 1) => κ k (Fin.tail u)) ((fderiv ℝ (κ k) (Fin.tail u)).comp tl) u :=
    (((κ_smooth k).differentiable (by simp)) (Fin.tail u)).hasFDerivAt.comp u tl.hasFDerivAt
  have h1' := hasFDerivAt_pi'.1 h1
  have h0 : HasFDerivAt (fun u : X (k + 1) => u 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).hasFDerivAt
  have h := ((κ_smooth (k + 1)).differentiable (by simp) u).hasFDerivAt
  have hi := hasFDerivAt_pi'.1 h i
  cases i using Fin.cases with
  | zero =>
    have h2 := h0.mul ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1' i).const_sub 1)
    have := congrArg (fun T : X (k + 1) →L[ℝ] ℝ => T v) (hi.unique h2)
    refine this.trans ?_
    simp [e0, tl]; ring_nf; rfl
  | succ i =>
    have h2 := h0.mul (h1' i)
    have := congrArg (fun T : X (k + 1) →L[ℝ] ℝ => T v) (hi.unique h2)
    refine this.trans ?_
    simp [e0, tl]; ring_nf; rfl

/-- The determinant of `κ` is `u_1^(k-1) u_2^(k-2) ⋯ u_(k-1)`. -/
lemma det_succ (u : X (k + 1)) : LinearMap.det (fderiv ℝ (κ (k + 1)) u).toLinearMap =
    u 0 ^ k * LinearMap.det (fderiv ℝ (κ k) (Fin.tail u)).toLinearMap := by
  have h1 : LinearMap.det (shear k) = 1 := by
    refine det_col _ ?_ fun i j => ?_
    · ext i; cases i using Fin.cases <;> simp [shear, basis, Fin.tail]
    · simp [shear, basis, Fin.tail, Pi.single_apply]
  have t0 : Fin.tail (basis (0 : Fin (k + 1))) = 0 := by ext i; simp [basis, Fin.tail]
  have t1 (j : Fin k) : Fin.tail (basis j.succ) = basis j := by
    ext i; simp [basis, Fin.tail, Pi.single_apply]
  have b0 (j : Fin k) : basis j.succ 0 = 0 := by simp [basis]
  have b1 : basis (0 : Fin (k + 1)) 0 = 1 := by simp [basis]
  have h2 := det_first (shear k ∘ₗ (fderiv ℝ (κ (k + 1)) u).toLinearMap)
    (u 0 • (fderiv ℝ (κ k) (Fin.tail u)).toLinearMap) ?_ ?_ ?_
  · rw [LinearMap.det_comp, h1, one_mul, LinearMap.det_smul] at h2
    simpa using h2
  · change ∑ i, fderiv ℝ (κ (k + 1)) u (basis 0) i = 1
    simp only [D_succ, t0, map_zero, b1, one_mul, Finset.sum_add_distrib, sum_e0]
    rw [Fin.sum_univ_succ]; simp
  · intro j
    change ∑ i, fderiv ℝ (κ (k + 1)) u (basis j.succ) i = 0
    simp only [D_succ, t1, b0, zero_mul, zero_add]
    rw [Fin.sum_univ_succ]; simp [Finset.mul_sum]
  · intro i j
    change fderiv ℝ (κ (k + 1)) u (basis j.succ) i.succ = u 0 * _
    rw [D_succ, t1, b0]; simp

lemma det_nonneg : ∀ (k : ℕ) (u : X k), u ∈ box k → 0 ≤ LinearMap.det (fderiv ℝ (κ k) u).toLinearMap
  | 0, u, _ => by rw [LinearMap.det_eq_one_of_subsingleton]; exact zero_le_one
  | k + 1, u, h => by
    rw [det_succ]
    exact mul_nonneg (pow_nonneg (h 0 (mem_univ _)).1 _) (det_nonneg k _ fun i _ => h i.succ (mem_univ _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫_σ W`, the integral of `σ^* W` over the simplex. -/
def int (W : Form E k) (σ : X k → E) : ℝ := ∫ t in Tet k, density W σ t

lemma density_κ (W : Form E k) (σ : X k → E) (u : X k) (hσ : DifferentiableAt ℝ σ (κ k u)) :
    density W (σ ∘ κ k) u = LinearMap.det (fderiv ℝ (κ k) u).toLinearMap * density W σ (κ k u) := by
  let b : Module.Basis (Fin k) ℝ (X k) := Pi.basisFun ℝ (Fin k)
  let g : X k [⋀^Fin k]→ₗ[ℝ] ℝ :=
    ((W (σ (κ k u))).compContinuousLinearMap (fderiv ℝ σ (κ k u))).toAlternatingMap
  have hb : ∀ i, b i = basis i := fun i => Pi.basisFun_apply ℝ (Fin k) i
  have h1 : density W (σ ∘ κ k) u = g ((fderiv ℝ (κ k) u).toLinearMap ∘ b) := by
    change W _ (fun j => fderiv ℝ (σ ∘ κ k) u (basis j)) = W _ (fun j => fderiv ℝ σ (κ k u) (fderiv ℝ (κ k) u (b j)))
    rw [fderiv_comp u hσ ((κ_smooth k).differentiable (by simp) u)]
    simp only [hb]; rfl
  have h2 : density W σ (κ k u) = g b := by
    change W _ (fun j => fderiv ℝ σ (κ k u) (basis j)) = W _ (fun j => fderiv ℝ σ (κ k u) (b j))
    simp only [hb]
  rw [h1, h2, g.eq_smul_basis_det b]
  simp only [smul_apply, smul_eq_mul, Module.Basis.det_comp, Module.Basis.det_self]
  ring

/-- `∫_(σκ) W = ∫_σ W`. -/
theorem change (W : Form E k) (σ : X k → E) (hσ : ∀ t ∈ Tet k, DifferentiableAt ℝ σ t) :
    cube W (σ ∘ κ k) = int W σ := by
  have ae : obox k =ᵐ[volume] box k := Measure.univ_pi_Ioo_ae_eq_Icc.trans (by rw [← Set.pi_univ_Icc]; rfl)
  have sub : obox k ⊆ box k := pi_mono fun _ _ => Ioo_subset_Icc_self
  have dκ : Differentiable ℝ (κ k) := (κ_smooth k).differentiable (by simp)
  have ae' : (κ k '' obox k : Set (X k)) =ᵐ[volume] Tet k := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [← image, sdiff_eq_bot_iff.2 (image_mono sub)]; exact measure_empty
    · refine measure_mono_null (t := κ k '' (box k \ obox k)) ?_
        (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ dκ.differentiableOn (ae_eq_set.1 ae).2)
      rw [← image]; exact subset_image_sdiff _ _ _
  unfold int cube
  rw [← setIntegral_congr_set ae', integral_image_eq_integral_abs_det_fderiv_smul volume
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) (fun u _ => (dκ u).hasFDerivAt.hasFDerivWithinAt) (inj k), restr,
    ← volume_pi, ← setIntegral_congr_set ae]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u hu => ?_
  change _ = |LinearMap.det (fderiv ℝ (κ k) u).toLinearMap| • _
  rw [abs_of_nonneg (det_nonneg k u (sub hu)), smul_eq_mul]
  exact density_κ W σ u (hσ _ (image k ▸ ⟨u, sub hu, rfl⟩))

lemma flat {c : X k → E} {y b : X k} (h : ∀ s : ℝ, c (y + s • b) = c y) : fderiv ℝ c y b = 0 := by
  by_cases hd : DifferentiableAt ℝ c y
  · rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
    simp only [h, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- The side `u_i = 0` with `i < k` gives nothing. -/
lemma side_zero (W : Form E n) (σ : X (n + 1) → E) (i : Fin n) :
    cube W ((σ ∘ κ (n + 1)) ∘ ins i.castSucc 0) = 0 := by
  rcases n with - | n
  · exact i.elim0
  · unfold cube
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    refine (W _).map_coord_zero (Fin.last n) (flat fun s => ?_)
    refine congrArg σ (late _ i.castSucc _ _ (by simp [ins]) (by simp [ins]) fun j hj => ?_)
    cases j using i.castSucc.succAboveCases with
    | x => exact absurd hj (lt_irrefl _)
    | p l =>
      have hl : l ≠ Fin.last n := by
        rintro rfl
        have h1 := i.le_last
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h1)] at hj
        have := Fin.lt_def.1 hj
        have := i.2
        simp at *
        omega
      simp [ins, basis, hl]

/-- Step 1 for one simplex: `∫_σ dW = ∑ (-1)^i ∫_(σ δ_i) W`. -/
theorem stokes_simplex (W : Form E n) (σ : X (n + 1) → E) (hW : ∀ t ∈ Tet (n + 1), ContDiffAt ℝ ∞ W (σ t))
    (hσ : ∀ t ∈ Tet (n + 1), ContDiffAt ℝ ∞ σ t) :
    int (extDeriv W) σ = ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * int W (σ ∘ δ i) := by
  have im : ∀ x ∈ box (n + 1), κ (n + 1) x ∈ Tet (n + 1) := fun x hx => image (n + 1) ▸ ⟨x, hx, rfl⟩
  have δs : ∀ i : Fin (n + 2), Differentiable ℝ (δ i : X n → X (n + 1)) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      refine differentiable_pi.2 fun j => ?_
      cases j using Fin.cases with
      | zero => change Differentiable ℝ fun x : X n => 1 - ∑ i, x i; fun_prop
      | succ j => change Differentiable ℝ fun x : X n => x j; fun_prop
    | succ j => exact fun x => (faceDeriv j 0 x).differentiableAt
  have δT : ∀ (i : Fin (n + 2)), ∀ t ∈ Tet n, δ i t ∈ Tet (n + 1) := by
    intro i t ht
    cases i using Fin.cases with
    | zero =>
      refine ⟨fun j => ?_, (sum_e0 t).le⟩
      cases j using Fin.cases with
      | zero => exact sub_nonneg.2 ht.2
      | succ j => exact ht.1 j
    | succ j =>
      refine ⟨fun l => ?_, (sum_ins j t).trans_le ht.2⟩
      change 0 ≤ ins j 0 t l
      cases l using j.succAboveCases with
      | x => simp [ins]
      | p l => simpa [ins] using ht.1 l
  have ch : ∀ i, int W (σ ∘ δ i) = cube W ((σ ∘ δ i) ∘ κ n) := fun i => (change W _ fun t ht =>
    ((hσ _ (δT i t ht)).differentiableAt (by simp)).comp t (δs i t)).symm
  rw [← change _ σ fun t ht => (hσ t ht).differentiableAt (by simp),
    stokes W (σ ∘ κ (n + 1)) (fun x hx => hW _ (im x hx)) fun x hx => (hσ _ (im x hx)).comp x (κ_smooth _).contDiffAt]
  have one : ∀ i : Fin (n + 1), cube W ((σ ∘ κ (n + 1)) ∘ ins i 1) = int W (σ ∘ δ i.castSucc) := fun i => by
    rw [ch]; congr 1; ext y; exact congrArg σ (side_one n i y)
  have last : cube W ((σ ∘ κ (n + 1)) ∘ ins (Fin.last n) 0) = int W (σ ∘ δ (Fin.last (n + 1))) := by
    rw [ch]; congr 1; ext y; exact congrArg σ (side_last n y)
  have z : ∑ i : Fin n, (-1 : ℝ) ^ i.castSucc.val * cube W ((σ ∘ κ (n + 1)) ∘ ins i.castSucc 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [side_zero, mul_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, one]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (-1 : ℝ) ^ i.val * cube W ((σ ∘ κ (n + 1)) ∘ ins i 0)),
    z, last, Fin.sum_univ_castSucc (n := n + 1)]
  simp only [Fin.val_castSucc, Fin.val_last, zero_add, pow_succ]
  ring

end Arche.Lessons.ManifoldForms.Simplex
