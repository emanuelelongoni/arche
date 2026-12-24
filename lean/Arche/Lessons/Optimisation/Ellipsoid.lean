import Mathlib
namespace Arche.Lessons.Optimisation.Ellipsoid
noncomputable section
open LinearMap Module MeasureTheory Real
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ell (a : E) (A : E →ₗ[ℝ] E) := {x | x-a ∈ A '' Metric.closedBall 0 1}
def axis (n : ℝ) := n/(n+1)
def cross (n : ℝ) := √(n^2/(n^2-1))
def cut (n : ℝ) (u : E) : E →ₗ[ℝ] E :=
  cross n • (LinearMap.id + (innerₗ E u).smulRight ((axis n/cross n-1) • u))

variable {n : ℝ} {u : E}
lemma scales (hn : 1 < n) :
    0 < axis n ∧ 0 < cross n ∧ (cross n)^2 = n^2/(n^2-1) := by
  have hp : 0 < n := by linarith
  have h : 0 < n^2-1 := by nlinarith
  unfold axis cross
  exact ⟨by positivity,by positivity,sq_sqrt (by positivity)⟩

omit [FiniteDimensional ℝ E] in
lemma act (hn : 1 < n) (u x : E) :
    cut n u x = cross n • x + ((axis n-cross n)*⟪u,x⟫) • u := by
  have h := (scales hn).2.1
  change cross n • (x + ⟪u,x⟫ • ((axis n/cross n-1) • u)) = _
  rw [smul_add,smul_smul,smul_smul]
  congr 2
  field_simp

omit [FiniteDimensional ℝ E] in
lemma half (hn : 1 < n) (hu : ‖u‖ = 1) {x : E} (hx : ‖x‖ ≤ 1) (hs : ⟪u,x⟫ ≤ 0) :
    ∃ y, ‖y‖ ≤ 1 ∧ cut n u y = x + (1/(n+1)) • u := by
  let t := ⟪u,x⟫
  let v := x-t • u
  have ort : ⟪u,v⟫ = 0 := by
    unfold v t
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]; ring
  have vv : ‖v‖^2 ≤ 1-t^2 := by
    unfold v
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,hu]
    unfold t
    nlinarith [norm_nonneg x]
  obtain ⟨ha,hb,hb2⟩ := scales hn
  have np : 0 < n := by linarith
  have nn : 0 < n^2-1 := by nlinarith
  let z := (t+1/(n+1))/axis n
  refine ⟨z • u + (cross n)⁻¹ • v,?_,?_⟩
  · have bound : z^2 + (cross n)⁻¹^2 * ‖v‖^2 ≤ 1 := by
      apply (add_le_add_right (mul_le_mul_of_nonneg_left vv (sq_nonneg (cross n)⁻¹)) (z^2)).trans
      rw [inv_pow,hb2]
      have id : z^2 + (n^2/(n^2-1))⁻¹*(1-t^2) = 1+2*(n+1)/n^2*t*(t+1) := by
        unfold z axis; field_simp; ring
      rw [id]
      have ht : -1 ≤ t := by unfold t; nlinarith
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs) (by linarith))
    have sq : ‖z • u + (cross n)⁻¹ • v‖^2 ≤ 1 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ort]
      simpa [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu] using bound
    nlinarith
  · rw [act hn,inner_add_right,real_inner_smul_right,real_inner_smul_right,ort,
      real_inner_self_eq_norm_sq,hu]
    simp only [one_pow,mul_one,mul_zero,add_zero,smul_add,smul_inv_smul₀ hb.ne',smul_smul]
    have eq : axis n*z = t+1/(n+1) := mul_div_cancel₀ _ ha.ne'
    unfold v
    rw [sub_mul,eq]
    module

lemma determinant (_hn : 1 < n) (hu : ‖u‖ = 1) :
    LinearMap.det (cut n u) = (cross n)^finrank ℝ E * (axis n/cross n) := by
  classical
  let b := Module.finBasis ℝ E
  let v := (axis n/cross n-1) • u
  let f := innerₗ E u
  have rank : LinearMap.det (LinearMap.id + f.smulRight v) = 1 + f v := by
    rw [← det_toMatrix b,map_add,toMatrix_id]
    have mat : toMatrix b b (f.smulRight v) =
        Matrix.replicateCol Unit (fun i => b.repr v i) * Matrix.replicateRow Unit (fun i => f (b i)) := by
      ext i j
      simp [toMatrix_apply,Matrix.mul_apply,mul_comm]
    rw [mat,Matrix.det_one_add_replicateCol_mul_replicateRow]
    have e := congrArg f (b.sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    unfold dotProduct
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold cut
  rw [det_smul,rank]
  change _ * (1 + ⟪u,(axis n/cross n-1) • u⟫) = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

lemma ratio {d : ℕ} (hd : 2 ≤ d) (hu : ‖u‖ = 1) (dim : finrank ℝ E = d) :
    0 < LinearMap.det (cut d u) ∧ LinearMap.det (cut d u) ≤ exp (-1/(2*((d : ℝ)+1))) := by
  have hn : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨ha,hb,hs⟩ := scales hn
  rw [determinant hn hu,dim]
  refine ⟨by positivity,?_⟩
  have h : 0 < (d : ℝ)^2-1 := by nlinarith
  have a : axis d ≤ exp (-1/((d : ℝ)+1)) := by
    apply le_trans _ (add_one_le_exp _)
    unfold axis
    exact le_of_eq (by field_simp; ring)
  have b : cross d ≤ exp (1/(2*((d : ℝ)^2-1))) := by
    have e : exp (1/(2*((d : ℝ)^2-1)))^2 = exp (1/((d : ℝ)^2-1)) := by
      rw [sq,← exp_add]; congr 1; field_simp; ring
    have t : cross d ^ 2 ≤ exp (1/(2*((d : ℝ)^2-1)))^2 := by
      rw [hs,e]
      apply le_trans _ (add_one_le_exp _)
      exact le_of_eq (by field_simp; ring)
    nlinarith [exp_pos (1/(2*((d : ℝ)^2-1)))]
  rw [show cross d ^ d = cross d ^ (d-1) * cross d by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  rw [mul_assoc,mul_div_cancel₀ _ hb.ne']
  apply (mul_le_mul (pow_le_pow_left₀ hb.le b (d-1)) a ha.le (by positivity)).trans
  rw [← exp_natCast_mul,← exp_add,Nat.cast_sub (by omega),Nat.cast_one]
  exact le_of_eq (by congr 1; field_simp; ring)




def Q (A : E →ₗ[ℝ] E) (x : E) := A (adjoint A x)
def normal (A : E →ₗ[ℝ] E) (g : E) := ‖adjoint A g‖⁻¹ • adjoint A g

lemma shape (hn : 1 < n) (hu : ‖u‖ = 1) (A : E →ₗ[ℝ] E) (x : E) :
    Q (A ∘ₗ cut n u) x =
    (n^2/(n^2-1)) • (Q A x - (2/(n+1)*⟪A u,x⟫) • A u) := by
  have sym : adjoint (cut n u) = cut n u := by
    ext y
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left,act hn,act hn,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm y u]
    ring
  have np : 0 < n := by linarith
  have nn : 0 < n^2-1 := by nlinarith
  have eq : axis n ^ 2 = n^2/(n^2-1)*(1-2/(n+1)) := by unfold axis; field_simp; ring
  have sq := (scales hn).2.2
  unfold Q
  rw [adjoint_comp,sym,comp_apply,comp_apply,act hn,act hn,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,adjoint_inner_right,map_add,map_smul,map_add,map_smul,map_smul,map_smul]
  trans cross n ^ 2 • A (adjoint A x) + ((axis n ^ 2 - cross n ^ 2)*⟪A u,x⟫) • A u
  · module
  rw [sq,eq]
  module

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
lemma volumeFormula (a : E) (A : E →ₗ[ℝ] E) :
    μ (ell a A) = ENNReal.ofReal |LinearMap.det A| * μ (Metric.ball 0 1) := by
  unfold ell
  simp only [sub_eq_add_neg]
  rw [show {x | x + -a ∈ A '' Metric.closedBall 0 1} =
    (fun x => x + -a) ⁻¹' (A '' Metric.closedBall 0 1) from rfl,
    measure_preimage_add_right,Measure.addHaar_image_linearMap,
    Measure.addHaar_closedBall μ _ zero_le_one]
  simp

/-- ana.optimisation.ellipsoid.proof (a), affine coordinates with Q = A A*. -/
theorem shrink (a g : E) (A : E →ₗ[ℝ] E) (ha : LinearMap.det A ≠ 0)
    (hg : g ≠ 0) {d : ℕ} (hd : 2 ≤ d) (dim : finrank ℝ E = d) :
    let v := normal A g
    let B := A ∘ₗ cut d v
    let b := a - (1/((d : ℝ)+1)) • A v
    A v = (√⟪g,Q A g⟫)⁻¹ • Q A g ∧
    (∀ x, Q B x = ((d : ℝ)^2/(d^2-1)) • (Q A x - (2/((d : ℝ)+1)*⟪A v,x⟫) • A v)) ∧
    LinearMap.det B ≠ 0 ∧
    (∀ x ∈ ell a A, ⟪g,x-a⟫ ≤ 0 → x ∈ ell b B) ∧
    μ (ell b B) ≤ ENNReal.ofReal (exp (-1/(2*((d : ℝ)+1)))) * μ (ell a A) := by
  intro v B b
  have hn : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have nz : adjoint A g ≠ 0 := by
    intro e
    obtain ⟨y,hy⟩ := (A.equivOfDetNeZero ha).surjective g
    change A y = g at hy
    have t := adjoint_inner_left A y g
    rw [e,hy,inner_zero_left,real_inner_self_eq_norm_sq] at t
    exact (sq_pos_of_pos (norm_pos_iff.mpr hg)).ne t
  have unit : ‖v‖ = 1 := by
    unfold v normal
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  obtain ⟨pos,small⟩ := ratio hd unit dim
  refine ⟨?_,shape hn unit A,?_,?_,?_⟩
  · unfold v normal Q
    rw [map_smul,← adjoint_inner_left,real_inner_self_eq_norm_sq,sqrt_sq (norm_nonneg _)]
  · unfold B; rw [det_comp]; exact mul_ne_zero ha pos.ne'
  · intro x hx h
    obtain ⟨y,hy,ey⟩ := hx
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    rw [← ey,← adjoint_inner_left] at h
    have sign : ⟪v,y⟫ ≤ 0 := by
      unfold v normal
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    obtain ⟨z,hz,ez⟩ := half hn unit hy sign
    refine ⟨z,by simpa [Metric.mem_closedBall] using hz,?_⟩
    unfold B b
    rw [comp_apply,ez,map_add,map_smul,ey]
    abel
  · rw [volumeFormula,volumeFormula]
    unfold B
    rw [det_comp,abs_mul,abs_of_pos pos,ENNReal.ofReal_mul (abs_nonneg _),mul_comm _ (ENNReal.ofReal _),mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal small) _



include μ in
set_option maxHeartbeats 600000 in
/-- ana.optimisation.ellipsoid.proof (b), every separating oracle succeeds within the bound. -/
theorem findPoint (K : Set E) (a : E) (c : E) {R r : ℝ} (hr : 0 < r) (hR : 0 < R)
    (inside : Metric.closedBall c r ⊆ K) (outside : K ⊆ Metric.closedBall a R)
    (g : E → E) (oracle : ∀ x ∉ K, g x ≠ 0 ∧ ∀ y ∈ K, ⟪g x,y-x⟫ ≤ 0)
    {d : ℕ} (hd : 2 ≤ d) (dim : finrank ℝ E = d) :
    let next := fun p : E × (E →ₗ[ℝ] E) =>
      let v := normal p.2 (g p.1)
      (p.1 - (1/((d : ℝ)+1)) • p.2 v,p.2 ∘ₗ cut d v)
    ∃ k : ℕ, (next^[k] (a,R • LinearMap.id)).1 ∈ K ∧
      (k : ℝ)+1 ≤ 2*d*((d : ℝ)+1)*log (R/r)+1 := by
  intro next
  let p := fun k : ℕ => next^[k] (a,R • LinearMap.id)
  let t := -1/(2*((d : ℝ)+1))
  let V := μ (Metric.ball (0 : E) 1)
  have run (k : ℕ) (fail : ∀ i < k, (p i).1 ∉ K) :
      LinearMap.det (p k).2 ≠ 0 ∧ K ⊆ ell (p k).1 (p k).2 ∧
      μ (ell (p k).1 (p k).2) ≤ ENNReal.ofReal (exp (k*t)*R^d) * V := by
    induction k with
    | zero =>
      change LinearMap.det (R • (LinearMap.id : E →ₗ[ℝ] E)) ≠ 0 ∧ K ⊆ ell a (R • LinearMap.id) ∧
        μ (ell a (R • LinearMap.id)) ≤ _
      refine ⟨by simp [det_smul,hR.ne'],?_,?_⟩
      · intro x hx
        have h := outside hx
        rw [Metric.mem_closedBall,dist_eq_norm] at h
        refine ⟨R⁻¹ • (x-a),?_,by simp [inv_smul_smul₀ hR.ne']⟩
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
        exact (inv_mul_le_iff₀ hR).mpr (by simpa using h)
      · rw [volumeFormula,det_smul,dim]
        simp [V,abs_of_pos hR]
    | succ k ih =>
      obtain ⟨nz,sub,bound⟩ := ih (fun i hi => fail i (by omega))
      obtain ⟨ng,sep⟩ := oracle _ (fail k (by omega))
      obtain ⟨_,_,nb,contain,vol⟩ := shrink μ _ _ _ nz ng hd dim
      rw [show p (k+1) = next (p k) from Function.iterate_succ_apply' _ _ _]
      refine ⟨nb,fun x hx => contain x (sub hx) (sep x hx),vol.trans ?_⟩
      apply (mul_le_mul_right bound (ENNReal.ofReal (exp t))).trans
      rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,← exp_add]
      exact le_of_eq (by rw [Nat.cast_succ,add_mul,one_mul,add_comm t])
  have limit (k : ℕ) (fail : ∀ i < k, (p i).1 ∉ K) :
      (k : ℝ) ≤ 2*d*((d : ℝ)+1)*log (R/r) := by
    obtain ⟨_,sub,bound⟩ := run k fail
    have low := (measure_mono (inside.trans sub) (μ := μ)).trans bound
    rw [Measure.addHaar_closedBall μ _ hr.le,dim] at low
    have vp : 0 < V.toReal := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne' (measure_ball_lt_top.ne)
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne) low
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
    have realBound := le_of_mul_le_mul_right h vp
    have logs := log_le_log (by positivity) realBound
    rw [log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow] at logs
    rw [log_div hR.ne' hr.ne']
    unfold t at logs
    field_simp at logs
    linarith
  by_contra! h
  have fail (i : ℕ) : (p i).1 ∉ K := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have z := h i hi
      linarith [limit i ih]
  obtain ⟨k,hk⟩ := exists_nat_gt (2*d*((d : ℝ)+1)*log (R/r))
  exact hk.not_ge (limit k (fun i _ => fail i))
end


/-- ana.optimisation.ellipsoid.proof, membership with displacement Q y and inverse image y. -/
theorem inverseForm (A : E →ₗ[ℝ] E) (ha : LinearMap.det A ≠ 0) (a y : E) :
    a + Q A y ∈ ell a A ↔ ⟪Q A y,y⟫ ≤ 1 := by
  have inj : Function.Injective A := (A.equivOfDetNeZero ha).injective
  change a + Q A y - a ∈ A '' Metric.closedBall 0 1 ↔ _
  rw [add_sub_cancel_left,Q,← adjoint_inner_right,real_inner_self_eq_norm_sq,
    show A (adjoint A y) ∈ A '' Metric.closedBall 0 1 ↔ adjoint A y ∈ Metric.closedBall 0 1 from
      ⟨fun ⟨z,hz,e⟩ => inj e ▸ hz, fun h => ⟨_,h,rfl⟩⟩,Metric.mem_closedBall,dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg (adjoint A y)]

/-- ana.optimisation.ellipsoid.proof, reduction from a general positive definite shape. -/
theorem frame (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric) (pos : ∀ x ≠ 0, 0 < ⟪x,T x⟫) :
    Function.Bijective T ∧ ∃ A : E →ₗ[ℝ] E, LinearMap.det A ≠ 0 ∧ ∀ x, T x = Q A x := by
  have nz : LinearMap.det T ≠ 0 := by
    rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,isUnit_iff_ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra ne
    have h := pos x ne
    rw [mem_ker.mp hx,inner_zero_right] at h
    exact lt_irrefl _ h
  let b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := sym.eigenvectorBasis rfl
  let l : Fin (finrank ℝ E) → ℝ := sym.eigenvalues rfl
  let A : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => √(l i) • b i)
  have actA (i) : A (b i) = √(l i) • b i  := by
    have h := b.toBasis.constr_basis ℝ (fun j => √(l j) • b j) i
    rw [b.coe_toBasis] at h
    exact h
  have adj (i) : adjoint A (b i) = √(l i) • b i := by
    apply b.repr.injective
    ext j : 1
    rw [b.repr_apply_apply,b.repr_apply_apply,adjoint_inner_right,actA,
      real_inner_smul_left,real_inner_smul_right,b.inner_eq_ite]
    split_ifs with h
    · rw [h]
    · simp
  have eq : T = A ∘ₗ adjoint A := by
    apply b.toBasis.ext
    intro i
    rw [b.coe_toBasis,comp_apply]
    have ev : T (b i) = l i • b i := sym.apply_eigenvectorBasis rfl i
    have h := pos (b i) (by intro e; simpa [e] using b.norm_eq_one i)
    rw [ev,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one] at h
    rw [ev,adj,map_smul,actA,smul_smul,Real.mul_self_sqrt h.le]
  refine ⟨(T.equivOfDetNeZero nz).bijective,A,?_,fun x => DFunLike.congr_fun eq x⟩
  rw [eq,det_comp] at nz
  exact left_ne_zero_of_mul nz
