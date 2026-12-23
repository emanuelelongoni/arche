import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace Arche.Lessons.GaussianVectors.Maxwell
open Shared
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Condition (1): the law of `X` is invariant under every orthogonal matrix. -/
def Round {n : ℕ} (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop :=
  ∀ O : Matrix (Fin n) (Fin n) ℝ, O * Oᵀ = 1 →
    P.map (fun ω => O *ᵥ fun i => X i ω) = P.map fun ω i => X i ω

omit [IsProbabilityMeasure P] in
/-- One coordinate of `O X` has the law of the same coordinate of `X`. -/
lemma Round.coordinate {n : ℕ} {X : Fin n → Ω → ℝ} (h : Round P X) (mX : ∀ i, Measurable (X i))
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1) (i : Fin n) :
    P.map (fun ω => O i ⬝ᵥ fun j => X j ω) = P.map (X i) := by
  have m : Measurable fun ω i => X i ω := measurable_pi_iff.mpr mX
  have := congrArg (Measure.map fun x : Fin n → ℝ => x i) (h O hO)
  have mO : Measurable fun ω => O *ᵥ fun i => X i ω := (measurable_mulVec O).comp m
  rwa [Measure.map_map (by fun_prop) mO,Measure.map_map (by fun_prop) m] at this

omit [IsProbabilityMeasure P] in
/-- Step 1: exchanging two coordinates shows that all `X i` have one law. -/
lemma sameLaw {n : ℕ} {X : Fin n → Ω → ℝ} (h : Round P X) (mX : ∀ i, Measurable (X i))
    (i j : Fin n) : P.map (X i) = P.map (X j) := by
  let O : Matrix (Fin n) (Fin n) ℝ := (Equiv.swap i j).permMatrix ℝ
  have hO : O * Oᵀ = 1 := by
    simp only [O,Matrix.transpose_permMatrix,← Matrix.permMatrix_mul]
    simp
  have := h.coordinate mX hO i
  rw [← this]
  congr 1; funext ω
  simp [O,PEquiv.toMatrix,dotProduct]

/-- Step 1: `-I` is orthogonal, so the characteristic function is a mean of cosines. -/
lemma cosine {n : ℕ} {X : Fin n → Ω → ℝ} (h : Round P X) (mX : ∀ i, Measurable (X i))
    (i : Fin n) (t : ℝ) : charFun (P.map (X i)) t = ((∫ ω, Real.cos (t*X i ω) ∂P : ℝ) : ℂ) := by
  have neg : P.map (fun ω => -X i ω) = P.map (X i) := by
    have := h.coordinate mX (O := -1) (by simp) i
    simpa [dotProduct,Matrix.one_apply] using this
  have val (Z : Ω → ℝ) (mZ : Measurable Z) : charFun (P.map Z) t =
      ((∫ ω, Real.cos (t*Z ω) ∂P : ℝ) : ℂ)+((∫ ω, Real.sin (t*Z ω) ∂P : ℝ) : ℂ)*Complex.I := by
    rw [charFun_apply_real,integral_map mZ.aemeasurable (by fun_prop),← integral_complex_ofReal,
      ← integral_complex_ofReal,← integral_mul_const,← integral_add]
    · congr 1; funext ω
      rw [← Complex.ofReal_mul,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
    · apply Integrable.of_bound (by fun_prop) 1
      exact Eventually.of_forall fun ω => by
        rw [Complex.norm_real]; exact Real.abs_cos_le_one _
    · apply Integrable.of_bound (by fun_prop) 1
      exact Eventually.of_forall fun ω => by
        rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]; exact Real.abs_sin_le_one _
  have a := val _ (mX i)
  have b := val _ (mX i).neg
  simp only [Pi.neg_apply,mul_neg,Real.cos_neg,Real.sin_neg,integral_neg] at b
  change charFun (P.map fun ω => -X i ω) t = _ at b
  rw [neg,a] at b
  have zero : ((∫ ω, Real.sin (t*X i ω) ∂P : ℝ) : ℂ)*Complex.I = 0 := by
    push_cast at b ⊢
    linear_combination b/2
  rw [a,zero,add_zero]

/-- Step 2: a rotation of the first two coordinates. -/
def rotation (m : ℕ) (c s : ℝ) : Matrix (Fin (2+m)) (Fin (2+m)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks !![c,s;-s,c] 0 0 1)

lemma rotation_orthogonal (m : ℕ) {c s : ℝ} (h : c^2+s^2 = 1) :
    rotation m c s * (rotation m c s)ᵀ = 1 := by
  have two : !![c,s;-s,c] * !![c,s;-s,c]ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> linarith
  simp only [rotation,reindex_apply,transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,
    fromBlocks_multiply]
  rw [two]; simp

lemma rotation_row (m : ℕ) (c s : ℝ) (x : Fin (2+m) → ℝ) :
    rotation m c s (finSumFinEquiv (.inl 0)) ⬝ᵥ x =
      c*x (finSumFinEquiv (.inl 0))+s*x (finSumFinEquiv (.inl 1)) := by
  rw [dotProduct,← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp [rotation,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]

omit [IsProbabilityMeasure P] in
/-- Step 2: the equation `φ(s)φ(t) = φ(√(s²+t²))`. -/
lemma equation {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (h : Round P X)
    (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X P) (i : Fin n) (s t : ℝ) :
    charFun (P.map (X i)) s * charFun (P.map (X i)) t = charFun (P.map (X i)) √(s^2+t^2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let a : Fin (2+m) := finSumFinEquiv (.inl 0)
  let b : Fin (2+m) := finSumFinEquiv (.inl 1)
  have ab : a ≠ b := by simp [a,b,-finSumFinEquiv_apply_left]
  set r := √(s^2+t^2) with hr
  have rr : r^2 = s^2+t^2 := Real.sq_sqrt (by positivity)
  obtain ⟨c,d,one,es,et⟩ : ∃ c d : ℝ, c^2+d^2 = 1 ∧ s = r*c ∧ t = r*d := by
    by_cases h0 : r = 0
    · have : s^2+t^2 = 0 := by rw [← rr,h0]; ring
      exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg s,sq_nonneg t],by
        nlinarith [sq_nonneg s,sq_nonneg t]⟩
    · refine ⟨s/r,t/r,?_,by field_simp,by field_simp⟩
      rw [div_pow,div_pow,← add_div,← rr,div_self (pow_ne_zero 2 h0)]
  have law := h.coordinate mX (rotation_orthogonal m one) a
  simp only [a,rotation_row] at law
  change P.map (fun ω => c*X a ω+d*X b ω) = P.map (X a) at law
  have ma := mX a
  have mb := mX b
  rw [sameLaw h mX i a]
  conv_lhs => rw [show charFun (P.map (X a)) t = charFun (P.map (X b)) t by rw [sameLaw h mX a b]]
  have right : charFun (P.map (X a)) r =
      ∫ ω, Complex.exp (s*X a ω*Complex.I)*Complex.exp (t*X b ω*Complex.I) ∂P := by
    rw [← law,charFun_apply_real,integral_map (by fun_prop) (by fun_prop)]
    congr 1; funext ω
    rw [← Complex.exp_add,es,et]
    push_cast; ring_nf
  rw [right,charFun_apply_real,charFun_apply_real,integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  exact ((ind.indepFun ab).integral_comp_mul_comp
    (f := fun x : ℝ => Complex.exp (s*x*Complex.I))
    (g := fun x : ℝ => Complex.exp (t*x*Complex.I)) (mX a).aemeasurable (mX b).aemeasurable
    (by fun_prop) (by fun_prop)).symm

/-- Step 3: a continuous function with `F(u+v) = F(u)F(v)`, `F(0) = 1`, `|F| ≤ 1` on `[0,∞)`
is `exp(-c u)` with `c ≥ 0`. -/
lemma solve {F : ℝ → ℝ} (cont : Continuous F) (zero : F 0 = 1) (le : ∀ u, |F u| ≤ 1)
    (mul : ∀ u v, 0 ≤ u → 0 ≤ v → F (u+v) = F u * F v) :
    ∃ c, 0 ≤ c ∧ ∀ u, 0 ≤ u → F u = Real.exp (-(c*u)) := by
  have pow (u : ℝ) (hu : 0 ≤ u) (k : ℕ) : F u = F ((1/2)^k*u)^2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih,show (1/2:ℝ)^k*u = (1/2)^(k+1)*u+(1/2)^(k+1)*u by ring,
        mul _ _ (by positivity) (by positivity),← pow_two,← pow_mul,pow_succ' 2 k]
  have pos (u : ℝ) (hu : 0 ≤ u) : 0 < F u := by
    have lim : Tendsto (fun k : ℕ => F ((1/2)^k*u)) atTop (𝓝 1) := by
      have : Tendsto (fun k : ℕ => (1/2:ℝ)^k*u) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num)).mul_const u
      have := (cont.tendsto 0).comp this
      rwa [zero] at this
    obtain ⟨k,hk⟩ := (lim.eventually_const_lt one_pos).exists
    rw [pow u hu k]; positivity
  let l (u : ℝ) := -Real.log (F u)
  have nonneg (u : ℝ) : 0 ≤ l u := by
    have := Real.log_nonpos (abs_nonneg _) (le u)
    rw [Real.log_abs] at this
    simp only [l]; linarith
  have add (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : l (u+v) = l u+l v := by
    simp only [l]
    rw [mul u v hu hv,Real.log_mul (pos u hu).ne' (pos v hv).ne']; ring
  have nat (u : ℝ) (hu : 0 ≤ u) (n : ℕ) : l (n*u) = n*l u := by
    induction n with
    | zero => simp [l,zero]
    | succ n ih => push_cast; rw [add_mul,one_mul,add _ _ (by positivity) hu,ih]; ring
  have rat (a b : ℕ) (hb : 0 < b) : l (a/b) = a/b*l 1 := by
    have hb' : (b:ℝ) ≠ 0 := by positivity
    have e := nat (a/b) (by positivity) b
    rw [mul_div_cancel₀ _ hb'] at e
    have f := nat 1 (by norm_num) a
    rw [mul_one] at f
    field_simp
    linarith
  have real (u : ℝ) (hu : 0 ≤ u) : l u = u*l 1 := by
    have q : Tendsto (fun n : ℕ => (⌊u*n⌋₊:ℝ)/n) atTop (𝓝 u) :=
      (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop
    have cl : ContinuousAt l u := (cont.continuousAt.log (pos u hu).ne').neg
    apply tendsto_nhds_unique (cl.tendsto.comp q)
    apply (q.mul_const (l 1)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (rat _ n hn).symm
  refine ⟨l 1,nonneg 1,fun u hu => ?_⟩
  rw [mul_comm,← real u hu]
  simp [l,Real.exp_log (pos u hu)]

/-- Steps 1 to 3: (1) implies (2). -/
lemma forward {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (mX : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (h : Round P X) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ i, P.map (X i) = gaussianReal 0 (.mk (σ^2) (sq_nonneg σ)) := by
  let o : Fin n := ⟨0,by omega⟩
  have mo := mX o
  let g (t : ℝ) := ∫ ω, Real.cos (t*X o ω) ∂P
  have hg (t : ℝ) : charFun (P.map (X o)) t = (g t : ℂ) := cosine h mX o t
  have cg : Continuous g := by
    apply continuous_of_dominated (bound := fun _ => 1)
    · intro t; fun_prop
    · intro t; exact Eventually.of_forall fun ω => Real.abs_cos_le_one _
    · exact integrable_const _
    · exact Eventually.of_forall fun ω => by fun_prop
  have eq (s t : ℝ) : g s*g t = g √(s^2+t^2) := by
    have := equation hn h mX ind o s t
    rw [hg,hg,hg] at this
    exact_mod_cast this
  have bound (t : ℝ) : |g t| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
      (Eventually.of_forall fun ω =>
        (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one (t*X o ω)))
    simpa using this
  obtain ⟨c,hc,sol⟩ := solve (F := fun u => g √u) (cg.comp Real.continuous_sqrt) (by simp [g])
    (fun u => bound _) fun u v hu hv => by
      rw [eq,Real.sq_sqrt hu,Real.sq_sqrt hv]
  refine ⟨√(2*c),Real.sqrt_nonneg _,fun i => ?_⟩
  rw [sameLaw h mX i o]
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mo.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  have even : g t = Real.exp (-(c*t^2)) := by
    rw [← sol _ (sq_nonneg t),Real.sqrt_sq_eq_abs]
    rcases abs_choice t with e|e <;> rw [e]
    simp [g]
  rw [hg,even,charFun_gaussianReal]
  have : ((NNReal.mk (√(2*c)^2) (sq_nonneg _) : ℝ) : ℂ) = 2*c := by
    rw [NNReal.coe_mk,Real.sq_sqrt (by positivity)]; push_cast; rfl
  rw [this]
  push_cast; ring_nf

/-- Step 4: (2) implies (1). -/
lemma backward {n : ℕ} {X : Fin n → Ω → ℝ} (mX : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) {σ : ℝ} (h : ∀ i, P.map (X i) = gaussianReal 0 (.mk (σ^2) (sq_nonneg σ))) :
    Round P X := by
  intro O hO
  have law : P.map (fun ω i => X i ω) = (stdLaw (Fin n)).map
      fun z => 0+(σ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (mX i).aemeasurable).mp ind]
    have one (i : Fin n) : (gaussianReal 0 1).map (σ*·) = P.map (X i) := by
      rw [h,gaussianReal_map_const_mul,mul_zero,mul_one]
    simp_rw [← one]
    rw [← Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1) (f := fun _ z => σ*z)
      fun i => by fun_prop]
    congr 1; funext z i
    simp [smul_mulVec]
  have g : IsGauss 0 (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (P.map fun ω i => X i ω) := by
    rw [law]
    have := Vector.of_std (0 : Fin n → ℝ) (σ • (1 : Matrix (Fin n) (Fin n) ℝ))
    simpa [smul_smul,pow_two] using this
  have r := Vector.linear g 0 O
  rw [Measure.map_map (by fun_prop) (measurable_pi_iff.mpr mX)] at r
  refine Vector.unique (C := σ^2 • 1) (μ := 0) ?_ g
  simpa [hO,Function.comp_def] using r

/-- prob.gaussian.maxwell.proof. The equivalence for `n ≥ 2` independent real variables, the
meaning of `σ = 0`, and what condition (1) says for `n = 1`. -/
theorem maxwell :
    (∀ (n : ℕ) (X : Fin n → Ω → ℝ), 2 ≤ n → (∀ i, Measurable (X i)) → iIndepFun X P →
      ((∀ O ∈ orthogonalGroup (Fin n) ℝ,
          P.map (fun ω => O *ᵥ fun i => X i ω) = P.map fun ω i => X i ω) ↔
        ∃ σ : ℝ, 0 ≤ σ ∧ ∀ i, P.map (X i) = gaussianReal 0 (.mk (σ^2) (sq_nonneg σ)))) ∧
    (∀ Z : Ω → ℝ, Measurable Z →
      (P.map Z = gaussianReal 0 (.mk (0^2) (sq_nonneg 0)) ↔ ∀ᵐ ω ∂P, Z ω = 0)) ∧
    (∀ X : Fin 1 → Ω → ℝ, (∀ i, Measurable (X i)) →
      ((∀ O ∈ orthogonalGroup (Fin 1) ℝ,
          P.map (fun ω => O *ᵥ fun i => X i ω) = P.map fun ω i => X i ω) ↔
        P.map (X 0) = P.map fun ω => -X 0 ω)) := by
  have conv {n : ℕ} (X : Fin n → Ω → ℝ) : (∀ O ∈ orthogonalGroup (Fin n) ℝ,
      P.map (fun ω => O *ᵥ fun i => X i ω) = P.map fun ω i => X i ω) ↔ Round P X :=
    forall_congr' fun O => by rw [mem_orthogonalGroup_iff]
  refine ⟨fun n X hn mX ind => ?_,fun Z mZ => ?_,fun X mX => ?_⟩
  · rw [conv]
    exact ⟨forward hn mX ind,fun ⟨σ,_,h⟩ => backward mX ind h⟩
  · have z : gaussianReal 0 (.mk (0^2) (sq_nonneg 0)) = Measure.dirac 0 := by
      rw [show NNReal.mk (0^2) (sq_nonneg 0) = 0 from NNReal.eq (by simp),gaussianReal_zero_var]
    rw [z]
    constructor
    · intro h
      have : ∀ᵐ x ∂P.map Z, x = 0 := by rw [h]; exact (ae_dirac_iff (measurableSet_singleton 0)).mpr rfl
      exact ae_of_ae_map mZ.aemeasurable this
    · intro h
      rw [Measure.map_congr (show Z =ᵐ[P] fun _ => 0 from h)]; simp
  · rw [conv]
    constructor
    · intro h
      have := h.coordinate mX (O := -1) (by simp) 0
      simpa [dotProduct,Matrix.one_apply,eq_comm] using this
    · intro h O hO
      have e : O 0 0 = 1 ∨ O 0 0 = -1 := by
        have := congrFun (congrFun hO 0) 0
        simpa [Matrix.mul_apply,mul_self_eq_one_iff] using this
      have fn (Z : Ω → ℝ) (mZ : Measurable Z) : P.map (fun ω (_ : Fin 1) => Z ω) =
          (P.map Z).map fun z _ => z := by
        rw [Measure.map_map (by fun_prop) mZ]; rfl
      have l : (fun ω => O *ᵥ fun i => X i ω) = fun ω _ => O 0 0*X 0 ω := by
        funext ω i; fin_cases i; simp [mulVec,dotProduct]
      have r : (fun ω i => X i ω) = fun ω (_ : Fin 1) => X 0 ω := by
        funext ω i; fin_cases i; rfl
      rw [l,r]
      rcases e with e|e <;> rw [e]
      · simp
      · simp only [neg_mul,one_mul]
        have := fn (fun ω => -X 0 ω) (mX 0).neg
        rw [this,fn _ (mX 0),h]
end
end Arche.Lessons.GaussianVectors.Maxwell
