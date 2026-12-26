import Arche.Lessons.Next.N14Ergodic.ArcsUniformly

open Filter Topology Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Tower
open ArcsUniformly Arche.Lessons.Ergodic.InvariantMean

/-- The torus with the coordinates `0, …, n`; the text calls it `X_k` with `k = n+1`. -/
abbrev X (n : ℕ) := Fin (n+1) → S

/-- `T(x₁,…,x_k) = (x₁+α, x₂+q₂x₁+β₂, …, x_k+q_k x_{k-1}+β_k)`. The numbers `q₂, …, q_k` and
`β₂, …, β_k` are here `q 0, …, q (n-1)` and `β 0, …, β (n-1)`. -/
def tower (α : ℝ) {n : ℕ} (q : Fin n → ℤ) (β : Fin n → ℝ) : C(X n, X n) where
  toFun x := Fin.cons (x 0 + (α:S)) fun i => x i.succ + q i • x i.castSucc + (β i : S)
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop

variable {α : ℝ} {n : ℕ}

lemma tower_zero (q : Fin n → ℤ) (β : Fin n → ℝ) (x : X n) :
    tower α q β x 0 = x 0 + (α:S) := rfl
lemma tower_succ (q : Fin n → ℤ) (β : Fin n → ℝ) (x : X n) (i : Fin n) :
    tower α q β x i.succ = x i.succ + q i • x i.castSucc + (β i : S) := rfl

/-- The product of the lengths. -/
def vol (n : ℕ) : Measure (X n) := Measure.pi fun _ => AddCircle.haarAddCircle
instance : IsProbabilityMeasure (vol n) := by unfold vol; infer_instance
instance : (vol n).IsAddHaarMeasure := by unfold vol; infer_instance

lemma intOf {F : Type*} [NormedAddCommGroup F] (g : C(X n, F)) :
    Integrable g (vol n) :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral over all coordinates, as an integral over the cube in `ℝ^k`. -/
lemma cube (f : X n → ℝ) : ∫ x, f x ∂vol n =
    ∫ y in {y : Fin (n+1) → ℝ | ∀ i, y i ∈ Set.Ioc (0:ℝ) 1}, f (fun i => (y i : S)) := by
  have := UnitAddTorus.integral_preimage f (fun _ => (0:ℝ))
  simp only [zero_add] at this
  exact this

/-! ### Complex values and step 1 -/

variable {Y : Type*} [TopologicalSpace Y]
def reC (g : C(Y,ℂ)) : C(Y,ℝ) := ⟨fun x => (g x).re, by fun_prop⟩
def imC (g : C(Y,ℂ)) : C(Y,ℝ) := ⟨fun x => (g x).im, by fun_prop⟩
def sq (g : C(Y,ℂ)) : C(Y,ℝ) := ⟨fun x => ‖g x‖^2, by fun_prop⟩

/-- `I(u+iv) = I(u) + i I(v)`. -/
def ext (I : C(Y,ℝ) →ₗ[ℝ] ℝ) : C(Y,ℂ) →ₗ[ℂ] ℂ where
  toFun g := I (reC g) + I (imC g) * Complex.I
  map_add' g h := by
    have a : reC (g+h) = reC g + reC h := by ext x; simp [reC]
    have b : imC (g+h) = imC g + imC h := by ext x; simp [imC]
    rw [a, b, map_add, map_add]; push_cast; ring
  map_smul' c g := by
    have a : reC (c•g) = c.re • reC g - c.im • imC g := by ext x; simp [reC, imC]
    have b : imC (c•g) = c.re • imC g + c.im • reC g := by ext x; simp [reC, imC]
    rw [a, b, map_sub, map_add]
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    apply Complex.ext <;> simp

lemma ext_apply (I : C(Y,ℝ) →ₗ[ℝ] ℝ) (g : C(Y,ℂ)) :
    ext I g = I (reC g) + I (imC g) * Complex.I := rfl

/-- Step 1: `|I(g)|² ≤ I(|g|²)`, from `0 ≤ I(|g-w|²)` with `w = I(g)`. -/
lemma schwarz {I : C(Y,ℝ) →ₗ[ℝ] ℝ} (h1 : I 1 = 1) (hp : ∀ f, 0 ≤ f → 0 ≤ I f) (g : C(Y,ℂ)) :
    ‖ext I g‖^2 ≤ I (sq g) := by
  set a := I (reC g) with ha
  set b := I (imC g) with hb
  have nn : ‖ext I g‖^2 = a^2 + b^2 := by
    rw [ext_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have p := hp (sq (g - ContinuousMap.const Y (ext I g))) (fun x => by
    change 0 ≤ ‖_‖^2; positivity)
  have e : sq (g - ContinuousMap.const Y (ext I g)) =
      sq g - (2*a) • reC g - (2*b) • imC g + (a^2+b^2) • (1 : C(Y,ℝ)) := by
    ext x
    change ‖g x - (a + b * Complex.I)‖^2 =
      ‖g x‖^2 - 2*a*(g x).re - 2*b*(g x).im + (a^2+b^2)*1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp; ring
  rw [e, map_add, map_sub, map_sub] at p
  simp only [map_smul, smul_eq_mul, h1, ← ha, ← hb] at p
  rw [nn]; linarith

variable [CompactSpace Y]
/-- An extended mean changes by at most `ε` if the function changes by at most `ε`. -/
lemma ext_bound {I : C(Y,ℝ) →ₗ[ℝ] ℝ} (h1 : I 1 = 1) (hp : ∀ f, 0 ≤ f → 0 ≤ I f) (g : C(Y,ℂ)) :
    ‖ext I g‖ ≤ ‖g‖ := by
  have a := schwarz h1 hp g
  have b := hp (‖g‖^2 • (1 : C(Y,ℝ)) - sq g) (fun x => by
    change 0 ≤ ‖g‖^2*1 - ‖g x‖^2
    have := pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm x) 2
    linarith)
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one] at b
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-! ### Waves -/

lemma e_add (m : ℤ) (s t : S) :
    AddCircle.fourier m (s+t) = AddCircle.fourier m s * AddCircle.fourier m t := by
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
lemma e_norm (m : ℤ) (s : S) : ‖(AddCircle.fourier m s : ℂ)‖ = 1 := Circle.norm_coe _
lemma e_mul (m l : ℤ) (s : S) :
    AddCircle.fourier m (l • s) = AddCircle.fourier (m*l) s := by
  simp only [AddCircle.fourier_apply, mul_smul]

lemma wave_norm (m : Fin (n+1) → ℤ) (x : X n) : ‖mFourier m x‖ = 1 := by
  change ‖∏ i, AddCircle.fourier (m i) (x i)‖ = 1
  rw [norm_prod]; simp only [e_norm, prod_const_one]

/-- The point with the coordinate `t` at the place `i` and `0` elsewhere. -/
abbrev at' (i : Fin (n+1)) (t : S) : X n := Pi.single i t

lemma wave_shift (m : Fin (n+1) → ℤ) (x : X n) (i : Fin (n+1)) (t : S) :
    mFourier m (x + at' i t) = mFourier m x * AddCircle.fourier (m i) t := by
  change ∏ l, AddCircle.fourier (m l) (x l + at' i t l) = (∏ l, AddCircle.fourier (m l) (x l)) * _
  simp_rw [e_add, prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp [at']
  · intro l _ h; simp [at', h]
  · simp

/-- If `G` is a wave with the frequency `N ≠ 0` in one coordinate, its integral is `0`. -/
lemma integral_zero {G : X n → ℂ} {i : Fin (n+1)} {N : ℤ} (hN : N ≠ 0)
    (h : ∀ x t, G (x + at' i t) = G x * AddCircle.fourier N t) : ∫ x, G x ∂vol n = 0 := by
  obtain ⟨t,ht⟩ : ∃ t : S, AddCircle.fourier N t = -1 := by
    refine ⟨((1/2/N : ℝ) : S), ?_⟩
    have := AddCircle.fourier_add_half_inv_index (T := 1) hN Fact.out (0:S)
    simpa [div_eq_mul_inv, mul_comm] using this
  have a := integral_add_right_eq_self (μ := vol n) G (at' i t)
  simp_rw [h, ht, mul_neg, mul_one, integral_neg] at a
  exact self_eq_neg.mp a.symm

/-! ### The floor below -/

/-- `X_k → X_{k-1}` forgets the last coordinate. -/
def proj (n : ℕ) : C(X (n+1), X n) := ⟨fun x => Fin.init x, by unfold Fin.init; fun_prop⟩
/-- The point over `y` with the last coordinate `0`. -/
def lift (n : ℕ) : C(X n, X (n+1)) := ⟨fun y => Fin.snoc y (0:S), by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; fun_prop
  | cast i => simp only [Fin.snoc_castSucc]; fun_prop⟩

lemma proj_lift (y : X n) : proj n (lift n y) = y := Fin.init_snoc (α := fun _ => S) _ _

lemma decompose (x : X (n+1)) :
    x = lift n (proj n x) + at' (Fin.last _) (x (Fin.last _)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [lift, at']
  | cast i => simp [lift, at', proj, Fin.init, (Fin.castSucc_lt_last i).ne]

lemma lift_shift (y : X n) (t : S) (i : Fin (n+1)) :
    lift n (y + at' i t) = lift n y + at' i.castSucc t := by
  funext l
  induction l using Fin.lastCases with
  | last => simp [lift, at', (Fin.castSucc_lt_last i).ne']
  | cast l =>
    by_cases h : l = i
    · subst h; simp [lift, at']
    · simp [lift, at', h]

lemma proj_preserves : MeasurePreserving (proj n) (vol (n+1)) (vol n) := by
  let p : X (n+1) →+ X n := { toFun := proj n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact AddMonoidHom.measurePreserving (f := p) (proj n).continuous
    (fun y => ⟨lift n y, proj_lift y⟩) (by rw [measure_univ, measure_univ])

variable (q : Fin (n+1) → ℤ) (β : Fin (n+1) → ℝ)

lemma proj_tower (x : X (n+1)) : proj n (tower α q β x) =
    tower α (Fin.init q) (Fin.init β) (proj n x) := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

/-- On functions of the first `k-1` coordinates an invariant mean is an invariant mean of the
map of `X_{k-1}`. -/
def down (I : C(X (n+1),ℝ) →ₗ[ℝ] ℝ) : C(X n,ℝ) →ₗ[ℝ] ℝ where
  toFun f := I (f.comp (proj n))
  map_add' f g := I.map_add (f.comp (proj n)) (g.comp (proj n))
  map_smul' c f := I.map_smul c (f.comp (proj n))

lemma down_mean {I} (hi : Mean (tower α q β) I) :
    Mean (tower α (Fin.init q) (Fin.init β)) (down I) := by
  refine ⟨hi.1, fun f hf => hi.2.1 _ fun x => hf _, fun f => ?_⟩
  refine Eq.trans ?_ (hi.2.2 (f.comp (proj n)))
  change I _ = I _
  congr 1
  ext x
  exact congrArg f (proj_tower q β x).symm

/-! ### Step 2: the iterates -/

/-- A turn `t` of the last coordinate stays as it is. -/
lemma iterate_last (j : ℕ) (x : X (n+1)) (t : S) :
    (tower α q β)^[j] (x + at' (Fin.last _) t) = (tower α q β)^[j] x + at' (Fin.last _) t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    generalize (tower α q β)^[j] x = y
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · have : at' (Fin.last (n+1)) t 0 = 0 := by simp [at', Fin.ext_iff]
      simp only [tower_zero, Pi.add_apply, this, add_zero]
    · have : at' (Fin.last (n+1)) t l.castSucc = 0 := by simp [at', (Fin.castSucc_lt_last l).ne]
      simp only [tower_succ, Pi.add_apply, this, add_zero]; abel

/-- A turn `t` of the coordinate before the last turns the last one by `j q_k t`. -/
lemma iterate_before (j : ℕ) (x : X (n+1)) (t : S) :
    (tower α q β)^[j] (x + at' (Fin.last n).castSucc t) = (tower α q β)^[j] x +
      at' (Fin.last n).castSucc t + at' (Fin.last _) ((j * q (Fin.last n)) • t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    generalize (tower α q β)^[j] x = y
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · have : at' (Fin.last (n+1)) ((j * q (Fin.last n)) • t) 0 = 0 := by
        simp [at', Fin.ext_iff]
      have h2 : at' (Fin.last (n+1)) (((j+1:ℕ) * q (Fin.last n)) • t) 0 = 0 := by
        simp [at', Fin.ext_iff]
      simp only [tower_zero, Pi.add_apply, this, h2, add_zero]; abel
    · have a : at' (Fin.last (n+1)) ((j * q (Fin.last n)) • t) l.castSucc = 0 := by
        simp [at', (Fin.castSucc_lt_last l).ne]
      simp only [tower_succ, Pi.add_apply, a, add_zero]
      by_cases h : l = Fin.last n
      · subst h
        have b : at' (Fin.last n).castSucc t (Fin.last n).succ = 0 := by
          simp [at', Fin.ext_iff]
        rw [b, Fin.succ_last]
        simp only [at', Pi.single_eq_same]
        push_cast
        rw [add_mul, one_mul, add_smul, smul_add]; abel
      · have b : at' (Fin.last n).castSucc t l.castSucc = 0 := by simp [at', h]
        have c (s : S) : at' (Fin.last (n+1)) s l.succ = 0 := by
          have : l.succ ≠ Fin.last (n+1) := by rw [← Fin.succ_last]; simpa using h
          simp [at', this]
        rw [b, c, c]
        simp only [add_zero]; abel

/-- The formula of the text: the last coordinate of `T^j(x)` is `x_k + j q_k x_{k-1}` plus a
function of `x₁, …, x_{k-2}`, and the one before it is `x_{k-1}` plus such a function. -/
lemma coordinates (j : ℕ) : ∃ a b : (Fin n → S) → S, ∀ x : X (n+1),
    (tower α q β)^[j] x (Fin.last _) = x (Fin.last _) +
      (j * q (Fin.last n)) • x (Fin.last n).castSucc + a (Fin.init (Fin.init x)) ∧
    (tower α q β)^[j] x (Fin.last n).castSucc = x (Fin.last n).castSucc +
      b (Fin.init (Fin.init x)) := by
  let z (r : Fin n → S) : X (n+1) := lift n (Fin.snoc r (0:S) : X n)
  refine ⟨fun r => (tower α q β)^[j] (z r) (Fin.last _),
    fun r => (tower α q β)^[j] (z r) (Fin.last n).castSucc, fun x => ?_⟩
  have e : x = z (Fin.init (Fin.init x)) + at' (Fin.last n).castSucc (x (Fin.last n).castSucc) +
      at' (Fin.last _) (x (Fin.last _)) := by
    conv_lhs => rw [decompose x]
    congr 1
    rw [← lift_shift]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => simp [at', proj, Fin.init]
    | cast i => simp [at', proj, Fin.init, (Fin.castSucc_lt_last i).ne]
  have ne : (Fin.last n).castSucc ≠ Fin.last (n+1) := (Fin.castSucc_lt_last _).ne
  constructor
  · conv_lhs => rw [e, iterate_last, iterate_before]
    simp only [Pi.add_apply, at', Pi.single_eq_same, Pi.single_eq_of_ne ne.symm]
    abel
  · conv_lhs => rw [e, iterate_last, iterate_before]
    simp only [Pi.add_apply, at', Pi.single_eq_same, Pi.single_eq_of_ne ne]
    abel

/-- The member `f ∘ T^j` without the factor `e(m_k x_k)`, a function on `X_{k-1}`. -/
def member (α : ℝ) (m : Fin (n+2) → ℤ) (j : ℕ) : C(X n, ℂ) :=
  ((mFourier m).comp ⟨_, (tower α q β).continuous.iterate j⟩).comp (lift n)

lemma member_eq (m : Fin (n+2) → ℤ) (j : ℕ) (x : X (n+1)) :
    mFourier m ((tower α q β)^[j] x) =
      AddCircle.fourier (m (Fin.last _)) (x (Fin.last _)) * member q β α m j (proj n x) := by
  conv_lhs => rw [decompose x, iterate_last, wave_shift, mul_comm]
  rfl

lemma member_norm (m : Fin (n+2) → ℤ) (j : ℕ) (y : X n) : ‖member q β α m j y‖ = 1 :=
  wave_norm m _

/-- The member number `j` is a wave in `x_{k-1}` with the frequency `m_{k-1} + j q_k m_k`. -/
lemma member_shift (m : Fin (n+2) → ℤ) (j : ℕ) (y : X n) (t : S) :
    member q β α m j (y + at' (Fin.last n) t) = member q β α m j y *
      AddCircle.fourier (m (Fin.last n).castSucc + j * q (Fin.last n) * m (Fin.last _)) t := by
  change mFourier m ((tower α q β)^[j] (lift n (y + _))) = mFourier m ((tower α q β)^[j] (lift n y)) * _
  rw [lift_shift, iterate_before, wave_shift, wave_shift, e_mul, mul_assoc,
    AddCircle.fourier_add, mul_comm (m (Fin.last _))]

/-- `u = |A_n f|²` as a function of the first `k-1` coordinates. -/
def average (α : ℝ) (m : Fin (n+2) → ℤ) (N : ℕ) : C(X n, ℂ) :=
  (N:ℂ)⁻¹ • ∑ j ∈ range N, member q β α m j

/-- The integral of `u` is `1/N`. -/
lemma integral_average {m : Fin (n+2) → ℤ} (hq : q (Fin.last n) ≠ 0) (hm : m (Fin.last _) ≠ 0)
    {N : ℕ} (hN : 0 < N) : ∫ y, sq (average q β α m N) y ∂vol n = 1/N := by
  let F := member q β α m
  have cross (j l : ℕ) : ∫ y, F j y * conj (F l y) ∂vol n = if j = l then 1 else 0 := by
    split_ifs with h
    · subst h
      have (y : X n) : F j y * conj (F j y) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, member_norm]; simp
      simp [this]
    · apply integral_zero (i := Fin.last n)
        (N := (j - l : ℤ) * (q (Fin.last n) * m (Fin.last _)))
      · exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) (mul_ne_zero hq hm)
      · intro y t
        simp only [F, member_shift, map_mul, ← AddCircle.fourier_neg]
        rw [mul_mul_mul_comm, ← AddCircle.fourier_add]
        congr 3; ring
  have c : ((∫ y, sq (average q β α m N) y ∂vol n : ℝ) : ℂ) = 1/N := by
    rw [← integral_complex_ofReal]
    have e (y : X n) : ((sq (average q β α m N) y : ℝ) : ℂ) =
        ((N:ℂ)⁻¹)^2 * ∑ j ∈ range N, ∑ l ∈ range N, F j y * conj (F l y) := by
      change ((‖average q β α m N y‖^2 : ℝ) : ℂ) = _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have : average q β α m N y = (N:ℂ)⁻¹ * ∑ j ∈ range N, F j y := by
        simp [average, F]
      rw [this, map_mul, map_sum, map_inv₀, Complex.conj_natCast, mul_mul_mul_comm,
        sum_mul_sum]
      ring
    simp_rw [e]
    have i (j l) : Integrable (fun y => F j y * conj (F l y)) (vol n) :=
      intOf (⟨fun y => F j y * conj (F l y), by fun_prop⟩ : C(X n, ℂ))
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun l _ => i j l)]
    simp_rw [integral_finsetSum _ (fun l _ => i _ l), cross]
    have : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [sum_ite_eq, mem_range]
    rw [sum_congr rfl (fun j hj => ite_eq_left (mem_range.mp hj))]
    simp; field_simp
  exact Complex.ofReal_injective (by rw [c]; push_cast; rfl)

/-- `I(f) = 0` for a wave with `m_k ≠ 0`, if (a) holds for `k-1`. -/
lemma top_floor (hq : q (Fin.last n) ≠ 0) {I} (hi : Mean (tower α q β) I)
    (low : ∀ f, down I f = ∫ y, f y ∂vol n)
    {m : Fin (n+2) → ℤ} (hm : m (Fin.last _) ≠ 0) : ext I (mFourier m) = 0 := by
  have b (N : ℕ) (hN : 0 < N) : ‖ext I (mFourier m)‖^2 ≤ 1/N := by
    -- the average of f along the orbits
    let g : C(X (n+1), ℂ) := (N:ℂ)⁻¹ • ∑ j ∈ range N,
      (mFourier m).comp ⟨_, (tower α q β).continuous.iterate j⟩
    have r : reC g = A (tower α q β) N (reC (mFourier m)) := by
      ext x
      rw [A_apply, div_eq_inv_mul]
      simp [reC, g, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    have s : imC g = A (tower α q β) N (imC (mFourier m)) := by
      ext x
      rw [A_apply, div_eq_inv_mul]
      simp [imC, g, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    have same : ext I g = ext I (mFourier m) := by
      rw [ext_apply, ext_apply, r, s, fixed _ hi _ hN, fixed _ hi _ hN]
    have u : sq g = (sq (average q β α m N)).comp (proj n) := by
      ext x
      change ‖g x‖^2 = ‖average q β α m N (proj n x)‖^2
      have : g x = AddCircle.fourier (m (Fin.last _)) (x (Fin.last _)) *
          average q β α m N (proj n x) := by
        simp only [g, average, smul_apply, sum_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, member_eq, smul_eq_mul, ← mul_sum]
        ring
      rw [this, norm_mul, e_norm, one_mul]
    rw [← same, ← integral_average q β (α := α) hq hm hN, ← low]
    change _ ≤ I _
    rw [← u]
    exact schwarz hi.1 hi.2.1 g
  have z : ‖ext I (mFourier m)‖^2 ≤ 0 :=
    ge_of_tendsto tendsto_one_div_atTop_nhds_zero_nat (by
      filter_upwards [eventually_gt_atTop 0] with N hN using b N hN)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm z (by positivity)))

/-! ### Step 3 -/

/-- The integral, as a functional. -/
def lam (n : ℕ) : C(X n, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂vol n
  map_add' f g := integral_add (intOf f) (intOf g)
  map_smul' c _ := integral_const_mul c _

lemma lam_ext (g : C(X n, ℂ)) : ext (lam n) g = ∫ x, g x ∂vol n :=
  integral_re_add_im (intOf g)

/-- `k = 1`: the rotation. -/
lemma ground (hα : Irrational α) (q : Fin 0 → ℤ) (β : Fin 0 → ℝ) {I}
    (hi : Mean (tower α q β) I) : I = lam 0 := by
  let c : C(S, X 0) := ⟨fun t _ => t, by fun_prop⟩
  let ev : C(X 0, S) := ⟨fun x => x 0, by fun_prop⟩
  let R (I : C(X 0,ℝ) →ₗ[ℝ] ℝ) : C(S,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => I (f.comp ev)
      map_add' := fun f g => I.map_add (f.comp ev) (g.comp ev)
      map_smul' := fun r f => I.map_smul r (f.comp ev) }
  have mean {I} (hi : Mean (tower α q β) I) : Mean (rot α) (R I) :=
    ⟨hi.1, fun f hf => hi.2.1 _ fun x => hf _, fun f => hi.2.2 (f.comp ev)⟩
  have hl : Mean (tower α q β) (lam 0) := by
    refine ⟨by simp [lam], fun f hf => integral_nonneg fun x => hf x, fun f => ?_⟩
    have := integral_add_right_eq_self (μ := vol 0) f (fun _ => (α:S))
    refine Eq.trans ?_ this
    refine integral_congr_ae (.of_forall fun x => congrArg f ?_)
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  have eq := (rotation hα).1.unique (mean hi) (mean hl)
  ext f
  have := LinearMap.congr_fun eq (f.comp c)
  have e : (f.comp c).comp ev = f := by
    ext x
    change f (fun _ => x 0) = f x
    congr 1; funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  change I ((f.comp c).comp ev) = lam 0 ((f.comp c).comp ev) at this
  rwa [e] at this

/-- Every invariant mean is the integral, by induction on the number of circles. -/
lemma only (hα : Irrational α) : ∀ {n : ℕ} (q : Fin n → ℤ) (β : Fin n → ℝ), (∀ i, q i ≠ 0) →
    ∀ {I}, Mean (tower α q β) I → I = lam n := by
  intro n
  induction n with
  | zero => exact fun q β _ I hi => ground hα q β hi
  | succ n ih =>
    intro q β hq I hi
    have low := ih (Fin.init q) (Fin.init β) (fun i => hq _) (down_mean q β hi)
    -- the waves
    have waves (m : Fin (n+2) → ℤ) : ext I (mFourier m) = ext (lam (n+1)) (mFourier m) := by
      by_cases hm : m (Fin.last _) = 0
      · have e : mFourier m = (mFourier (Fin.init m)).comp (proj n) := by
          ext x
          change ∏ i, AddCircle.fourier (m i) (x i) = 
            ∏ i : Fin (n+1), AddCircle.fourier (m i.castSucc) (x i.castSucc)
          rw [Fin.prod_univ_castSucc, hm, AddCircle.fourier_zero, mul_one]
        have a : ext I (mFourier m) = ext (down I) (mFourier (Fin.init m)) := by rw [e]; rfl
        rw [a, low, lam_ext, lam_ext, e]
        have im := integral_map (μ := vol (n+1)) (proj_preserves (n := n)).measurable.aemeasurable
          (f := mFourier (Fin.init m)) (mFourier (Fin.init m)).continuous.aestronglyMeasurable
        rw [proj_preserves.map_eq] at im
        exact im
      · rw [top_floor q β (hq _) hi (fun f => LinearMap.congr_fun low f) hm, lam_ext]
        exact (integral_zero hm fun x t => wave_shift m x _ t).symm
    -- finite sums of waves are dense
    have l1 : lam (n+1) 1 = 1 := by simp [lam]
    have lp (f) (hf : 0 ≤ f) : 0 ≤ lam (n+1) f := integral_nonneg fun x => hf x
    have all (g : C(X (n+1), ℂ)) : ext I g = ext (lam (n+1)) g := by
      have span (p) (hp : p ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin (n+2))))) :
          ext I p = ext (lam (n+1)) p := by
        induction hp using Submodule.span_induction with
        | mem p hp => obtain ⟨m,rfl⟩ := hp; exact waves m
        | zero => simp
        | add p r _ _ hp hr => rw [map_add, map_add, hp, hr]
        | smul c p _ hp => rw [map_smul, map_smul, hp]
      apply eq_of_forall_dist_le
      intro ε hε
      have cl : g ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Fin (n+2))))) :
          Set C(X (n+1), ℂ)) := by
        change g ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure
        rw [span_mFourier_closure_eq_top]; trivial
      obtain ⟨p,hp,hd⟩ := Metric.mem_closure_iff.mp cl (ε/2) (by positivity)
      rw [dist_eq_norm] at hd
      have a := ext_bound hi.1 hi.2.1 (g-p)
      have b := ext_bound l1 lp (g-p)
      rw [map_sub] at a b
      rw [span p hp] at a
      rw [← dist_eq_norm] at a b
      linarith [dist_triangle_right (ext I g) (ext (lam (n+1)) g) (ext (lam (n+1)) p)]
    ext f
    let g : C(X (n+1), ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
    have := congrArg Complex.re (all g)
    have r : reC g = f := by ext x; simp [reC, g]
    simpa [ext_apply, r] using this

/-- Step 3, part (a). -/
lemma unique (hα : Irrational α) {n : ℕ} (q : Fin n → ℤ) (β : Fin n → ℝ) (hq : ∀ i, q i ≠ 0) :
    Mean (tower α q β) (lam n) ∧ ∀ I, Mean (tower α q β) I → I = lam n := by
  obtain ⟨_,_,I,hi,_⟩ := extractMean (tower α q β) id tendsto_id fun _ => 0
  exact ⟨only hα q β hq hi ▸ hi, fun J hj => only hα q β hq hj⟩

/-! ### Step 4: polynomials -/

/-- Pascal's rule: the coordinate `i` of `T^j(x)` for `q = 1`, `β = 0`, where `y 0 = α` and
`y 1, y 2, …` are the coordinates of `x`. -/
lemma pascal (y : ℕ → ℝ) (j : ℕ) (i : Fin (n+1)) :
    (tower (y 0) (fun _ : Fin n => 1) (fun _ => 0))^[j] (fun i => ((y (i+1) : ℝ) : S)) i =
      ((∑ l ∈ range (i+2), (j.choose l : ℝ) * y (i+1-l) : ℝ) : S) := by
  induction j generalizing i with
  | zero => simp [sum_range_succ', Nat.choose_zero_succ]
  | succ j ih =>
    have p (i : ℕ) : ∑ l ∈ range (i+2), ((j+1).choose l : ℝ) * y (i+1-l) =
        ∑ l ∈ range (i+2), (j.choose l : ℝ) * y (i+1-l) +
        ∑ l ∈ range (i+1), (j.choose l : ℝ) * y (i-l) := by
      rw [sum_range_succ', sum_range_succ' (fun l => (j.choose l : ℝ) * y (i+1-l))]
      simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
        Nat.add_sub_add_right, Nat.choose_zero_right]
      ring
    rw [Function.iterate_succ_apply', p, AddCircle.coe_add, ← ih i]
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [tower_zero]; simp
    · rw [tower_succ, ih l.castSucc]; simp

/-- Newton's form of a polynomial of degree at most `k = n+1` in the basis `C(j,0), …, C(j,k)`. -/
lemma newton (c : ℝ) (a : Fin (n+1) → ℝ) : ∃ y : ℕ → ℝ, y 0 = (n+1).factorial * c ∧
    ∀ j : ℕ, ∑ l ∈ range (n+2), (j.choose l : ℝ) * y (n+1-l) =
      c * (j:ℝ)^(n+1) + ∑ i, a i * (j:ℝ)^(i:ℕ) := by
  classical
  let p : Polynomial ℝ := Polynomial.C c * Polynomial.X^(n+1) +
    ∑ i, Polynomial.C (a i) * Polynomial.X^(i:ℕ)
  let f : ℝ → ℝ := fun x => p.eval x
  have deg : p.natDegree ≤ n+1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.2.le
  have ev (j : ℕ) : f j = c * (j:ℝ)^(n+1) + ∑ i, a i * (j:ℝ)^(i:ℕ) := by
    simp [f, p, Polynomial.eval_finsetSum]
  have co : p.coeff (n+1) = c := by
    have : ∀ i : Fin (n+1), n+1 ≠ i := fun i => by have := i.2; omega
    simp [p, Polynomial.coeff_X_pow, this]
  refine ⟨fun i => (fwdDiff (1:ℝ))^[n+1-i] f 0, ?_, fun j => ?_⟩
  · by_cases hc : p.natDegree = n+1
    · have := congrFun (p.fwdDiff_iter_degree_eq_factorial) 0
      rw [hc] at this
      change (fwdDiff (1:ℝ))^[n+1] f 0 = _
      refine this.trans ?_
      simp [Polynomial.leadingCoeff, hc, co, mul_comm]
    · have hl : p.natDegree < n+1 := lt_of_le_of_ne deg hc
      have := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hl) 0
      change (fwdDiff (1:ℝ))^[n+1] f 0 = _
      refine this.trans ?_
      rw [← co, Polynomial.coeff_eq_zero_of_natDegree_lt hl]; simp
  · rw [← ev j]
    have g := shift_eq_sum_fwdDiff_iter (1:ℝ) f j 0
    simp only [zero_add, nsmul_eq_mul, mul_one] at g
    rw [g]
    have z (l : ℕ) (hl : n+1 < l) : (fwdDiff (1:ℝ))^[l] f 0 = 0 :=
      congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (deg.trans_lt hl)) 0
    have e1 : ∑ l ∈ range (n+2), (j.choose l : ℝ) * (fwdDiff (1:ℝ))^[n+1-(n+1-l)] f 0 =
        ∑ l ∈ range (n+2), (j.choose l : ℝ) * (fwdDiff (1:ℝ))^[l] f 0 :=
      sum_congr rfl fun l hl => by rw [Nat.sub_sub_self (by simp at hl; omega)]
    refine e1.trans ?_
    rcases le_total (n+2) (j+1) with h | h
    · refine sum_subset (range_mono h) fun l _ hl => ?_
      rw [z l (by simp at hl; omega), mul_zero]
    · refine (sum_subset (range_mono h) fun l _ hl => ?_).symm
      rw [Nat.choose_eq_zero_of_lt (by simp at hl; omega)]; simp

/-- The integral of a function of one coordinate. -/
lemma lam_coord (i : Fin (n+1)) (g : C(S,ℝ)) :
    lam n (g.comp ⟨fun x => x i, by fun_prop⟩) = haar g := by
  have m : MeasurePreserving (fun x : X n => x i) (vol n) AddCircle.haarAddCircle :=
    measurePreserving_eval (fun _ : Fin (n+1) => AddCircle.haarAddCircle) i
  have := integral_map (μ := vol n) m.measurable.aemeasurable
    (f := g) g.continuous.aestronglyMeasurable
  rw [m.map_eq] at this
  exact this.symm

/-- ana.orbit-means.tower.proof. (a) The integral over the cube is an invariant mean of the tower,
and the only one. (b) Polynomials of degree `k = n+1` with an irrational leading coefficient are
evenly spread, uniformly in the other coefficients. -/
theorem towerTheorem (n : ℕ) :
    (∀ α : ℝ, Irrational α → ∀ (q : Fin n → ℤ) (β : Fin n → ℝ), (∀ i, q i ≠ 0) →
      (∃! I, Mean (tower α q β) I) ∧ ∀ I, Mean (tower α q β) I → ∀ f, I f =
        ∫ y in {y : Fin (n+1) → ℝ | ∀ i, y i ∈ Set.Ioc (0:ℝ) 1}, f (fun i => (y i : S))) ∧
    (∀ c : ℝ, Irrational c → ∀ (J : Set S) (ℓ : ℝ), IsArc J ℓ → ∀ ε > 0,
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ a : Fin (n+1) → ℝ,
        |share (fun j => ((c * (j:ℝ)^(n+1) + ∑ i, a i * (j:ℝ)^(i:ℕ) : ℝ) : S)) J N - ℓ| ≤ ε) := by
  constructor
  · intro α hα q β hq
    obtain ⟨a,b⟩ := unique hα q β hq
    exact ⟨⟨_,a,b⟩, fun I hi f => by rw [b I hi]; exact cube f⟩
  · intro c hc J ℓ hJ ε hε
    have hα : Irrational ((n+1).factorial * c) := hc.natCast_mul (Nat.factorial_ne_zero _)
    obtain ⟨hl,hu⟩ := unique hα (fun _ : Fin n => 1) (fun _ => 0) (fun _ => one_ne_zero)
    obtain ⟨g₁,g₂,_,h₁,h₂,_,i₁,i₂⟩ := between hJ (half_pos hε)
    let ev : C(X n, S) := ⟨fun x => x (Fin.last n), by fun_prop⟩
    obtain ⟨N₀,hp,h⟩ := squeeze _ hl hu (B := ev ⁻¹' J) hε (f₁ := g₁.comp ev) (f₂ := g₂.comp ev)
      (fun x => h₁ (ev x)) (fun x => h₂ (ev x))
      (by rw [lam_coord]; exact i₁) (by rw [lam_coord]; exact i₂)
    refine ⟨N₀,hp,fun N hN a => ?_⟩
    obtain ⟨y,y0,hy⟩ := newton c a
    have := h N hN (fun i => ((y (i+1) : ℝ) : S))
    rw [← y0] at this
    have e (j : ℕ) : ev ((tower (y 0) (fun _ : Fin n => 1) (fun _ => 0))^[j]
        (fun i => ((y (i+1) : ℝ) : S))) =
        ((c * (j:ℝ)^(n+1) + ∑ i, a i * (j:ℝ)^(i:ℕ) : ℝ) : S) := by
      rw [← hy j]; exact pascal y j (Fin.last n)
    rw [share_eq] at this ⊢
    simp_rw [← e]
    exact this

end Arche.Lessons.Next.N14Ergodic.Tower
