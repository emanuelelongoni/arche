import Mathlib
import Arche.Lessons.Ergodic.Birkhoff
import Arche.Lessons.Ergodic.InvariantMean
import Arche.Lessons.Equidistribution.Shared
open MeasureTheory UnitAddTorus Filter Topology
open scoped Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.Equidistribution.SkewMap

abbrev T1 := AddCircle (1:ℝ)
/-- The torus with the coordinates `0, …, n`; the text calls it `X_(n+1)`. -/
abbrev X (n : ℕ) := UnitAddTorus (Fin (n+1))
abbrev Freq (n : ℕ) := Fin (n+1) → ℤ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- `T(x₁,…,x_k) = (x₁+α, x₂+x₁, …, x_k+x_(k-1))`. -/
def skew (α : ℝ) (n : ℕ) : C(X n, X n) where
  toFun x := x + (Fin.cons (α : T1) (Fin.init x) : Fin (n+1) → T1)
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply, Fin.cons_zero]; fun_prop
    · simp only [Pi.add_apply, Fin.cons_succ, Fin.init]; fun_prop

variable {n : ℕ} {α : ℝ}

lemma skew_zero (x : X n) : skew α n x 0 = x 0 + (α : T1) := rfl
lemma skew_succ (x : X n) (i : Fin n) : skew α n x i.succ = x i.succ + x i.castSucc := rfl

/-- The linear part of `T`. -/
def lin (n : ℕ) : X n →+ X n where
  toFun x := x + (Fin.cons 0 (Fin.init x) : Fin (n+1) → T1)
  map_zero' := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.init]
  map_add' x y := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.init]; abel

lemma lin_surjective : Function.Surjective (lin n) := by
  intro y
  let z : ℕ → T1 := fun i => Nat.rec (y 0) (fun i t => (if h : i+1 < n+1 then y ⟨i+1,h⟩ else 0) - t) i
  refine ⟨fun i => z i, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lin, z]
  · have hj : (j:ℕ)+1 < n+1 := by omega
    have e : z (j+1) = y j.succ - z j := by
      change (if h : (j:ℕ)+1 < n+1 then y ⟨j+1,h⟩ else 0) - z j = _
      rw [dite_eq_left hj]; rfl
    change z (j.succ:ℕ) + z (j.castSucc:ℕ) = _
    rw [Fin.val_succ, Fin.val_castSucc, e, sub_add_cancel]

/-- `T` preserves the product `λ` of the lengths. -/
lemma preserves : MeasurePreserving (skew α n) volume volume := by
  have c : Continuous (lin n) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous fun x : X n => x 0 + 0; fun_prop
    · change Continuous fun x : X n => x j.succ + x j.castSucc; fun_prop
  have a : MeasurePreserving (lin n) volume volume :=
    AddMonoidHom.measurePreserving c lin_surjective rfl
  have b := (measurePreserving_add_right (volume : Measure (X n))
    (Fin.cons (α : T1) 0 : Fin (n+1) → T1)).comp a
  convert b using 1
  funext x i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [skew_zero, lin]
  · simp [skew_succ, lin, Fin.init]

/-- `Bm = (m₁+m₂, m₂+m₃, …, m_(k-1)+m_k, m_k)`. -/
def B (m : Freq n) : Freq n := m + (Fin.snoc (Fin.tail m) 0 : Fin (n+1) → ℤ)

lemma B_cast (m : Freq n) (i : Fin n) : B m i.castSucc = m i.castSucc + m i.succ := by
  simp [B, Fin.tail]
lemma B_last (m : Freq n) : B m (Fin.last n) = m (Fin.last n) := by simp [B]

/-- The factor `e^{2πi m₁ α}`. -/
def factor (α : ℝ) (m : Freq n) : ℂ := AddCircle.fourier (m 0) (α : T1)

lemma waves (m : Freq n) (x : X n) :
    mFourier m (skew α n x) = factor α m * mFourier (B m) x := by
  have e (k : ℤ) (s t : T1) : AddCircle.fourier k (s+t) = AddCircle.fourier k s * AddCircle.fourier k t := by
    simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have l : mFourier m (skew α n x) = mFourier m x * (factor α m *
      ∏ i : Fin n, AddCircle.fourier (m i.succ) (x i.castSucc)) := by
    change ∏ i, AddCircle.fourier (m i) (skew α n x i) = (∏ i, AddCircle.fourier (m i) (x i)) * _
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => AddCircle.fourier (m i) (x i)), skew_zero, e]
    simp_rw [skew_succ, e]
    rw [Finset.prod_mul_distrib, factor]
    ring
  have r : mFourier (B m) x = mFourier m x * ∏ i : Fin n, AddCircle.fourier (m i.succ) (x i.castSucc) := by
    rw [B, add_comm m, mFourier_add, mul_comm]
    congr 1
    change ∏ i, AddCircle.fourier ((Fin.snoc (Fin.tail m) 0 : Fin (n+1) → ℤ) i) (x i) = _
    rw [Fin.prod_univ_castSucc]
    simp [Fin.tail]
  rw [l, r]; ring

/-! ### Step 1: `T` is ergodic -/

/-- The entry at the place `i-1` of `B^l m` grows by `m_i`, if `i` is the last index with `m_i ≠ 0`. -/
lemma iterB (m : Freq n) (j : Fin n) (hz : ∀ i : Fin (n+1), j.succ < i → m i = 0) (l : ℕ) :
    (∀ i : Fin (n+1), j.succ ≤ i → (B^[l] m) i = m i) ∧
    (B^[l] m) j.castSucc = m j.castSucc + l * m j.succ := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨a,b⟩ := ih
    rw [Function.iterate_succ_apply']
    constructor
    · intro i hi
      induction i using Fin.lastCases with
      | last => rw [B_last, a _ hi]
      | cast i =>
        have h' : j.succ < i.succ := by
          rw [Fin.le_def] at hi; rw [Fin.lt_def]; simp at hi ⊢; omega
        rw [B_cast, a _ hi, a _ h'.le, hz _ h', add_zero]
    · rw [B_cast, b, a _ le_rfl]
      push_cast; ring

lemma distinct {m : Freq n} (hm : ∃ j : Fin n, m j.succ ≠ 0) :
    Function.Injective (fun l : ℕ => B^[l] m) := by
  classical
  let s := Finset.univ.filter fun j : Fin n => m j.succ ≠ 0
  have hs : s.Nonempty := by obtain ⟨j,hj⟩ := hm; exact ⟨j,by simp [s,hj]⟩
  let j := s.max' hs
  have hj : m j.succ ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hz (i : Fin (n+1)) (hi : j.succ < i) : m i = 0 := by
    by_contra h
    refine Fin.cases (fun hi _ => absurd hi (by simp)) (fun i' hi h => ?_) i hi h
    have := s.le_max' i' (by simp [s,h])
    exact absurd (Fin.succ_lt_succ_iff.mp hi) (not_lt.mpr this)
  intro l l' h
  have e := congrFun h j.castSucc
  simp only at e
  rw [(iterB m j hz l).2, (iterB m j hz l').2] at e
  have := mul_right_cancel₀ hj (add_left_cancel e)
  exact_mod_cast this

abbrev H (n : ℕ) := Lp ℂ 2 (volume : Measure (X n))
abbrev wave (m : Freq n) : H n := mFourierLp 2 m

/-- Composition with `T`. -/
def U (α : ℝ) (n : ℕ) : H n →ₗᵢ[ℂ] H n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (preserves (α := α))

lemma U_wave (m : Freq n) : U α n (wave m) = factor α m • wave (B m) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (wave m) preserves).trans
    (((preserves (α := α)).quasiMeasurePreserving.ae_eq_comp (coeFn_mFourierLp 2 m)).trans ?_)
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [coeFn_mFourierLp 2 (B m)] with x hx
  rw [Pi.smul_apply, hx, smul_eq_mul]
  exact waves m x

lemma factor_norm (m : Freq n) : ‖factor α m‖ = 1 := Circle.norm_coe _

lemma factor_ne (hα : Irrational α) {m : Freq n} (h : m 0 ≠ 0) : factor α m ≠ 1 := by
  intro e
  have z : (m 0) • (α : T1) = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    rw [AddCircle.toCircle_zero]
    exact e
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at z
  obtain ⟨k,hk⟩ := z
  exact (hα.intCast_mul h).ne_int k (by simpa [zsmul_eq_mul] using hk.symm)

/-- The Fourier coefficients of an invariant `f` vanish, except the first. -/
lemma coefficients (hα : Irrational α) {f : H n} (hf : U α n f = f) {m : Freq n} (hm : m ≠ 0) :
    inner ℂ (wave m) f = 0 := by
  have rel (m : Freq n) : inner ℂ (wave m) f = conj (factor α m) * inner ℂ (wave (B m)) f := by
    rw [← inner_smul_left, ← U_wave]
    conv_rhs => rw [← hf, LinearIsometry.inner_map_map]
  by_cases h : ∃ j : Fin n, m j.succ ≠ 0
  · -- infinitely many coefficients of the same size
    have size (l : ℕ) : ‖inner ℂ (wave (B^[l] m)) f‖ = ‖inner ℂ (wave m) f‖ := by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [Function.iterate_succ_apply', ← ih, rel (B^[l] m), norm_mul, RCLike.norm_conj,
          factor_norm, one_mul]
    have sm := (mFourierBasis (d := Fin (n+1))).hasSum_norm_inner_sq f |>.summable
    simp only [coe_mFourierBasis] at sm
    have t := (sm.comp_injective (distinct h)).tendsto_atTop_zero
    simp only [Function.comp_def] at t
    have e : (fun l => ‖inner ℂ (wave (B^[l] m)) f‖^2) = fun _ => ‖inner ℂ (wave m) f‖^2 := by
      funext l; rw [size]
    have := tendsto_nhds_unique (tendsto_const_nhds.congr (fun l => (congrFun e l).symm)) t
    simpa using this
  · push Not at h
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hm
      funext i
      exact Fin.cases h0 h i
    have fix : B m = m := by
      funext i
      induction i using Fin.lastCases with
      | last => exact B_last m
      | cast i => rw [B_cast, h i, add_zero]
    have r := rel m
    rw [fix] at r
    have c : conj (factor α m) ≠ 1 := by
      intro e; exact factor_ne hα h0 (by simpa using congrArg conj e)
    have : (1 - conj (factor α m)) * inner ℂ (wave m) f = 0 := by linear_combination r
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr c.symm)

/-- nt.equidistribution.polynomials.proof-by-a-skew-map, step 1: an invariant `f ∈ L²` is constant. -/
theorem invariantConstant (hα : Irrational α) {f : H n} (hf : U α n f = f) :
    f = inner ℂ (wave 0) f • wave 0 := by
  have s := (mFourierBasis (d := Fin (n+1))).hasSum_repr f
  simp only [HilbertBasis.repr_apply_apply, coe_mFourierBasis] at s
  exact s.unique (hasSum_single 0 fun m hm => by rw [coefficients hα hf hm, zero_smul])

/-- Step 1 for invariant sets. -/
theorem ergodic (hα : Irrational α) (A : Set (X n)) (ha : MeasurableSet A)
    (hi : skew α n ⁻¹' A = A) : volume A = 0 ∨ volume A = 1 := by
  let ind (s : Set (X n)) (h : MeasurableSet s) : H n :=
    indicatorConstLp 2 h (measure_ne_top volume s) (1:ℂ)
  have inv : U α n (ind A ha) = ind A ha := by
    have : U α n (ind A ha) = ind (skew α n ⁻¹' A) (ha.preimage preserves.measurable) := rfl
    rw [this]; simp only [hi]
  have one : wave (0 : Freq n) = ind Set.univ MeasurableSet.univ := by
    apply Lp.ext
    apply (coeFn_mFourierLp 2 (0 : Freq n)).trans
    apply EventuallyEq.trans _ indicatorConstLp_coeFn.symm
    simp [mFourier_zero]
    exact EventuallyEq.rfl
  have pair {s t : Set (X n)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      inner ℂ (ind s hs) (ind t ht) = (volume.real (s ∩ t) : ℂ) :=
    L2.inner_indicatorConstLp_one_indicatorConstLp_one hs ht
  have c := invariantConstant hα inv
  have q := congrArg (inner ℂ (ind A ha)) c
  rw [inner_smul_right, one, pair, pair, pair, Set.inter_self, Set.univ_inter, Set.inter_univ] at q
  have q' : volume.real A = volume.real A * volume.real A := by exact_mod_cast q
  rcases mul_eq_zero.mp (show volume.real A * (volume.real A - 1) = 0 by linarith) with z | z
  · exact .inl (((ENNReal.toReal_eq_zero_iff _).mp z).resolve_right (measure_ne_top _ _))
  · exact .inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp z))

/-! ### Step 2: the generic points -/

/-- The average of `g` along the first `N` points of the orbit of `x`. -/
def av (α : ℝ) (g : X n → ℂ) (x : X n) (N : ℕ) : ℂ :=
  (∑ i ∈ Finset.range N, g ((skew α n)^[i] x)) / N

/-- The set `G` of the text. -/
def Generic (α : ℝ) (x : X n) : Prop :=
  ∀ g : C(X n, ℂ), Tendsto (av α g x) atTop (𝓝 (∫ y, g y))

lemma intC (μ : Measure (X n)) [IsFiniteMeasure μ] (g : C(X n, ℂ)) : Integrable g μ :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ (.of_forall g.norm_coe_le_norm)

lemma av_bound {g : X n → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖g x‖ ≤ C) (x : X n) (N : ℕ) :
    ‖av α g x N‖ ≤ C := by
  rw [av, norm_div, Complex.norm_natCast]
  apply div_le_of_le_mul₀ (by positivity) hC
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h _).trans ?_)
  simp [mul_comm]

/-- It is enough to consider the waves, as their linear combinations are dense. -/
lemma fromWaves {x : X n}
    (h : ∀ m : Freq n, Tendsto (av α (mFourier m) x) atTop (𝓝 (∫ y, mFourier m y))) :
    Generic α x := by
  intro g
  have span (p : C(X n, ℂ)) (hp : p ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin (n+1))))) :
      Tendsto (av α p x) atTop (𝓝 (∫ y, p y)) := by
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨m,rfl⟩ := hp; exact h m
    | zero => unfold av; simp
    | add p q _ _ hp hq =>
      have e := integral_add (intC volume p) (intC volume q)
      change Tendsto _ _ (𝓝 (∫ y, (p y + q y)))
      rw [e]
      refine (hp.add hq).congr fun N => ?_
      simp only [av, ← add_div, ← Finset.sum_add_distrib]; rfl
    | smul c p _ hp =>
      change Tendsto _ _ (𝓝 (∫ y, c * p y))
      rw [integral_const_mul]
      refine (hp.const_mul c).congr fun N => ?_
      simp only [av, ← mul_div_assoc, Finset.mul_sum]; rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have cl : g ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Fin (n+1))))) : Set C(X n, ℂ)) := by
    change g ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨p,hp,hd⟩ := Metric.mem_closure_iff.mp cl (ε/3) (by positivity)
  rw [dist_eq_norm] at hd
  have pt (y : X n) : ‖g y - p y‖ ≤ ε/3 := ((g-p).norm_coe_le_norm y).trans hd.le
  filter_upwards [Metric.tendsto_nhds.mp (span p hp) (ε/3) (by positivity)] with N hN
  have a : dist (av α g x N) (av α p x N) ≤ ε/3 := by
    have := av_bound (α := α) (g := fun y => g y - p y) (by positivity) pt x N
    rw [dist_eq_norm]
    convert this using 2
    simp only [av, ← sub_div, ← Finset.sum_sub_distrib]
  have b : dist (∫ y, p y) (∫ y, g y) ≤ ε/3 := by
    rw [dist_comm, dist_eq_norm, ← integral_sub (intC volume g) (intC volume p)]
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (X n))) (.of_forall pt)
  linarith [dist_triangle4 (av α g x N) (av α p x N) (∫ y, p y) (∫ y, g y)]

/-- Almost every point is generic, by Birkhoff's theorem for the countably many waves. -/
lemma almostAll (hα : Irrational α) : ∀ᵐ x : X n, ∀ m : Freq n,
    Tendsto (av α (mFourier m) x) atTop (𝓝 (∫ y, mFourier m y)) := by
  rw [ae_all_iff]
  intro m
  have i := intC volume (mFourier m)
  have lim (f : X n → ℝ) (hf : Integrable f volume) : ∀ᵐ x : X n,
      Tendsto (Ergodic.Birkhoff.mean (skew α n) f x) atTop (𝓝 (∫ y, f y)) := by
    obtain ⟨g,h1,_,_,_,_,h2⟩ := Ergodic.Birkhoff.birkhoff (preserves (α := α)) hf
    filter_upwards [h1, h2 (ergodic hα)] with x a b
    rwa [← b]
  filter_upwards [lim _ i.re, lim _ i.im] with x a b
  have t := ((Complex.continuous_ofReal.tendsto _).comp a).add
    (((Complex.continuous_ofReal.tendsto _).comp b).mul_const Complex.I)
  have e : ((∫ y, RCLike.re (mFourier m y) : ℝ) : ℂ) + ((∫ y, RCLike.im (mFourier m y) : ℝ) : ℂ)*Complex.I
      = ∫ y, mFourier m y := integral_re_add_im i
  rw [e] at t
  refine t.congr fun N => ?_
  simp only [Function.comp_apply, Ergodic.Birkhoff.mean, birkhoffSum, av]
  push_cast
  rw [div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Complex.re_add_im _

/-- `R_t` adds `t` to the last coordinate. -/
def shift (n : ℕ) (t : T1) (x : X (n+1)) : X (n+1) :=
  x + (Pi.single (Fin.last (n+1)) t : Fin (n+2) → T1)

lemma shift_commutes (t : T1) (x : X (n+1)) :
    skew α (n+1) (shift n t x) = shift n t (skew α (n+1) x) := by
  have e (i : Fin (n+1)) : (Pi.single (Fin.last (n+1)) t : Fin (n+2) → T1) i.castSucc = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [skew_zero, shift, Pi.add_apply]; abel
  · simp only [skew_succ, shift, Pi.add_apply, e]; abel

/-- `G` contains with `x` the points that differ only in the last coordinate. -/
lemma genericShift (t : T1) {x : X (n+1)} (h : Generic α x) : Generic α (shift n t x) := by
  intro g
  let g' : C(X (n+1), ℂ) := g.comp ⟨shift n t, by unfold shift; fun_prop⟩
  have e : ∫ y, g' y = ∫ y, g y :=
    integral_add_right_eq_self (μ := (volume : Measure (X (n+1)))) g _
  rw [← e]
  refine (h g').congr fun N => ?_
  unfold av
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have c : (skew α (n+1))^[i] (shift n t x) = shift n t ((skew α (n+1))^[i] x) :=
    ((show Function.Commute (skew α (n+1)) (shift n t) from shift_commutes t).iterate_left i) x
  rw [c]; rfl

/-! ### Step 3: only one invariant measure -/

/-- The projection along the last coordinate. -/
def proj (n : ℕ) (x : X (n+1)) : X n := Fin.init x
/-- A point over `y`. -/
def lift (n : ℕ) (y : X n) : X (n+1) := (Fin.snoc y (0:T1) : Fin (n+2) → T1)

lemma proj_cont : Continuous (proj n) := by unfold proj Fin.init; fun_prop
lemma lift_cont : Continuous (lift n) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simp only [lift, Fin.snoc_last]; fun_prop
  | cast i => simp only [lift, Fin.snoc_castSucc]; fun_prop

lemma proj_skew (x : X (n+1)) : proj n (skew α (n+1) x) = skew α n (proj n x) := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

lemma proj_preserves : MeasurePreserving (proj n) volume volume := by
  let p : X (n+1) →+ X n := { toFun := proj n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact AddMonoidHom.measurePreserving (f := p) proj_cont
    (fun y => ⟨lift n y,by
      funext i
      change lift n y i.castSucc = y i
      simp [lift]⟩) (by rw [measure_univ, measure_univ])

lemma shift_lift (x : X (n+1)) : shift n (x (Fin.last (n+1))) (lift n (proj n x)) = x := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [shift, lift]
  | cast i =>
    have : (Pi.single (Fin.last (n+1)) (x (Fin.last (n+1))) : Fin (n+2) → T1) i.castSucc = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _
    simp only [shift, Pi.add_apply, this, add_zero, lift, Fin.snoc_castSucc]; rfl

lemma av_meas (g : C(X n, ℂ)) (N : ℕ) : Measurable fun x => av α g x N := by
  have (i : ℕ) : Measurable fun x => g ((skew α n)^[i] x) :=
    (g.continuous.comp ((skew α n).continuous.iterate i)).measurable
  unfold av
  exact (Finset.measurable_sum _ fun i _ => this i).div_const _

/-- `G = G' × ℝ/ℤ`, where `G'` has measure `1`. -/
lemma base (hα : Irrational α) : ∀ᵐ y : X n, Generic α (lift n y) := by
  let G' : Set (X n) := {y | ∀ m : Freq (n+1),
    Tendsto (av α (mFourier m) (lift n y)) atTop (𝓝 (∫ y, mFourier m y))}
  have mG : MeasurableSet G' := by
    rw [show G' = ⋂ m : Freq (n+1), {y | Tendsto (av α (mFourier m) (lift n y)) atTop
      (𝓝 (∫ y, mFourier m y))} by ext; simp [G']]
    exact MeasurableSet.iInter fun m => measurableSet_tendsto_fun
      (fun N => (av_meas (α := α) (mFourier m) N).comp lift_cont.measurable) measurable_const
  have up : ∀ᵐ x : X (n+1), proj n x ∈ G' := by
    filter_upwards [almostAll (n := n+1) hα] with x hx m
    have := genericShift (-(x (Fin.last (n+1)))) (fromWaves hx)
    have e : shift n (-(x (Fin.last (n+1)))) x = lift n (proj n x) := by
      have s := shift_lift x
      unfold shift at s ⊢
      rw [Pi.single_neg, ← sub_eq_add_neg]
      exact sub_eq_of_eq_add s.symm
    rw [e] at this
    exact this (mFourier m)
  have := (ae_map_iff proj_cont.aemeasurable (p := (· ∈ G')) mG).mpr up
  rw [proj_preserves.map_eq] at this
  filter_upwards [this] with y hy using fromWaves hy

lemma invariantIntegral {ν : Measure (X n)} (h : MeasurePreserving (skew α n) ν ν) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] (f : C(X n, F)) :
    ∫ x, f (skew α n x) ∂ν = ∫ x, f x ∂ν := by
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm

open Ergodic.InvariantMean (Mean rot) in
/-- The case of the circle, from the rotation. -/
lemma circle (hα : Irrational α) (ν : Measure (X 0)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (skew α 0) ν ν) : ν = volume := by
  let c : C(T1, X 0) := ⟨fun t _ => t, by fun_prop⟩
  let ev : C(X 0, T1) := ⟨fun x => x 0, by fun_prop⟩
  have int (μ : Measure (X 0)) [IsProbabilityMeasure μ] (f : C(X 0, ℝ)) : Integrable f μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
  let I (μ : Measure (X 0)) [IsProbabilityMeasure μ] : C(T1,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, (f.comp ev) x ∂μ
      map_add' := fun f g => integral_add (int μ (f.comp ev)) (int μ (g.comp ev))
      map_smul' := fun r f => integral_const_mul r _ }
  have mean (μ : Measure (X 0)) [IsProbabilityMeasure μ] (h : MeasurePreserving (skew α 0) μ μ) :
      Mean (rot α) (I μ) := by
    refine ⟨by simp [I],fun f hf => integral_nonneg fun x => hf _,fun f => ?_⟩
    exact invariantIntegral h (f.comp ev)
  have eq := (Ergodic.InvariantMean.rotation hα).1.unique (mean ν hν) (mean volume preserves)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have := LinearMap.congr_fun eq (f.toContinuousMap.comp c)
  have e (x : X 0) : c (ev x) = x := by
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  change ∫ x, f (c (ev x)) ∂ν = ∫ x, f (c (ev x)) at this
  simpa only [e] using this

/-- nt.equidistribution.polynomials.proof-by-a-skew-map, step 3. -/
theorem uniqueMeasure (hα : Irrational α) : ∀ (n : ℕ) (ν : Measure (X n)) [IsProbabilityMeasure ν],
    MeasurePreserving (skew α n) ν ν → ν = volume := by
  intro n
  induction n with
  | zero => exact fun ν _ h => circle hα ν h
  | succ n ih =>
    intro ν _ h
    -- the image under the projection
    have mp : Measurable (proj n) := proj_cont.measurable
    have : IsProbabilityMeasure (ν.map (proj n)) := ⟨by rw [Measure.map_apply mp .univ]; simp⟩
    have im : ν.map (proj n) = volume := by
      apply ih
      refine ⟨(skew α n).continuous.measurable,?_⟩
      rw [Measure.map_map (skew α n).continuous.measurable mp]
      conv_rhs => rw [← h.map_eq, Measure.map_map mp h.measurable]
      congr 1
      funext x
      exact (proj_skew x).symm
    have gen : ∀ᵐ x ∂ν, Generic α x := by
      have b := base (n := n) hα
      rw [← im] at b
      filter_upwards [ae_of_ae_map mp.aemeasurable b] with x hx
      rw [← shift_lift x]
      exact genericShift _ hx
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g : C(X (n+1), ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
    have same (N : ℕ) (hN : 0 < N) : ∫ x, av α g x N ∂ν = ∫ x, g x ∂ν := by
      have it (i : ℕ) : ∫ x, g ((skew α (n+1))^[i] x) ∂ν = ∫ x, g x ∂ν := by
        have hi := h.iterate i
        conv_rhs => rw [← hi.map_eq]
        exact (integral_map hi.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm
      have ii (i : ℕ) : Integrable (fun x => g ((skew α (n+1))^[i] x)) ν :=
        (h.iterate i).integrable_comp_of_integrable (intC ν g)
      unfold av
      rw [integral_div, integral_finsetSum _ (fun i _ => ii i), Finset.sum_congr rfl (fun i _ => it i)]
      have : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      simp [this]
    have lim : Tendsto (fun N => ∫ x, av α g x N ∂ν) atTop (𝓝 (∫ _x, (∫ y, g y) ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun N => (av_meas g N).aestronglyMeasurable) (integrable_const _)
        (fun N => .of_forall fun x => av_bound (norm_nonneg _) g.norm_coe_le_norm x N)
        (by filter_upwards [gen] with x hx using hx g)
    have lim' : Tendsto (fun N => ∫ x, av α g x N ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop 0] with N hN using (same N hN).symm)
    have e := tendsto_nhds_unique lim' lim
    rw [integral_const, probReal_univ, one_smul] at e
    change ∫ x, (f x : ℂ) ∂ν = ∫ x, (f x : ℂ) at e
    rw [integral_complex_ofReal, integral_complex_ofReal] at e
    exact_mod_cast e

/-! ### Step 4: polynomials -/

open Ergodic.InvariantMean (Mean A unique_iff near fixed)

lemma intR (μ : Measure (X n)) [IsFiniteMeasure μ] (f : C(X n, ℝ)) : Integrable f μ :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)

/-- The mean that belongs to `λ`. -/
def lam (n : ℕ) : C(X n, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x
  map_add' f g := integral_add (intR _ f) (intR _ g)
  map_smul' c _f := integral_const_mul c _

lemma lam_mean : Mean (skew α n) (lam n) :=
  ⟨by simp [lam],fun _ hf => integral_nonneg fun x => hf x,fun f => invariantIntegral preserves f⟩

/-- Riesz's theorem turns an invariant mean into an invariant measure, which is `λ`. -/
lemma uniqueMean (hα : Irrational α) : ∃! I, Mean (skew α n) I := by
  refine ⟨lam n,lam_mean,fun I hI => ?_⟩
  let Λ : CompactlySupportedContinuousMap (X n) ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g => I g.toContinuousMap
      map_add' := fun g g' => I.map_add g.toContinuousMap g'.toContinuousMap
      map_smul' := fun c g => I.map_smul c g.toContinuousMap
      monotone' := fun g g' h => by
        have := hI.2.1 (g'.toContinuousMap - g.toContinuousMap) (fun x => sub_nonneg.mpr (h x))
        rw [map_sub] at this
        exact sub_nonneg.mp this }
  let μ := RealRMK.rieszMeasure Λ
  have rep (f : C(X n, ℝ)) : ∫ x, f x ∂μ = I f :=
    RealRMK.integral_rieszMeasure Λ ⟨f,HasCompactSupport.of_compactSpace _⟩
  have pr : IsProbabilityMeasure μ := by
    have := rep 1
    rw [hI.1] at this
    simp only [one_apply, integral_const, smul_eq_mul, mul_one] at this
    exact ⟨(ENNReal.toReal_eq_one_iff _).mp this⟩
  have inv : MeasurePreserving (skew α n) μ μ := by
    have ms := (skew α n).continuous.measurable
    have : IsProbabilityMeasure (μ.map (skew α n)) := ⟨by rw [Measure.map_apply ms .univ]; simp⟩
    refine ⟨ms,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
    rw [integral_map ms.aemeasurable f.continuous.aestronglyMeasurable]
    exact (rep (f.toContinuousMap.comp (skew α n))).trans
      ((hI.2.2 f.toContinuousMap).trans (rep f.toContinuousMap).symm)
  ext f
  rw [← rep f, uniqueMeasure hα n μ inv]
  rfl

/-- The averages converge along every orbit. -/
lemma everyOrbit (hα : Irrational α) (f : C(X n, ℝ)) (x : X n) :
    Tendsto (fun N => A (skew α n) N f x) atTop (𝓝 (∫ y, f y)) := by
  obtain ⟨c,hc⟩ := (unique_iff (skew α n)).mp (uniqueMean hα) f
  have e : c = lam n f := by
    by_contra hne
    have hp := dist_pos.mpr hne
    obtain ⟨N,hN,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (Metric.tendstoUniformly_iff.mp hc _ (half_pos hp))).exists
    have b := near (skew α n) (lam_mean (α := α)) (A (skew α n) N f) c _ hs
    rw [fixed (skew α n) lam_mean f hN] at b
    linarith
  change Tendsto _ _ (𝓝 (lam n f))
  rw [← e]
  exact hc.tendsto_at x

/-- The coefficients of `p` in the binomial basis give the point `x`; by Pascal's rule the last
coordinate of `T^N x` is `p(N)`. -/
def point (p : ℝ → ℝ) (n : ℕ) (t : ℝ) : X n := fun i => (((fwdDiff (1:ℝ))^[n-i] p t : ℝ) : T1)

lemma orbit {p : ℝ → ℝ} (h : (fwdDiff (1:ℝ))^[n+1] p = fun _ => α) (t : ℝ) (N : ℕ) :
    (skew α n)^[N] (point p n t) = point p n (t+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    have pascal (j : ℕ) (s : ℝ) : (fwdDiff (1:ℝ))^[j] p (s+1) =
        (fwdDiff (1:ℝ))^[j] p s + (fwdDiff (1:ℝ))^[j+1] p s := by
      rw [Function.iterate_succ_apply']; simp [fwdDiff]
    funext i
    rw [show t+((N+1:ℕ):ℝ) = t+N+1 by push_cast; ring]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [skew_zero]
      simp only [point, Fin.val_zero, Nat.sub_zero]
      rw [pascal, h, AddCircle.coe_add]
    · rw [skew_succ]
      simp only [point, Fin.val_succ, Fin.val_castSucc]
      rw [pascal, show n-(j+1)+1 = n-j by omega, AddCircle.coe_add]

open Arche.Lessons.FourierSeries.Weyl (B weyl good_iff avg) in
/-- Step 4 for an irrational leading coefficient. -/
theorem irrationalLead (p : Polynomial ℝ) (h0 : 0 < p.natDegree) (hl : Irrational p.leadingCoeff) :
    FourierSeries.Weyl.A (Shared.values p) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  let α : ℝ := p.leadingCoeff * (p.natDegree.factorial : ℝ)
  have hα : Irrational α := hl.mul_natCast (Nat.factorial_ne_zero _)
  have top : (fwdDiff (1:ℝ))^[n+1] (fun x => p.eval x) = fun _ => α := by
    have := p.fwdDiff_iter_degree_eq_factorial
    rw [hn] at this
    refine this.trans ?_
    funext x
    simp [α, hn]
  apply (weyl _).1.mpr
  intro f
  rw [good_iff]
  -- functions of the last coordinate, along the orbit that starts at p(1)
  let x := point (fun x => p.eval x) n 1
  let re : C(X n, ℝ) := ⟨fun y => (f (y (Fin.last n))).re, by fun_prop⟩
  let im : C(X n, ℝ) := ⟨fun y => (f (y (Fin.last n))).im, by fun_prop⟩
  let g : C(X n, ℂ) := ⟨fun y => f (y (Fin.last n)), by fun_prop⟩
  have t := ((Complex.continuous_ofReal.tendsto _).comp (everyOrbit hα re x)).add
    (((Complex.continuous_ofReal.tendsto _).comp (everyOrbit hα im x)).mul_const Complex.I)
  have e : ((∫ y, re y : ℝ) : ℂ) + ((∫ y, im y : ℝ) : ℂ)*Complex.I = ∫ y, g y :=
    integral_re_add_im (intC volume g)
  have e2 : ∫ y, g y = FourierSeries.Smooth.a f 0 := by
    have m := measurePreserving_eval (fun _ : Fin (n+1) => (volume : Measure UnitAddCircle)) (Fin.last n)
    have i := integral_map (μ := (volume : Measure (X n))) m.measurable.aemeasurable
      (f := f) (f.continuous.aestronglyMeasurable)
    have me : (volume : Measure (X n)).map (Function.eval (Fin.last n)) = volume := m.map_eq
    rw [me] at i
    refine i.symm.trans ?_
    simp [FourierSeries.Smooth.a, AddCircle.fourierCoeff]
    rfl
  rw [e, e2] at t
  refine t.congr fun N => ?_
  have last (i : ℕ) : ((skew α n)^[i] x) (Fin.last n) = ((Shared.values p i : ℝ) : T1) := by
    rw [orbit top]
    simp [point, Shared.values, add_comm]
  simp only [Function.comp_apply, A, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
    sum_apply, smul_eq_mul, avg]
  have q (i : ℕ) : ((Ergodic.InvariantMean.pull (skew α n) i re x : ℝ) : ℂ) +
      ((Ergodic.InvariantMean.pull (skew α n) i im x : ℝ) : ℂ)*Complex.I =
      f ((Shared.values p i : ℝ) : T1) := by
    rw [← last]
    exact Complex.re_add_im _
  simp_rw [← q]
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- nt.equidistribution.polynomials.proof-by-a-skew-map. The values `p(1), p(2), …` are one
coordinate of an orbit of the uniquely ergodic map `T`; residue classes give the general case. -/
theorem polynomials (p : Polynomial ℝ) (hp : ∃ j, 0 < j ∧ Irrational (p.coeff j)) :
    FourierSeries.Weyl.A (Shared.values p) :=
  Shared.general irrationalLead p hp

end Arche.Lessons.Equidistribution.SkewMap
