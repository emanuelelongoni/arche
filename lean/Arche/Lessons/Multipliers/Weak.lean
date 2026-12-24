import Arche.Lessons.Multipliers.Shared
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Weak derivatives of higher order in the mean of second order

The definitions of `ana.sobolev.higher` and the facts about them that the certificates on interior
regularity and on many derivatives share: derivatives in any order, limits, smoothing.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Convolution Topology

namespace Arche.Lessons.Multipliers.Weak
noncomputable section

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The iterated partial derivative along a list of axes, the first axis first. -/
def Dw : List (Fin n) → (Sp n → F) → Sp n → F
  | [], f => f
  | i :: w, f => Dw w (D i f)

/-- The list in which the axis `i` occurs `α i` times. -/
def word (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (α i) i

/-- The derivative `∂^α`. For smooth functions the order does not matter, see `Dw_eq`. -/
def pd (α : Fin n → ℕ) (f : Sp n → F) : Sp n → F := Dw (word α) f

lemma word_length (α : Fin n → ℕ) : (word α).length = ∑ i, α i := by
  simp [word, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

lemma word_count (α : Fin n → ℕ) (i : Fin n) : (word α).count i = α i := by
  have : ∀ l : List (Fin n), l.Nodup →
      (l.flatMap fun i => List.replicate (α i) i).count i = if i ∈ l then α i else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
      by_cases h : a = i
      · subst h; simp [hl.1]
      · simp [h, Ne.symm h]
  simpa [word] using this _ (List.nodup_finRange n)

lemma Dw_smooth {f : Sp n → F} (h : ContDiff ℝ ∞ f) (w : List (Fin n)) :
    ContDiff ℝ ∞ (Dw w f) := by
  induction w generalizing f with
  | nil => exact h
  | cons i w ih => exact ih (D_smooth h i)

lemma Dw_support (w : List (Fin n)) (f : Sp n → F) : tsupport (Dw w f) ⊆ tsupport f := by
  induction w generalizing f with
  | nil => exact subset_rfl
  | cons i w ih => exact (ih _).trans (D_support i f)

lemma Dw_test {U : Set (Sp n)} {f : Sp n → F} (h : Test U f) (w : List (Fin n)) :
    Test U (Dw w f) :=
  ⟨Dw_smooth h.smooth w, h.compact.of_isClosed_subset (isClosed_tsupport _) (Dw_support w f),
    (Dw_support w f).trans h.sub⟩

lemma D_congr {V : Set (Sp n)} (hV : IsOpen V) {f g : Sp n → F} (h : EqOn f g V) (i : Fin n) :
    EqOn (D i f) (D i g) V := fun x hx => by
  have : f =ᶠ[𝓝 x] g := h.eventuallyEq_of_mem (hV.mem_nhds hx)
  rw [D, D, this.fderiv_eq]

lemma Dw_congr {V : Set (Sp n)} (hV : IsOpen V) {f g : Sp n → F} (h : EqOn f g V)
    (w : List (Fin n)) : EqOn (Dw w f) (Dw w g) V := by
  induction w generalizing f g with
  | nil => exact h
  | cons i w ih => exact ih (D_congr hV h i)

lemma diff {f : Sp n → F} (h : ContDiff ℝ ∞ f) : Differentiable ℝ f := h.differentiable (by simp)

lemma D_sub {f g : Sp n → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    D i (f - g) = D i f - D i g := by
  ext x; simp [D, fderiv_sub (diff hf x) (diff hg x)]

lemma D_add {f g : Sp n → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    D i (f + g) = D i f + D i g := by
  ext x; simp [D, fderiv_add (diff hf x) (diff hg x)]

lemma D_smul {f : Sp n → F} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin n) :
    D i (c • f) = c • D i f := by
  ext x; simp [D, fderiv_const_smul (diff hf x)]

lemma Dw_sub {f g : Sp n → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List (Fin n)) :
    Dw w (f - g) = Dw w f - Dw w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih => rw [Dw, D_sub hf hg, ih (D_smooth hf i) (D_smooth hg i)]; rfl

lemma Dw_smul {f : Sp n → F} (hf : ContDiff ℝ ∞ f) (c : ℝ) (w : List (Fin n)) :
    Dw w (c • f) = c • Dw w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih => rw [Dw, D_smul hf, ih (D_smooth hf i)]; rfl

lemma D_comm {f : Sp n → F} (h : ContDiff ℝ ∞ f) (i j : Fin n) : D i (D j f) = D j (D i f) := by
  ext x
  have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have s : IsSymmSndFDerivAt ℝ f x := h.contDiffAt.isSymmSndFDerivAt (by simp)
  have k (a b : Fin n) : D a (D b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (e b)) x (e a) = _
    rw [fderiv_clm_apply d (by fun_prop)]; simp
  rw [k, k, s.eq]

lemma Dw_perm {w w' : List (Fin n)} (p : w.Perm w') {f : Sp n → F} (h : ContDiff ℝ ∞ f) :
    Dw w f = Dw w' f := by
  induction p generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (D_smooth h i)
  | swap i j l => simp only [Dw]; rw [D_comm h]
  | trans _ _ a b => rw [a h, b h]

/-- For a smooth function an iterated derivative depends only on how often each axis occurs. -/
lemma Dw_eq (w : List (Fin n)) {f : Sp n → F} (h : ContDiff ℝ ∞ f) :
    Dw w f = pd (fun i => w.count i) f :=
  Dw_perm (List.perm_iff_count.2 fun i => (word_count (fun i => w.count i) i).symm) h

lemma count_sum (w : List (Fin n)) : ∑ i, w.count i = w.length := by
  rw [← word_length]
  exact (List.perm_iff_count.2 fun i => word_count (fun i => w.count i) i).length_eq

/-- `g` is the weak derivative `∂^α f` on `U`. -/
def IsWeak (U : Set (Sp n)) (α : Fin n → ℕ) (f g : Sp n → F) : Prop :=
  ∀ φ : Sp n → ℝ, Test U φ →
    ∫ x in U, pd α φ x • f x = (-1 : ℝ) ^ (∑ i, α i) • ∫ x in U, φ x • g x

/-- `f` is square integrable on `U`. -/
abbrev L2 (U : Set (Sp n)) (f : Sp n → F) : Prop := MemLp f 2 (volume.restrict U)

/-- The space `H^k(U)`. -/
def H (k : ℕ) (U : Set (Sp n)) (f : Sp n → F) : Prop :=
  L2 U f ∧ ∀ α : Fin n → ℕ, ∑ i, α i ≤ k → ∃ g, L2 U g ∧ IsWeak U α f g

/-- `V ⋐ U`: the closure of the open set `V` is a compact subset of `U`. -/
structure Inside (V U : Set (Sp n)) : Prop where
  isOpen : IsOpen V
  compact : IsCompact (closure V)
  sub : closure V ⊆ U

/-- The space `H^k_loc(U)`. -/
def Hloc (k : ℕ) (U : Set (Sp n)) (f : Sp n → F) : Prop := ∀ V, Inside V U → H k V f

/-- The multi-indices of order at most `k`. -/
def idx (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (k + 1)).filter fun α => ∑ i, α i ≤ k

lemma mem_idx {k : ℕ} {α : Fin n → ℕ} : α ∈ idx n k ↔ ∑ i, α i ≤ k := by
  simp only [idx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans h)

open Classical in
/-- The weak derivative `∂^α f` on `U`, and `0` if there is none in `L²(U)`. -/
def wd (U : Set (Sp n)) (α : Fin n → ℕ) (f : Sp n → F) : Sp n → F :=
  if h : ∃ g, L2 U g ∧ IsWeak U α f g then h.choose else 0

/-- The square of the norm of `L²(V)`. -/
def Q (V : Set (Sp n)) (f : Sp n → F) : ℝ := ∫ x in V, ‖f x‖ ^ 2

/-- The norm of `H^k(U)`. -/
def normH (k : ℕ) (U : Set (Sp n)) (f : Sp n → F) : ℝ := √(∑ α ∈ idx n k, Q U (wd U α f))

omit [InnerProductSpace ℝ F] in
lemma Q_nonneg (V : Set (Sp n)) (f : Sp n → F) : 0 ≤ Q V f := integral_nonneg fun _ => by positivity

lemma set_eq {U : Set (Sp n)} {φ : Sp n → ℝ} (h : tsupport φ ⊆ U) (f : Sp n → F) :
    ∫ x in U, φ x • f x = ∫ x, φ x • f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun a => hx (h a), zero_smul]

lemma IsWeak.mono {U V : Set (Sp n)} (s : V ⊆ U) {α : Fin n → ℕ} {f g : Sp n → F}
    (h : IsWeak U α f g) : IsWeak V α f g := fun φ t => by
  have := h φ (t.mono s)
  rw [set_eq (φ := pd α φ) (Dw_test (t.mono s) _).sub, set_eq (t.mono s).sub] at this
  rwa [set_eq (φ := pd α φ) (Dw_test t _).sub, set_eq t.sub]

lemma pair {V : Set (Sp n)} {φ : Sp n → ℝ} (hφ : Test V φ) {f : Sp n → F} (hf : L2 V f) :
    Integrable (fun x => φ x • f x) (volume.restrict V) := by
  have : MemLp φ 2 (volume.restrict V) :=
    (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _
  have : MemLp (φ • f) 1 (volume.restrict V) := MemLp.smul (p := 2) (q := 2) (r := 1) this hf
  exact memLp_one_iff_integrable.1 this

variable [CompleteSpace F]

/-- The weak derivative is unique. -/
lemma IsWeak.unique {U : Set (Sp n)} (hU : IsOpen U) {α : Fin n → ℕ} {f g g' : Sp n → F}
    (hg : L2 U g) (hg' : L2 U g') (h : IsWeak U α f g) (h' : IsWeak U α f g') :
    g =ᵐ[volume.restrict U] g' := by
  have li : LocallyIntegrableOn (g - g') U := by
    have := (hg.sub hg').locallyIntegrable (by norm_num)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict this
  have := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero li fun φ s c t => by
    have T : Test U φ := ⟨s, c, t⟩
    have a := (h φ T).symm.trans (h' φ T)
    have a := smul_right_injective F (pow_ne_zero (∑ i, α i) (by norm_num : (-1 : ℝ) ≠ 0)) a
    rw [← set_eq t]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (pair T hg) (pair T hg')]
    exact sub_eq_zero.2 a
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [this] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma Q_congr {V : Set (Sp n)} {f g : Sp n → F} (h : f =ᵐ[volume.restrict V] g) :
    Q V f = Q V g := integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The norm of `H^k(U)` can be computed from any weak derivatives. -/
lemma normH_eq {U : Set (Sp n)} (hU : IsOpen U) {k : ℕ} {f : Sp n → F}
    {G : (Fin n → ℕ) → Sp n → F}
    (h : ∀ α, ∑ i, α i ≤ k → L2 U (G α) ∧ IsWeak U α f (G α)) :
    normH k U f = √(∑ α ∈ idx n k, Q U (G α)) := by
  rw [normH, Finset.sum_congr rfl fun α hα => ?_]
  have h0 := h α (mem_idx.1 hα)
  have ex : ∃ g, L2 U g ∧ IsWeak U α f g := ⟨_, h0⟩
  refine Q_congr ?_
  rw [wd, dite_eq_left ex]
  exact IsWeak.unique hU ex.choose_spec.1 h0.1 ex.choose_spec.2 h0.2

/-! ### Limits in the mean -/

omit [CompleteSpace F] in
lemma Q_eq {V : Set (Sp n)} {f : Sp n → F} (h : L2 V f) : Q V f = ‖h.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

omit [CompleteSpace F] in
lemma lim_iff {V : Set (Sp n)} {f : ℕ → Sp n → F} {g : Sp n → F} (hf : ∀ j, L2 V (f j))
    (hg : L2 V g) : Tendsto (fun j => Q V (f j - g)) atTop (𝓝 0) ↔
      Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (b := hg.toLp g)]
  have this (j : ℕ) : Q V (f j - g) = ‖(hf j).toLp (f j) - hg.toLp g‖ ^ 2 := by
    rw [Q_eq ((hf j).sub hg), MemLp.toLp_sub]
  simp_rw [this]
  constructor
  · intro h
    have := h.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at this
    exact this
  · intro h
    have := Tendsto.pow h 2
    rwa [zero_pow two_ne_zero] at this

omit [CompleteSpace F] in
lemma Q_lim {V : Set (Sp n)} {f : ℕ → Sp n → F} {g : Sp n → F} (hf : ∀ j, L2 V (f j))
    (hg : L2 V g) (h : Tendsto (fun j => Q V (f j - g)) atTop (𝓝 0)) :
    Tendsto (fun j => Q V (f j)) atTop (𝓝 (Q V g)) := by
  simp_rw [Q_eq (hf _), Q_eq hg]
  exact (((lim_iff hf hg).1 h).norm).pow 2

/-- `L²(V)` is complete. -/
lemma complete {V : Set (Sp n)} {f : ℕ → Sp n → F} (hf : ∀ j, L2 V (f j))
    (h : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, Q V (f i - f j) < ε) :
    ∃ g, L2 V g ∧ Tendsto (fun j => Q V (f j - g)) atTop (𝓝 0) := by
  have c : CauchySeq fun j => (hf j).toLp (f j) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have := hN i hi j hj
    rw [Q_eq ((hf i).sub (hf j)), MemLp.toLp_sub (hf i) (hf j)] at this
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨g, Lp.memLp g, (lim_iff hf (Lp.memLp g)).2 (by rwa [Lp.toLp_coeFn])⟩

omit [CompleteSpace F] in
/-- Integrals against a test function pass to the limit. -/
lemma pair_lim {V : Set (Sp n)} {f : ℕ → Sp n → F} {g : Sp n → F} (hf : ∀ j, L2 V (f j))
    (hg : L2 V g) (h : Tendsto (fun j => Q V (f j - g)) atTop (𝓝 0)) {φ : Sp n → ℝ}
    (hφ : Test V φ) :
    Tendsto (fun j => ∫ x in V, φ x • f j x) atTop (𝓝 (∫ x in V, φ x • g x)) := by
  have mφ : MemLp φ 2 (volume.restrict V) :=
    (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (g := fun j => √(Q V φ) * √(Q V (f j - g))) (by simpa using h.sqrt.const_mul (√(Q V φ)))
  rw [← integral_sub (pair hφ (hf j)) (pair hφ hg)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict V) (f := φ) (g := fun x => ‖f j x - g x‖)
    (p := 2) (q := 2) (by constructor <;> norm_num) (by simpa using mφ)
    (by simpa using ((hf j).sub hg).norm)
  simp only [Real.rpow_ofNat, norm_norm, ← Real.sqrt_eq_rpow] at this
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_))) this
  simp [← smul_sub, norm_smul]

/-! ### Smoothing -/

/-- A test function on `W` with values in `[0,1]` that is `1` on `V`. -/
lemma cutoff {V W : Set (Sp n)} (h : Inside V W) (hW : IsOpen W) :
    ∃ χ : Sp n → ℝ, Test W χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ closure V, χ x = 1 := by
  obtain ⟨W', o, s, s', c⟩ := exists_open_between_and_isCompact_closure h.compact hW h.sub
  obtain ⟨χ, a, b, d, f⟩ := exists_contDiff_support_eq_eq_one_iff o isClosed_closure s
  refine ⟨χ, ⟨a, ?_, ?_⟩, fun x => b (mem_range_self x), fun x hx => (f x).1 hx⟩
  · rw [HasCompactSupport, tsupport, d]; exact c
  · rw [tsupport, d]; exact s'

/-- An open set between `V` and `U`. -/
lemma between {V U : Set (Sp n)} (h : Inside V U) (hU : IsOpen U) :
    ∃ W, Inside V W ∧ Inside W U := by
  obtain ⟨W', o, s, s', c⟩ := exists_open_between_and_isCompact_closure h.compact hU h.sub
  exact ⟨W', ⟨h.isOpen, h.compact, s⟩, ⟨o, c, s'⟩⟩

/-- The mean `φ * f`. -/
def mean (φ : Sp n → ℝ) (f : Sp n → F) : Sp n → F := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

omit [CompleteSpace F] in
lemma mean_apply (φ : Sp n → ℝ) (f : Sp n → F) (x : Sp n) :
    mean φ f x = ∫ y, φ (x - y) • f y := by
  rw [mean, convolution_eq_swap]; rfl

omit [CompleteSpace F] in
lemma D_mean {φ : Sp n → ℝ} (h : Test univ φ) {f : Sp n → F} (hf : LocallyIntegrable f volume)
    (i : Fin n) : D i (mean φ f) = mean (D i φ) f := by
  ext x
  have a := h.compact.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (h.smooth.of_le (by simp)) hf x
  rw [D, mean, a.fderiv, mean, convolution, convolution]
  have int : ConvolutionExistsAt (fderiv ℝ φ) f x
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL (Sp n)) volume :=
    (h.compact.fderiv ℝ).convolutionExists_left _
      (h.smooth.continuous_fderiv (by simp)) hf x
  exact (ContinuousLinearMap.integral_apply int (e i)).trans rfl

omit [CompleteSpace F] in
lemma mean_smooth {φ : Sp n → ℝ} (h : Test univ φ) {f : Sp n → F}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mean φ f) :=
  h.compact.contDiff_convolution_left _ h.smooth hf

omit [CompleteSpace F] in
lemma Dw_mean {φ : Sp n → ℝ} (h : Test univ φ) {f : Sp n → F} (hf : LocallyIntegrable f volume)
    (w : List (Fin n)) : Dw w (mean φ f) = mean (Dw w φ) f := by
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih => rw [Dw, D_mean h hf, ih (h.D i)]; rfl

lemma reflect {φ : Sp n → ℝ} (h : ContDiff ℝ ∞ φ) (x : Sp n) (w : List (Fin n)) :
    Dw w (fun y => φ (x - y)) = (-1 : ℝ) ^ w.length • fun y => Dw w φ (x - y) := by
  induction w generalizing φ with
  | nil => simp [Dw]
  | cons i w ih =>
    have : D i (fun y => φ (x - y)) = (-1 : ℝ) • fun y => D i φ (x - y) := by
      ext y
      have a : HasFDerivAt (fun y => φ (x - y)) ((fderiv ℝ φ (x - y)).comp
          (-ContinuousLinearMap.id ℝ (Sp n))) y :=
        (diff h (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
      simp [D, a.fderiv]
    have sm : ContDiff ℝ ∞ (fun y => D i φ (x - y)) :=
      (D_smooth h i).comp (contDiff_const.sub contDiff_id)
    rw [Dw, this, Dw_smul sm, ih (D_smooth h i), smul_smul, List.length_cons, pow_succ']
    rfl

/-- The function `y ↦ φ(x - y)` is a test function on `V` if the ball around `x` is in `V`. -/
lemma shift {V : Set (Sp n)} {φ : Sp n → ℝ} {δ : ℝ} (h : Test (closedBall 0 δ) φ) {x : Sp n}
    (hx : closedBall x δ ⊆ V) : Test V (fun y => φ (x - y)) := by
  have t : tsupport (fun y => φ (x - y)) = (fun y => x - y) ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ (Homeomorph.subLeft x)
  refine ⟨h.smooth.comp (contDiff_const.sub contDiff_id),
    h.compact.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
  rw [t]
  intro y hy
  refine hx ?_
  have := h.sub hy
  rwa [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at this

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma loc {V : Set (Sp n)} (hV : IsOpen V) {f : Sp n → F} (hf : L2 V f) :
    MemLp (V.indicator f) 2 volume ∧ LocallyIntegrable (V.indicator f) volume := by
  have := (memLp_indicator_iff_restrict hV.measurableSet.nullMeasurableSet).2 hf
  exact ⟨this, this.locallyIntegrable (by norm_num)⟩

omit [CompleteSpace F] in
lemma mean_ind {V : Set (Sp n)} (hV : IsOpen V) (φ : Sp n → ℝ) (f : Sp n → F) (x : Sp n) :
    mean φ (V.indicator f) x = ∫ y in V, φ (x - y) • f y := by
  rw [mean_apply, ← integral_indicator hV.measurableSet]
  congr 1; ext y
  by_cases h : y ∈ V <;> simp [h]

/-- Derivatives of means are means of the weak derivatives. -/
lemma mean_weak {V : Set (Sp n)} (hV : IsOpen V) {φ : Sp n → ℝ} {δ : ℝ}
    (h : Test (closedBall 0 δ) φ) {f g : Sp n → F} {α : Fin n → ℕ} (hf : L2 V f)
    (w : IsWeak V α f g) {x : Sp n} (hx : closedBall x δ ⊆ V) :
    pd α (mean φ (V.indicator f)) x = mean φ (V.indicator g) x := by
  have a := w _ (shift h hx)
  rw [pd, Dw_mean (h.mono (subset_univ _)) (loc hV hf).2, mean_ind hV, mean_ind hV]
  simp only [pd, reflect h.smooth, word_length, Pi.smul_apply, smul_assoc] at a
  rw [integral_smul] at a
  exact smul_right_injective F (pow_ne_zero (∑ i, α i) (by norm_num : (-1 : ℝ) ≠ 0)) a

/-- Bumps whose radii tend to `0`. -/
def bump (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : ContDiffBump (0 : Sp n) where
  rIn := δ / (2 * (j + 1))
  rOut := δ / (j + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply div_lt_div_of_pos_left hδ (by positivity); linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- The kernels of the means. -/
def ker (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : Sp n → ℝ := (bump n hδ j).normed volume

lemma ker_test {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : Test (closedBall 0 δ) (ker n hδ j) := by
  refine ⟨(bump n hδ j).contDiff_normed, (bump n hδ j).hasCompactSupport_normed, ?_⟩
  rw [ker, ContDiffBump.tsupport_normed_eq]
  apply closedBall_subset_closedBall
  change δ / (j + 1) ≤ δ
  exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

/-- The means tend to the function in `L²`, step 3 of `ana.sobolev.weak.proof`. -/
lemma mean_lim {δ : ℝ} (hδ : 0 < δ) {V W : Set (Sp n)} (s : V ⊆ W) (hV : IsOpen V)
    (hW : IsOpen W) {f : Sp n → F} (hf : L2 W f) :
    Tendsto (fun j => Q V (mean (ker n hδ j) (W.indicator f) - f)) atTop (𝓝 0) := by
  have r : Tendsto (fun j => (bump n hδ j).rOut) atTop (𝓝 0) := by
    simpa [bump, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by norm_num) r (loc hW hf).1
  have m (j : ℕ) : MemLp (mean (ker n hδ j) (W.indicator f) - W.indicator f) 2 volume := by
    refine MemLp.sub ?_ (loc hW hf).1
    refine (memLp_congr_ae (TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (bump n hδ j)
      (loc hW hf).1)).1 (Lp.memLp _)
  have k (j : ℕ) : Q V (mean (ker n hδ j) (W.indicator f) - f) ≤
      (eLpNorm (mean (ker n hδ j) (W.indicator f) - W.indicator f) 2 volume).toReal ^ 2 := by
    have e : Q V (mean (ker n hδ j) (W.indicator f) - f) =
        Q V (mean (ker n hδ j) (W.indicator f) - W.indicator f) :=
      setIntegral_congr_fun hV.measurableSet fun x hx => by simp [indicator_of_mem (s hx)]
    have u := Q_eq (V := univ) (by simpa [L2] using m j)
    rw [Lp.norm_toLp, Measure.restrict_univ] at u
    rw [e, ← u]
    exact setIntegral_mono_set (by simpa using (m j).integrable_norm_pow (by norm_num))
      (.of_forall fun _ => by positivity) (.of_forall fun _ _ => mem_univ _)
  refine squeeze_zero (fun _ => Q_nonneg _ _) k ?_
  have := ((ENNReal.tendsto_toReal (by simp)).comp this).pow 2
  simpa [mean, ker] using this

end
end Arche.Lessons.Multipliers.Weak
