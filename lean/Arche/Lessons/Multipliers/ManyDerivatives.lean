import Arche.Lessons.Multipliers.Interior
import Arche.Lessons.Multipliers.Sup

/-!
# Many weak derivatives make a smooth function

The certificate of `ana.sobolev.many-derivatives.proof`. Step 1 is in `Sup`.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace Arche.Lessons.Multipliers.ManyDerivatives
noncomputable section
open Weak InteriorSmooth Interior

variable {n : ℕ}

/-! ### Products with a test function, from `ana.sobolev.higher` -/

/-- `g` is the weak derivative of `f` along the list `w`. -/
def Along (U : Set (Sp n)) (w : List (Fin n)) (f g : Sp n → ℂ) : Prop :=
  ∀ φ : Sp n → ℝ, Test U φ → ∫ x in U, Dw w φ x • f x = (-1 : ℝ) ^ w.length • ∫ x in U, φ x • g x

/-- Square integrable derivatives along all lists of length at most `k`. -/
def AllAlong (k : ℕ) (U : Set (Sp n)) (f : Sp n → ℂ) : Prop :=
  ∀ w : List (Fin n), w.length ≤ k → ∃ g, L2 U g ∧ Along U w f g

lemma allAlong {k : ℕ} {U : Set (Sp n)} {f : Sp n → ℂ} (h : H k U f) : AllAlong k U f := by
  intro w hw
  obtain ⟨g, hg, a⟩ := h.2 (fun i => w.count i) (by rwa [count_sum])
  refine ⟨g, hg, fun φ t => ?_⟩
  rw [Dw_eq w t.smooth, a φ t, count_sum]

lemma test_mul {U : Set (Sp n)} {φ χ : Sp n → ℝ} (h : Test univ φ) (t : Test U χ) :
    Test U (fun x => φ x * χ x) :=
  ⟨h.smooth.mul t.smooth, t.compact.mono fun x hx a => hx (by simp [a]),
    (closure_mono (show Function.support (fun x => φ x * χ x) ⊆ Function.support χ from
      fun x hx a => hx (by simp [show χ x = 0 from a]))).trans t.sub⟩

lemma D_mul {φ χ : Sp n → ℝ} (h : ContDiff ℝ ∞ φ) (t : ContDiff ℝ ∞ χ) (i : Fin n) (x : Sp n) :
    D i (fun x => φ x * χ x) x = D i φ x * χ x + φ x * D i χ x :=
  congrFun (D_prod h t i) x

/-- A bounded factor. -/
lemma l2_smul {U : Set (Sp n)} {χ : Sp n → ℝ} (t : Test U χ) {f : Sp n → ℂ} (hf : L2 U f) :
    L2 U fun x => χ x • f x := by
  obtain ⟨M, hM⟩ := t.smooth.continuous.bounded_above_of_compact_support t.compact
  have : MemLp χ ⊤ (volume.restrict U) :=
    memLp_top_of_bound t.smooth.continuous.aestronglyMeasurable M (.of_forall hM)
  exact MemLp.smul (p := ⊤) (q := 2) (r := 2) this hf

/-- The product with a test function has weak derivatives on the whole space, by the product rule. -/
lemma product {U : Set (Sp n)} (w : List (Fin n)) {f : Sp n → ℂ} (hf : L2 U f)
    (h : AllAlong w.length U f) {χ : Sp n → ℝ} (t : Test U χ) :
    ∃ g, L2 U g ∧ ∀ φ : Sp n → ℝ, Test univ φ →
      ∫ x in U, Dw w φ x • χ x • f x = (-1 : ℝ) ^ w.length • ∫ x in U, φ x • g x := by
  induction w generalizing f χ with
  | nil => exact ⟨_, l2_smul t hf, fun φ _ => by simp [Dw]⟩
  | cons i w ih =>
    -- the first derivative of `f`
    obtain ⟨d, hd, ad⟩ := h [i] (by simp)
    have hd' : AllAlong w.length U d := fun w' hw' => by
      obtain ⟨g, hg, a⟩ := h (i :: w') (by simpa using hw')
      refine ⟨g, hg, fun φ s => ?_⟩
      have b := ad _ (Dw_test s w')
      have c := a φ s
      simp only [Dw, List.length_cons, List.length_nil, zero_add, pow_one, neg_one_smul] at b c
      rw [D_Dw s.smooth, c, pow_succ, mul_smul, neg_one_smul, smul_neg] at b
      exact (neg_injective b).symm
    obtain ⟨g₁, h₁, a₁⟩ := ih hd hd' t
    obtain ⟨g₂, h₂, a₂⟩ := ih hf (fun w' hw' => h w' (by simp; omega)) (t.D i)
    refine ⟨g₁ + g₂, h₁.add h₂, fun φ s => ?_⟩
    have ψ := Dw_test s w
    have p := ad _ (test_mul ψ t)
    simp only [Dw, List.length_cons, List.length_nil, zero_add, pow_one, neg_one_smul] at p
    have e (x) : D i (fun x => Dw w φ x * χ x) x • f x =
        Dw w (D i φ) x • χ x • f x + Dw w φ x • D i χ x • f x := by
      rw [D_mul ψ.smooth t.smooth, D_Dw s.smooth, add_smul, mul_smul, mul_smul]
    have mk {a b : Sp n → ℝ} (ha : Test univ a) (hb : Test U b) {q : Sp n → ℂ} (hq : L2 U q) :
        Integrable (fun x => a x • b x • q x) (volume.restrict U) := by
      simpa only [mul_smul] using pair (test_mul ha hb) hq
    simp_rw [e] at p
    rw [integral_add (mk (Dw_test (s.D i) w) t hf) (mk ψ (t.D i) hf), a₂ φ s] at p
    simp_rw [mul_smul] at p
    rw [a₁ φ s] at p
    have j (g : Sp n → ℂ) (hg : L2 U g) : Integrable (fun x => φ x • g x) (volume.restrict U) := by
      obtain ⟨M, hM⟩ := s.smooth.continuous.bounded_above_of_compact_support s.compact
      have : MemLp φ 2 (volume.restrict U) :=
        (s.smooth.continuous.memLp_of_hasCompactSupport s.compact).restrict _
      have : MemLp (φ • g) 1 (volume.restrict U) := MemLp.smul (p := 2) (q := 2) (r := 1) this hg
      exact memLp_one_iff_integrable.1 this
    simp only [Dw, Pi.add_apply, smul_add]
    rw [integral_add (j _ h₁) (j _ h₂), eq_sub_of_add_eq p, List.length_cons, pow_succ, mul_smul,
      neg_one_smul, smul_neg, smul_add]
    abel

/-! ### Step 2: uniform limits -/

/-- A uniform limit of smooth functions whose derivatives of order at most `m` converge uniformly
has continuous derivatives up to the order `m`. -/
lemma limit_smooth (m : ℕ) {g : ℕ → Sp n → ℂ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    {h : List (Fin n) → Sp n → ℂ}
    (u : ∀ w, w.length ≤ m → TendstoUniformly (fun j => Dw w (g j)) (h w) atTop) :
    ContDiff ℝ m (h []) := by
  induction m generalizing g h with
  | zero =>
    exact contDiff_zero.2 ((u [] le_rfl).continuous (.of_forall fun j => (hg j).continuous))
  | succ m ih =>
    let P (i : Fin n) : Sp n →L[ℝ] ℝ := EuclideanSpace.proj i
    let G : Sp n → Sp n →L[ℝ] ℂ := fun x => ∑ i, (P i).smulRight (h [i] x)
    have exp (j x) : fderiv ℝ (g j) x = ∑ i, (P i).smulRight (D i (g j) x) := by
      ext y
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
      rw [map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [P, D, e]
    have uG : TendstoUniformly (fun j => fderiv ℝ (g j)) G atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have c (i : Fin n) := Metric.tendstoUniformly_iff.1 (u [i] (by simp)) (ε / (n + 1)) (by positivity)
      filter_upwards [eventually_all.2 c] with j hj x
      rw [exp, dist_eq_norm, ← Finset.sum_sub_distrib]
      have pn (i : Fin n) : ‖P i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        simpa [P] using PiLp.norm_apply_le y i
      calc _ ≤ ∑ i, ‖(P i).smulRight (h [i] x) - (P i).smulRight (D i (g j) x)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ε / (n + 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have : (P i).smulRight (h [i] x) - (P i).smulRight (D i (g j) x) =
                (P i).smulRight (h [i] x - D i (g j) x) := by ext y; simp [mul_sub]
            rw [this, ContinuousLinearMap.norm_smulRight_apply]
            have := (hj i x).le
            rw [dist_eq_norm] at this
            exact (mul_le_of_le_one_left (norm_nonneg _) (pn i)).trans this
        _ < ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
              div_lt_iff₀ (by positivity)]
            nlinarith
    have der : ∀ x, HasFDerivAt (h []) (G x) x := hasFDerivAt_of_tendstoUniformly uG
      (fun j x => (diff (hg j) x).hasFDerivAt) fun x => (u [] (Nat.zero_le _)).tendsto_at x
    have : ContDiff ℝ ((m : ℕ∞ω) + 1) (h []) := by
      refine contDiff_succ_iff_fderiv.2 ⟨fun x => (der x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (h []) = G from funext fun x => (der x).fderiv]
      refine ContDiff.sum fun i _ => ?_
      have := ih (fun j => D_smooth (hg j) i) (h := fun w => h (i :: w)) fun w hw =>
        u (i :: w) (Nat.succ_le_succ hw)
      exact contDiff_const.smulRight this
    exact_mod_cast this

/-- Step 2 for one open set inside: `f` agrees almost everywhere on `V` with a function that is `C^m`
on the whole space. -/
lemma inside {m k : ℕ} (hk : (m : ℝ) + n / 2 < k) {U V : Set (Sp n)} (hU : IsOpen U)
    (hV : Inside V U) {f : Sp n → ℂ} (hf : Hloc k U f) :
    ∃ h : Sp n → ℂ, ContDiff ℝ m h ∧ f =ᵐ[volume.restrict V] h := by
  obtain ⟨C, C0, hC⟩ := Sup.sup_bound hk
  obtain ⟨W, h1, h2⟩ := between hV hU
  obtain ⟨χ, t, -, one⟩ := cutoff h1 h2.isOpen
  have hW := h2.isOpen
  have hfW := hf W h2
  -- `g = χ f`, extended by `0`, and its derivatives
  let g : Sp n → ℂ := W.indicator fun x => χ x • f x
  have lg := l2_smul t hfW.1
  have ex (α : Fin n → ℕ) : ∃ a, ∑ i, α i ≤ k → L2 W a ∧ IsWeak univ α g (W.indicator a) := by
    by_cases hα : ∑ i, α i ≤ k; swap
    · exact ⟨0, fun a => absurd a hα⟩
    obtain ⟨a, ha, w⟩ := product (word α) hfW.1
      (fun w hw => allAlong hfW w (hw.trans (by rwa [word_length]))) t
    refine ⟨a, fun _ => ⟨ha, fun φ s => ?_⟩⟩
    have ind (φ : Sp n → ℝ) (q : Sp n → ℂ) :
        ∫ x in univ, φ x • W.indicator q x = ∫ x in W, φ x • q x := by
      rw [Measure.restrict_univ, ← integral_indicator hW.measurableSet]
      congr 1; ext x; by_cases hx : x ∈ W <;> simp [hx]
    rw [ind, ind, ← word_length]
    exact w φ s
  choose A hA using ex
  let ρ := ker n (δ := 1) one_pos
  have tρ (j) : Test (closedBall 0 1) (ρ j) := ker_test one_pos j
  have lu {q : Sp n → ℂ} (hq : L2 W q) : L2 univ (W.indicator q) := by
    simpa [L2] using (loc hW hq).1
  let v : ℕ → Sp n → ℂ := fun j => mean (ρ j) g
  have cg : HasCompactSupport g := t.compact.mono fun x hx a => hx (by
    simp [g, a])
  have sv (j) : Test univ (v j) := ⟨mean_smooth ((tρ j).mono (subset_univ _)) (loc hW lg).2,
    (tρ j).compact.convolution _ cg, subset_univ _⟩
  have lim {q : Sp n → ℂ} (hq : L2 W q) :
      Tendsto (fun j => Q univ (mean (ρ j) (W.indicator q) - W.indicator q)) atTop (𝓝 0) := by
    simpa only [indicator_univ] using mean_lim one_pos subset_rfl isOpen_univ isOpen_univ (lu hq)
  have eD (j) {w : List (Fin n)} (hw : w.length ≤ k) :
      Dw w (v j) = mean (ρ j) (W.indicator (A fun i => w.count i)) := by
    rw [Dw_eq w (sv j).smooth]
    ext x
    have := mean_weak isOpen_univ (tρ j) (lu lg) (hA (fun i => w.count i) (by rwa [count_sum])).2
      (subset_univ (closedBall x 1))
    simpa only [indicator_univ] using this
  have mL {q : Sp n → ℂ} (hq : L2 W q) (j) : L2 univ (mean (ρ j) (W.indicator q)) := by
    have := (memLp_congr_ae (TauCeti.normedBumpLp_ae_eq_convolution (by norm_num)
      (bump n one_pos j) (loc hW hq).1)).1 (Lp.memLp _)
    simpa [L2, mean, ρ, Weak.ker] using this
  -- the derivatives converge in the mean, so they are uniform Cauchy sequences
  let T : ℕ → ℝ := fun j => (1 + n) ^ k * ∑ β ∈ idx n k,
    2 * Q univ (mean (ρ j) (W.indicator (A β)) - W.indicator (A β))
  have limT : Tendsto T atTop (𝓝 0) := by
    have := (tendsto_finsetSum (idx n k) fun β hβ =>
      (lim (hA β (mem_idx.1 hβ)).1).const_mul 2).const_mul ((1 + n : ℝ) ^ k)
    simpa using this
  have T0 (j) : 0 ≤ T j := mul_nonneg (by positivity) (Finset.sum_nonneg fun β _ =>
    mul_nonneg zero_le_two (Q_nonneg _ _))
  have cS (i j) : S k (v i - v j) univ ≤ T i + T j := by
    have : S k (v i - v j) univ ≤ (1 + n) ^ k * ∑ β ∈ idx n k,
        2 * (Q univ (mean (ρ i) (W.indicator (A β)) - W.indicator (A β)) +
          Q univ (mean (ρ j) (W.indicator (A β)) - W.indicator (A β))) := by
      refine S_le fun w hw => ?_
      have hc : ∑ i, w.count i ≤ k := by rwa [count_sum]
      have la := (hA _ hc).1
      rw [Dw_sub (sv i).smooth (sv j).smooth, eD i hw, eD j hw]
      refine (Q_sub_le (mL la i) (mL la j) (lu la)).trans ?_
      exact Finset.single_le_sum
        (f := fun β => 2 * (Q univ (mean (ρ i) (W.indicator (A β)) - W.indicator (A β)) +
          Q univ (mean (ρ j) (W.indicator (A β)) - W.indicator (A β))))
        (fun β _ => mul_nonneg zero_le_two (add_nonneg (Q_nonneg _ _) (Q_nonneg _ _)))
        (mem_idx.2 hc)
    refine this.trans_eq ?_
    simp only [T, mul_add, Finset.sum_add_distrib]
  have tdiff (i j) : Test univ (v i - v j) := ⟨(sv i).smooth.sub (sv j).smooth,
    (sv i).compact.sub (sv j).compact, subset_univ _⟩
  have uc {w : List (Fin n)} (hw : w.length ≤ m) (i j x) :
      ‖Dw w (v i) x - Dw w (v j) x‖ ≤ C * √(T i + T j) := by
    have := hC _ (tdiff i j) w hw x
    rw [Dw_sub (sv i).smooth (sv j).smooth] at this
    refine this.trans ?_
    gcongr
    exact cS i j
  have limC : Tendsto (fun p : ℕ × ℕ => C * √(T p.1 + T p.2)) atTop (𝓝 0) := by
    have a : Tendsto (fun p : ℕ × ℕ => T p.1 + T p.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (limT.comp tendsto_fst).add (limT.comp tendsto_snd)
    simpa using a.sqrt.const_mul C
  have ul (w : List (Fin n)) : ∃ h, w.length ≤ m →
      TendstoUniformly (fun j => Dw w (v j)) h atTop := by
    by_cases hw : w.length ≤ m; swap
    · exact ⟨0, fun a => absurd a hw⟩
    have c : UniformCauchySeqOn (fun j => Dw w (v j)) atTop univ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (limC.eventually_lt_const hε)
      refine ⟨max N.1 N.2, fun i hi j hj x _ => ?_⟩
      rw [dist_eq_norm]
      exact (uc hw i j x).trans_lt (hN (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩)
    have pt (x) : ∃ y, Tendsto (fun j => Dw w (v j) x) atTop (𝓝 y) :=
      cauchySeq_tendsto_of_complete (c.cauchySeq (mem_univ x))
    choose h hh using pt
    exact ⟨h, fun _ => tendstoUniformlyOn_univ.1
      (c.tendstoUniformlyOn_of_tendsto fun x _ => hh x)⟩
  choose h hh using ul
  refine ⟨h [], limit_smooth m (fun j => (sv j).smooth) hh, ?_⟩
  -- the limit is `g`
  have ae : h [] =ᵐ[volume.restrict univ] g := by
    have a := (lim_iff (mL lg) (lu lg)).1 (lim lg)
    obtain ⟨s, hs, b⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
    have c1 := ae_all_iff.2 fun j => (mL lg j).coeFn_toLp
    have c2 := (lu lg).coeFn_toLp
    filter_upwards [b, c1, c2] with x hx h1 h2
    rw [h2] at hx
    refine tendsto_nhds_unique ?_ (hx.congr fun j => h1 (s j))
    exact ((hh [] (Nat.zero_le _)).tendsto_at x).comp hs.tendsto_atTop
  rw [Measure.restrict_univ] at ae
  have := ae_restrict_of_ae (s := V) ae
  filter_upwards [this, ae_restrict_mem hV.isOpen.measurableSet] with x hx hxV
  have : x ∈ W := h1.sub (subset_closure hxV)
  simp [hx, g, this, one x (subset_closure hxV)]

/-- Functions that belong to small balls fit together to one function on `U`. -/
lemma glue {m : ℕ} {U : Set (Sp n)} (hU : IsOpen U) {f : Sp n → ℂ}
    (h : ∀ V, Inside V U → ∃ g : Sp n → ℂ, ContDiff ℝ m g ∧ f =ᵐ[volume.restrict V] g) :
    ∃ g : Sp n → ℂ, ContDiffOn ℝ m g U ∧ f =ᵐ[volume.restrict U] g := by
  have b (x : Sp n) : ∃ r > 0, x ∈ U → Inside (ball x r) U := by
    by_cases hx : x ∈ U; swap
    · exact ⟨1, one_pos, fun a => absurd a hx⟩
    obtain ⟨r, hr, s⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    exact ⟨r, hr, fun _ => ⟨isOpen_ball, (isCompact_closedBall x r).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall, closure_ball_subset_closedBall.trans s⟩⟩
  choose r hr hB using b
  have c (x : Sp n) : ∃ g : Sp n → ℂ, x ∈ U → ContDiff ℝ m g ∧
      f =ᵐ[volume.restrict (ball x (r x))] g := by
    by_cases hx : x ∈ U
    · obtain ⟨g, hg⟩ := h _ (hB x hx); exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun a => absurd a hx⟩
  choose g hg using c
  have eq {x : Sp n} (hx : x ∈ U) : EqOn (fun y => g y y) (g x) (ball x (r x)) := fun y hy => by
    have hyU : y ∈ U := (hB x hx).sub (subset_closure hy)
    have o : IsOpen (ball x (r x) ∩ ball y (r y)) := isOpen_ball.inter isOpen_ball
    have a := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left (s := ball x (r x)) (t := ball y (r y))) (hg x hx).2
    have b := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := ball x (r x)) (t := ball y (r y))) (hg y hyU).2
    exact Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm b) a) o (hg y hyU).1.continuous.continuousOn
      (hg x hx).1.continuous.continuousOn ⟨hy, mem_ball_self (hr y)⟩
  refine ⟨fun y => g y y, fun x hx => ?_, ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    exact (hg x hx).1.contDiffAt.congr_of_eventuallyEq
      ((eq hx).eventuallyEq_of_mem (ball_mem_nhds x (hr x)))
  · rw [EventuallyEq, ae_restrict_iff' hU.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    have z := (ae_restrict_iff' measurableSet_ball).1 (hg x hx.1).2
    refine ⟨_, ?_, ae_iff.1 z⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x))]
      with y hy hyb
    simp only [Classical.not_imp] at hy ⊢
    exact ⟨hyb, fun a => hy.2 (a.trans (eq hx.1 hyb).symm)⟩

lemma Hloc.le {k l : ℕ} (h : l ≤ k) {U : Set (Sp n)} {f : Sp n → ℂ} (hf : Hloc k U f) :
    Hloc l U f := fun V hV => ⟨(hf V hV).1, fun α hα => (hf V hV).2 α (hα.trans h)⟩

/-- `ana.sobolev.many-derivatives` (a). -/
theorem part_a {U : Set (Sp n)} (hU : IsOpen U) {f : Sp n → ℂ} :
    (∀ m k : ℕ, (m : ℝ) + n / 2 < k → Hloc k U f →
      ∃ g : Sp n → ℂ, ContDiffOn ℝ m g U ∧ f =ᵐ[volume.restrict U] g) ∧
    ((∀ k, Hloc k U f) → ∃ g : Sp n → ℂ, ContDiffOn ℝ ∞ g U ∧ f =ᵐ[volume.restrict U] g) := by
  have a : ∀ m k : ℕ, (m : ℝ) + n / 2 < k → Hloc k U f →
      ∃ g : Sp n → ℂ, ContDiffOn ℝ m g U ∧ f =ᵐ[volume.restrict U] g := fun m k hk hf =>
    glue hU fun V hV => inside hk hU hV hf
  refine ⟨a, fun h => ?_⟩
  have b (m : ℕ) : ∃ g : Sp n → ℂ, ContDiffOn ℝ m g U ∧ f =ᵐ[volume.restrict U] g := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) + n / 2)
    exact a m k hk (h k)
  choose g hg using b
  -- the function does not depend on `m`
  refine ⟨g 0, contDiffOn_infty.2 fun m => (hg m).1.congr ?_, (hg 0).2⟩
  exact Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm (hg 0).2) (hg m).2) hU
    (hg 0).1.continuousOn (hg m).1.continuousOn

/-! ### Step 3: solutions -/

/-- A smooth function belongs to all local spaces. -/
lemma smooth_loc {U : Set (Sp n)} (hU : IsOpen U) {f : Sp n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    Hloc k U f := by
  intro V hV
  obtain ⟨χ, t, -, one⟩ := cutoff hV hU
  have sm : ContDiff ℝ ∞ fun x => χ x • f x := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact t.smooth.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have : x ∉ tsupport χ := fun a => hx (t.sub a)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds this] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have eq : EqOn (fun x => χ x • f x) f V := fun x hx => by simp [one x (subset_closure hx)]
  have ae : (fun x => χ x • f x) =ᵐ[volume.restrict V] f :=
    (ae_restrict_mem hV.isOpen.measurableSet).mono eq
  refine ⟨(memLp_congr_ae ae).1 (l2 sm.continuous hV.compact), fun α _ =>
    ⟨pd α fun x => χ x • f x, l2 (Dw_smooth sm _).continuous hV.compact, fun φ s => ?_⟩⟩
  rw [← smooth_weak sm V α φ s]
  exact integral_congr_ae (ae.mono fun x hx => by simp only [hx])

lemma const_mul {k : ℕ} {U : Set (Sp n)} {f : Sp n → ℂ} (hf : Hloc k U f) (μ : ℂ) :
    Hloc k U (μ • f) := by
  intro V hV
  refine ⟨(hf V hV).1.const_smul μ, fun α hα => ?_⟩
  obtain ⟨g, hg, w⟩ := (hf V hV).2 α hα
  refine ⟨μ • g, hg.const_smul μ, fun φ t => ?_⟩
  simp only [Pi.smul_apply, smul_comm _ μ, integral_smul]
  rw [w φ t]

/-- **`ana.sobolev.many-derivatives.proof`.** (a) Square integrable weak derivatives of order `k`
with `k > m + n/2` give continuous derivatives up to the order `m`, and for all `k` a smooth
function. (b) A solution of `-Δu = F` with a smooth `F` is smooth. (c) A solution of `-Δu = μu`
is smooth. -/
theorem many_derivatives {U : Set (Sp n)} (hU : IsOpen U) :
    (∀ f : Sp n → ℂ,
      (∀ m k : ℕ, (m : ℝ) + n / 2 < k → Hloc k U f →
        ∃ g : Sp n → ℂ, ContDiffOn ℝ m g U ∧ f =ᵐ[volume.restrict U] g) ∧
      ((∀ k, Hloc k U f) → ∃ g : Sp n → ℂ, ContDiffOn ℝ ∞ g U ∧ f =ᵐ[volume.restrict U] g)) ∧
    (∀ u f : Sp n → ℂ, Hloc 0 U u → Solves U u f → ContDiffOn ℝ ∞ f U →
      ∃ g : Sp n → ℂ, ContDiffOn ℝ ∞ g U ∧ u =ᵐ[volume.restrict U] g) ∧
    ∀ (u : Sp n → ℂ) (μ : ℂ), Hloc 0 U u → Solves U u (μ • u) →
      ∃ g : Sp n → ℂ, ContDiffOn ℝ ∞ g U ∧ u =ᵐ[volume.restrict U] g := by
  refine ⟨fun f => part_a hU, fun u f hu eq hf => (part_a hU).2 fun k => ?_,
    fun u μ hu eq => (part_a hU).2 fun k => ?_⟩
  · exact Hloc.le (by omega) ((interior_regularity n k).1 U u f hU hu (smooth_loc hU hf k) eq)
  · induction k with
    | zero => exact hu
    | succ k ih =>
      exact Hloc.le (by omega) ((interior_regularity n k).1 U u _ hU hu (const_mul ih μ) eq)

end
end Arche.Lessons.Multipliers.ManyDerivatives
